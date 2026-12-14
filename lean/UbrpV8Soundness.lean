import Init

/-!
Semantic extension of UbrpSoundness.lean, self-contained to keep the import Init-only.
A Landing is a real relocation occurrence, with a zero-based within-phase index.
For each block we project its physical chain. For exact LIFO we independently replay
individual stacks from the actual lists of moves and retrievals. Initial input rows
are bottom first. Internal replay stacks are top first.

Post-TTQ check (after timing isolation has ended):
cd /Users/joan/math-lab && PATH="/Users/joan/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH" lake env lean -R /Users/joan/logistics-opt-lab/blitz_20261210/astra_2_ubrp_lean /Users/joan/logistics-opt-lab/blitz_20261210/astra_2_ubrp_lean/UbrpV8Soundness.lean
-/

namespace UbrpV8Soundness

/- V7. Read the actual threshold columns, including the fourth-move bit. -/

def bit (n j : Nat) : Nat := if j ≤ n then 1 else 0
def badCharge (n : Nat) := bit n 2 + bit n 3 + bit n 4
def goodCharge (n : Nat) := bit n 1 + badCharge n

theorem v8_excess_charge_sound (n : Nat) :
    (1 ≤ n → badCharge n = min (n-1) 3 ∧ min (n-1) 3 ≤ n-1) ∧
    (goodCharge n = min n 4 ∧ min n 4 ≤ n) := by
  by_cases a : 1 ≤ n <;> by_cases b : 2 ≤ n <;>
    by_cases c : 3 ≤ n <;> by_cases d : 4 ≤ n <;>
    simp [badCharge, goodCharge, bit, a, b, c, d] <;> omega

/-- Entries are (initially bad?, physical relocation count), once per label. -/
def totals : List (Bool × Nat) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | (bad, n) :: rest =>
    let t := totals rest
    (t.1 + (if bad then 1 else 0),
     t.2.1 + (if bad then badCharge n else goodCharge n), t.2.2 + n)

private theorem totals_le (xs : List (Bool × Nat))
    (physical : ∀ n, (true, n) ∈ xs → 1 ≤ n) :
    (totals xs).1 + (totals xs).2.1 ≤ (totals xs).2.2 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons head rest ih =>
    obtain ⟨bad, n⟩ := head
    have h := ih (fun m hm => physical m (List.mem_cons_of_mem _ hm))
    have cap := v8_excess_charge_sound n
    cases bad with
    | false =>
      have charged : goodCharge n ≤ n := Nat.le_trans (Nat.le_of_eq cap.2.1) cap.2.2
      change (totals rest).1 + 0 + ((totals rest).2.1 + goodCharge n) ≤
        (totals rest).2.2 + n
      omega
    | true =>
      have hn := physical n (List.mem_cons_self ..)
      have bound := cap.1 hn
      have charged : badCharge n ≤ n-1 := Nat.le_trans (Nat.le_of_eq bound.1) bound.2
      change (totals rest).1 + 1 + ((totals rest).2.1 + badCharge n) ≤
        (totals rest).2.2 + n
      omega

theorem v8_total_slack_sound (xs : List (Bool × Nat)) (k : Nat)
    (physical : ∀ n, (true, n) ∈ xs → 1 ≤ n)
    (budget : (totals xs).2.2 ≤ (totals xs).1 + k) : (totals xs).2.1 ≤ k := by
  have h := totals_le xs physical
  omega

/- V1–V6 and the four guarded stay rows. Stack IDs range over the actual stacks. -/
structure Landing (S : Nat) where
  phase : Nat
  rank : Nat
  stack : Fin S

inductive Exit (S : Nat) where
  | move (following : Landing S)
  | retrieve (label : Nat)

abbrev BlockVisit (S : Nat) := Landing S × Exit S

/-- The suffix after each move starts a fresh visit, even on a return to a stack. -/
def visits {S} (x : Nat) (here : Landing S) : List (Landing S) → List (BlockVisit S)
  | [] => [(here, .retrieve x)]
  | a :: rest => (here, .move a) :: visits x a rest

/-- Snapshot after the moves of p and immediately before retrieval p. -/
def atBoundary {S} (row : BlockVisit S) (p : Nat) : Prop :=
  row.1.phase ≤ p ∧ match row.2 with
    | .move m => p < m.phase
    | .retrieve x => p ≤ x

theorem same_phase_parking_absent {S} (a b : Landing S) (p : Nat)
    (same : a.phase = b.phase) : ¬ atBoundary (a, Exit.move b) p := by
  intro h
  change a.phase ≤ p ∧ p < b.phase at h
  omega

theorem final_boundary {S} (a : Landing S) (x p : Nat) :
    atBoundary (a, Exit.retrieve x) p ↔ a.phase ≤ p ∧ p ≤ x := Iff.rfl

/-- Per-block operational conditions on a normalized trace. The initial landing
has phase zero. The open upper bound on the phase is the normalization premise. -/
def Chain {S} (x : Nat) (here : Landing S) : List (Landing S) → Prop
  | [] => True
  | a :: rest =>
    1 ≤ a.phase ∧ a.phase < x ∧ here.phase ≤ a.phase ∧
    here.stack ≠ a.stack ∧
    (here.phase = a.phase → here.rank < a.rank) ∧ Chain x a rest

def lastFrom {S} (here : Landing S) : List (Landing S) → Landing S
  | [] => here
  | a :: rest => lastFrom a rest

private theorem last_visit {S} (x : Nat) (here : Landing S) (ms : List (Landing S)) :
    (lastFrom here ms, Exit.retrieve x) ∈ visits x here ms := by
  induction ms generalizing here with
  | nil => exact List.mem_cons_self ..
  | cons a rest ih => exact List.mem_cons_of_mem _ (ih a)

private theorem last_bounds {S x} (here : Landing S) (ms : List (Landing S))
    (hy : here.phase < x) (h : Chain x here ms) :
    here.phase ≤ (lastFrom here ms).phase ∧ (lastFrom here ms).phase < x := by
  induction ms generalizing here with
  | nil => exact ⟨Nat.le_refl _, hy⟩
  | cons a rest ih =>
    obtain ⟨_, ha, hle, _, _, tail⟩ := h
    obtain ⟨l, u⟩ := ih a ha tail
    exact ⟨Nat.le_trans hle l, u⟩

def firstField {S} (dummy : Landing S) : List (Landing S) → Landing S
  | a :: _ => a
  | [] => dummy

def secondField {S} (dummy : Landing S) : List (Landing S) → Landing S
  | _ :: b :: _ => b
  | _ => dummy

def lastField {S} (x : Nat) (initial : Landing S) : List (Landing S) → Landing S
  | _ :: _ :: c :: rest => lastFrom c rest
  | _ => { initial with phase := x-1 }

structure StayClauses {S} (x : Nat) (i : Landing S) (ms : List (Landing S)) : Prop where
  domain : 1 < x → 1 ≤ (lastField x i ms).phase ∧ (lastField x i ms).phase < x
  v1 : ∀ p, (lastField x i ms).phase ≤ p → (lastField x i ms).phase ≤ p+1
  v2 : 4 ≤ ms.length → 3 ≤ ms.length
  v3 : ∀ p, 3 ≤ ms.length → (lastField x i ms).phase ≤ p → (secondField i ms).phase ≤ p
  v4 : ∃ s : Fin S, (lastField x i ms).stack = s ∧
    ∀ t : Fin S, (lastField x i ms).stack = t → s = t
  v5 : 3 ≤ ms.length → (firstField i ms).stack ≠ (secondField i ms).stack
  v6 : 3 ≤ ms.length → ¬ 4 ≤ ms.length → (secondField i ms).stack ≠ (lastField x i ms).stack
  parking : 3 ≤ ms.length → ¬ 4 ≤ ms.length →
    (secondField i ms, Exit.move (lastField x i ms)) ∈ visits x i ms
  finalStay : 3 ≤ ms.length →
    (lastField x i ms, Exit.retrieve x) ∈ visits x i ms

private theorem inactive_stays {S x} (i : Landing S) (ms : List (Landing S))
    (short : ms.length < 3) (dummy : (lastField x i ms).phase = x-1) :
    StayClauses x i ms := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    rw [dummy]
    omega
  · intro p h
    omega
  · intro h
    omega
  · intro p h
    exact False.elim ((Nat.not_le_of_lt short) h)
  · exact ⟨_, rfl, fun _ ht => ht⟩
  all_goals
    intro h
    exact False.elim ((Nat.not_le_of_lt short) h)

/-- The same parking/final fields give Q/F3 for a bad block and GQ/G3
for a good one. For four or more moves only finalStay is selected. -/
theorem v8_last_move_stay_sound {S x} (i : Landing S) (ms : List (Landing S))
    (path : Chain x i ms) : StayClauses x i ms := by
  cases ms with
  | nil => exact inactive_stays i [] (by simp) rfl
  | cons a ms =>
    cases ms with
    | nil => exact inactive_stays i [a] (by simp) rfl
    | cons b ms =>
      cases ms with
      | nil => exact inactive_stays i [a,b] (by simp) rfl
      | cons c tail =>
        obtain ⟨_, _, _, _, _, hab⟩ := path
        obtain ⟨_, _, _, ab, _, hbc⟩ := hab
        obtain ⟨lo, hi, bc, changeStack, _, suffix⟩ := hbc
        obtain ⟨cl, upper⟩ := last_bounds c tail hi suffix
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _
          exact ⟨Nat.le_trans lo cl, upper⟩
        · intro p h
          exact Nat.le_trans h (Nat.le_succ p)
        · intro _
          simp only [List.length_cons]
          omega
        · intro p _ h
          exact Nat.le_trans bc (Nat.le_trans cl h)
        · exact ⟨_, rfl, fun _ ht => ht⟩
        · intro _
          exact ab
        · intro _ hz
          cases tail with
          | nil => exact changeStack
          | cons d ds => simp only [List.length_cons] at hz; omega
        · intro _ hz
          cases tail with
          | nil =>
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          | cons d ds => simp only [List.length_cons] at hz; omega
        · intro _
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (last_visit x c tail)))

/- Exact time. The plan itself is a list of phases, each containing an ordered
list of physical relocations followed by the retrieval of that phase's label. -/
structure Move where
  block : Nat
  src : Nat
  dst : Nat

structure Phase where
  moves : List Move
  takeFrom : Nat

def cost : List Phase → Nat
  | [] => 0
  | p :: ps => p.moves.length + cost ps

private theorem length_le_cost (ps : List Phase) (p : Phase) (h : p ∈ ps) :
    p.moves.length ≤ cost ps := by
  induction ps with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with eq | hm
    · subst p
      simp [cost]
    · have hp := ih hm
      simp only [cost]
      omega

/-- The index addresses the full physical move list, including untracked moves. -/
structure Occurrence (ps : List Phase) where
  ph : Fin ps.length
  idx : Fin (ps.get ph).moves.length

def phaseOf {ps} (e : Occurrence ps) := e.ph.val + 1
def rankOf {ps} (e : Occurrence ps) := e.idx.val

def stamp (H R phase slot : Nat) := H + phase * (R+1) + slot + 1
def timeOf {ps} (H R : Nat) (e : Occurrence ps) := stamp H R (phaseOf e) (rankOf e)
def B {ps} (H R : Nat) (e f : Occurrence ps) := timeOf H R e < timeOf H R f
def samePhase {ps} (e f : Occurrence ps) := phaseOf e = phaseOf f

private theorem occurrence_ext {ps} (e f : Occurrence ps)
    (hp : samePhase e f) (hr : rankOf e = rankOf f) : e = f := by
  cases e with
  | mk pe ie =>
    cases f with
    | mk pf jf =>
      change pe.val+1 = pf.val+1 at hp
      have hph : pe = pf := Fin.ext (by omega)
      subst pf
      have hi : ie = jf := Fin.ext hr
      subst jf
      rfl

private theorem rank_lt {ps : List Phase} {R} (budget : cost ps ≤ R) (e : Occurrence ps) :
    rankOf e < R :=
  Nat.lt_of_lt_of_le e.idx.isLt (Nat.le_trans (length_le_cost ps _ (List.get_mem ps e.ph)) budget)

private theorem phase_before {ps : List Phase} {H R} (budget : cost ps ≤ R)
    (e f : Occurrence ps) (h : phaseOf e < phaseOf f) : B H R e f := by
  have room := rank_lt budget e
  have step := Nat.mul_le_mul_right (R+1) (show (phaseOf e).succ ≤ phaseOf f from h)
  rw [Nat.succ_mul] at step
  have hr : rankOf e < R+1 := Nat.lt_trans room (Nat.lt_succ_self _)
  have earlier : phaseOf e * (R+1) + rankOf e < phaseOf f * (R+1) :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) step
  have both := Nat.lt_of_lt_of_le earlier (Nat.le_add_right _ (rankOf f))
  simpa only [B, timeOf, stamp, Nat.add_assoc] using
    Nat.add_lt_add_right (Nat.add_lt_add_left both H) 1

private theorem slot_before {ps : List Phase} {H R} (e f : Occurrence ps)
    (hp : samePhase e f) (hr : rankOf e < rankOf f) : B H R e f := by
  unfold samePhase at hp
  unfold B timeOf stamp
  rw [hp]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left hr _) 1

structure OrderClauses (ps : List Phase) (H R : Nat) : Prop where
  fits : ∀ e : Occurrence ps, rankOf e < R
  x1 : ∀ (e f : Occurrence ps) p, phaseOf e ≤ p → ¬ phaseOf f ≤ p → B H R e f
  eqIntro : ∀ e f : Occurrence ps, phaseOf e = phaseOf f → samePhase e f
  x2 : ∀ (e f : Occurrence ps) t, t+1 < R → samePhase e f →
    rankOf e ≤ t → ¬ rankOf f ≤ t → B H R e f
  x3 : ∀ e f : Occurrence ps, e ≠ f → samePhase e f → B H R e f ∨ B H R f e

private theorem order_clauses {ps : List Phase} {H R} (budget : cost ps ≤ R) :
    OrderClauses ps H R := by
  refine ⟨rank_lt budget, ?_, ?_, ?_, ?_⟩
  · intro e f p he hf
    exact phase_before budget e f (by omega)
  · intro e f h
    exact h
  · intro e f t _ hp he hf
    exact slot_before e f hp (by omega)
  · intro e f distinct hp
    have ne : rankOf e ≠ rankOf f := fun hr => distinct (occurrence_ext e f hp hr)
    by_cases h : rankOf e < rankOf f
    · exact Or.inl (slot_before e f hp h)
    · have hp' : phaseOf e = phaseOf f := hp
      exact Or.inr (slot_before f e hp'.symm (by omega))

/- Derive the cut by top-only push/pop. No non-crossing premise occurs in replay. -/
structure Entry where
  block : Nat
  born : Nat

structure Residence where
  entry : Entry
  leave : Nat

def Crossing (a c : Residence) :=
  a.entry.born < c.entry.born ∧ c.entry.born < a.leave ∧ a.leave < c.leave

/-- Fixed initial/retrieval endpoints never receive an arbitrary move rank. -/
inductive Endpoint (ps : List Phase) where
  | initial (depth : Nat)
  | move (event : Occurrence ps)
  | retrieval (label : Nat)

def endpointTime {ps} (H R : Nat) : Endpoint ps → Nat
  | .initial d => d+1
  | .move e => timeOf H R e
  | .retrieval x => stamp H R x R

def beforeEndpoint {ps} (H R : Nat) (e f : Endpoint ps) :=
  endpointTime H R e < endpointTime H R f

theorem before_moves {ps H R} (e f : Occurrence ps) :
    beforeEndpoint H R (.move e) (.move f) ↔ B H R e f := Iff.rfl

def endpointRow {ps} (H R x : Nat) (i o : Endpoint ps) : Residence :=
  ⟨⟨x, endpointTime H R i⟩, endpointTime H R o⟩

inductive Op where
  | push (clock block : Nat)
  | pop (clock block : Nat)

private def tick : Op → Nat
  | .push t _ | .pop t _ => t

private def latest : List Op → Nat
  | [] => 0
  | e :: _ => tick e

private def Increasing : List Op → Prop
  | [] => True
  | e :: es => latest es < tick e ∧ Increasing es

/-- Operations are stored most recent first. A pop can close only the top
entry. The output list records exactly the stays that actually ended. The
constructors accept arbitrary timestamps. Chronology is proved separately. -/
inductive StackRun (H : Nat) : Nat → List Entry → List Residence → List Op → Prop where
  | empty : StackRun H 0 [] [] []
  | push {old live closed ops} (prev : StackRun H old live closed ops)
      (t x : Nat) (room : live.length < H) :
      StackRun H t (⟨x,t⟩ :: live) closed (.push t x :: ops)
  | pop {old live closed ops} (top : Entry) (prev : StackRun H old (top :: live) closed ops)
      (t : Nat) :
      StackRun H t live (⟨top,t⟩ :: closed) (.pop t top.block :: ops)

private theorem run_clock {H t live closed ops} (run : StackRun H t live closed ops) :
    latest ops = t := by cases run <;> rfl

private structure Invariant (now : Nat) (live : List Entry) (closed : List Residence) : Prop where
  bornBy : ∀ e ∈ live, e.born ≤ now
  newest : live.Pairwise (fun a b => b.born < a.born)
  endedBy : ∀ r ∈ closed, r.leave ≤ now
  cleared : ∀ r ∈ closed, ∀ e ∈ live, ¬ (r.entry.born < e.born ∧ e.born < r.leave)
  nested : ∀ a ∈ closed, ∀ c ∈ closed, ¬ Crossing a c

private theorem replay_invariant {H t live closed ops} (run : StackRun H t live closed ops) :
    Increasing ops → Invariant t live closed := by
  induction run with
  | empty => exact fun _ => ⟨by simp, .nil, by simp, by simp, by simp⟩
  | push prev t x room stepIH =>
    intro h
    obtain ⟨later, prior⟩ := h
    rw [run_clock prev] at later
    change _ < t at later
    have ih := stepIH prior
    refine ⟨?_, ?_, ?_, ?_, ih.nested⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih.bornBy _ hm) (Nat.le_of_lt later)
    · apply List.pairwise_cons.mpr
      exact ⟨fun e he => Nat.lt_of_le_of_lt (ih.bornBy e he) later, ih.newest⟩
    · intro r hr
      exact Nat.le_trans (ih.endedBy r hr) (Nat.le_of_lt later)
    · intro r hr e he
      rcases List.mem_cons.mp he with rfl | hm
      · have hb := ih.endedBy r hr
        change ¬ (r.entry.born < t ∧ t < r.leave)
        omega
      · exact ih.cleared r hr e hm
  | pop top prev t stepIH =>
    intro h
    obtain ⟨later, prior⟩ := h
    rw [run_clock prev] at later
    change _ < t at later
    have ih := stepIH prior
    obtain ⟨above, ordered⟩ := List.pairwise_cons.mp ih.newest
    refine ⟨?_, ordered, ?_, ?_, ?_⟩
    · intro e he
      exact Nat.le_trans (ih.bornBy e (List.mem_cons_of_mem _ he)) (Nat.le_of_lt later)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih.endedBy r hm) (Nat.le_of_lt later)
    · intro r hr e he
      rcases List.mem_cons.mp hr with rfl | hm
      · have older := above e he
        change ¬ (top.born < e.born ∧ e.born < t)
        omega
      · exact ih.cleared r hm e (List.mem_cons_of_mem _ he)
    · intro a ha c hc
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_cons.mp hc with rfl | hc
        · unfold Crossing
          exact fun h => (Nat.lt_irrefl _) h.1
        · have hb := ih.endedBy c hc
          intro cross
          have ht : t < c.leave := cross.2.2
          omega
      · rcases List.mem_cons.mp hc with rfl | hc
        · have gap := ih.cleared a ha top (List.mem_cons_self ..)
          exact fun cross => gap ⟨cross.1, cross.2.1⟩
        · exact ih.nested a ha c hc

/-- Depth 0 occupies timestamp 1. All initial pushes precede the first phase. -/
private def loadOps : Nat → List Nat → List Op
  | _, [] => []
  | d, x :: xs => .push (d+1) x :: loadOps (d+1) xs

private def moveOps (H R s q : Nat) : Nat → List Move → List Op
  | _, [] => []
  | j, m :: ms =>
    let tail := moveOps H R s q (j+1) ms
    let t := stamp H R q j
    if m.src = s then .pop t m.block :: tail
    else if m.dst = s then .push t m.block :: tail
    else tail

private def phaseOps (H R s : Nat) : Nat → List Phase → List Op
  | _, [] => []
  | q, p :: ps =>
    moveOps H R s q 0 p.moves ++
      (if p.takeFrom = s then [Op.pop (stamp H R q R) q] else []) ++
      phaseOps H R s (q+1) ps

def stackOps (H R s : Nat) (initial : List (List Nat)) (ps : List Phase) :=
  (loadOps 0 (initial.getD s []) ++ phaseOps H R s 1 ps).reverse

/-- An increasing chronological segment fits between two cutoffs. The history
to its left is arbitrary and is stored in reverse execution order. -/
private def Window (lo hi : Nat) (ops : List Op) : Prop :=
  ∀ prior, Increasing prior → latest prior < lo →
    Increasing (ops.reverse ++ prior) ∧ latest (ops.reverse ++ prior) < hi

private theorem window_nil {lo hi : Nat} (h : lo ≤ hi) : Window lo hi [] := by
  intro prior sorted before
  exact ⟨sorted, Nat.lt_of_lt_of_le before h⟩

private theorem window_widen {lo hi lo' hi' ops} (h : Window lo hi ops)
    (l : lo' ≤ lo) (r : hi ≤ hi') : Window lo' hi' ops := by
  intro prior sorted before
  obtain ⟨hs, he⟩ := h prior sorted (Nat.lt_of_lt_of_le before l)
  exact ⟨hs, Nat.lt_of_lt_of_le he r⟩

private theorem window_cons {lo hi ops} (e : Op) (atLo : tick e = lo)
    (tail : Window (lo+1) hi ops) : Window lo hi (e :: ops) := by
  intro prior sorted before
  have hs : Increasing (e :: prior) := ⟨atLo.symm ▸ before, sorted⟩
  have he : latest (e :: prior) < lo+1 := by
    change tick e < lo+1
    simpa only [atLo] using (show lo < lo+1 from Nat.lt_succ_self lo)
  simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    using tail (e :: prior) hs he

private theorem window_append {a b c xs ys} (left : Window a b xs)
    (right : Window b c ys) : Window a c (xs ++ ys) := by
  intro prior sorted before
  obtain ⟨hs, he⟩ := left prior sorted before
  simpa only [List.reverse_append, List.append_assoc] using right _ hs he

private theorem load_window (xs : List Nat) (d : Nat) :
    Window (d+1) (d+1+xs.length) (loadOps d xs) := by
  induction xs generalizing d with
  | nil => exact window_nil (Nat.le_refl _)
  | cons x xs ih =>
    have eqn : d+1+(x::xs).length = d+1+1+xs.length := by
      simp only [List.length_cons]
      omega
    rw [eqn]
    exact window_cons _ rfl (ih (d+1))

private theorem moves_window (H R s q : Nat) (ms : List Move) (j : Nat) :
    Window (stamp H R q j) (stamp H R q (j+ms.length)) (moveOps H R s q j ms) := by
  induction ms generalizing j with
  | nil => exact window_nil (Nat.le_refl _)
  | cons m ms ih =>
    have eqn : j+(m::ms).length = j+1+ms.length := by
      simp only [List.length_cons]
      omega
    have inc : stamp H R q (j+1) = stamp H R q j + 1 := by unfold stamp; omega
    have tail := ih (j+1)
    rw [inc] at tail
    rw [eqn, moveOps]
    split
    · exact window_cons _ rfl tail
    · split
      · exact window_cons _ rfl tail
      · exact window_widen tail (Nat.le_succ _) (Nat.le_refl _)

private theorem phases_window (H R s : Nat) (ps : List Phase) :
    ∀ q, cost ps ≤ R →
      Window (stamp H R q 0) (stamp H R (q+ps.length) 0) (phaseOps H R s q ps) := by
  induction ps with
  | nil => intro q _; exact window_nil (Nat.le_refl _)
  | cons p ps ih =>
    intro q budget
    change p.moves.length + cost ps ≤ R at budget
    have hm : Window (stamp H R q 0) (stamp H R q R) (moveOps H R s q 0 p.moves) := by
      apply window_widen (moves_window H R s q p.moves 0) (Nat.le_refl _)
      simp only [stamp, Nat.zero_add]
      omega
    have inc : stamp H R (q+1) 0 = stamp H R q R + 1 := by
      simp only [stamp, Nat.add_one_mul, Nat.add_zero] <;> omega
    have ht : Window (stamp H R q R) (stamp H R (q+1) 0)
        (if p.takeFrom = s then [Op.pop (stamp H R q R) q] else []) := by
      rw [inc]
      split
      · exact window_cons _ rfl (window_nil (Nat.le_refl _))
      · exact window_nil (Nat.le_succ _)
    have eqn : q+(p::ps).length = q+1+ps.length := by
      simp only [List.length_cons]
      omega
    rw [eqn, phaseOps]
    exact window_append (window_append hm ht) (ih (q+1) (by omega))

private theorem stack_chronology {H R s initial ps}
    (height : (List.getD initial s ([] : List Nat)).length ≤ H)
    (budget : cost ps ≤ R) : Increasing (stackOps H R s initial ps) := by
  have setup : Window 1 (stamp H R 1 0) (loadOps 0 (initial.getD s [])) := by
    apply window_widen (load_window (initial.getD s []) 0) (Nat.le_refl _)
    simp only [stamp, Nat.one_mul, Nat.add_zero]
    omega
  have allOps := window_append setup (phases_window H R s ps 1 budget)
  have result := allOps [] (by trivial) (show latest [] < 1 from Nat.zero_lt_succ 0)
  simpa only [stackOps, List.append_nil] using result.1

/-- Physical validity with an explicit stay ledger per stack. The only history
certificate is top-only push/pop for the given plan, with arbitrary clock tags.
The rank budget supplies their chronology in the theorem below. -/
structure Physical (H R : Nat) (initial : List (List Nat)) (ps : List Phase)
    (ledger : Nat → List Residence) : Prop where
  labels : (initial.flatMap id).Perm (List.range' 1 ps.length)
  capacity : ∀ s, s < initial.length → (initial.getD s []).length ≤ H
  destinations : ∀ p ∈ ps, ∀ m ∈ p.moves,
    m.src < initial.length ∧ m.dst < initial.length ∧ m.src ≠ m.dst
  retrievals : ∀ p ∈ ps, p.takeFrom < initial.length
  stacks : ∀ s, s < initial.length →
    ∃ t, StackRun H t [] (ledger s) (stackOps H R s initial ps)

def GuardedCut (S : Nat) (ledger : Nat → List Residence) : Prop :=
  ∀ s, s < S → ∀ a c : Residence, ∀ ga gc : Prop,
    (ga → a ∈ ledger s) → (gc → c ∈ ledger s) → ga → gc → ¬ Crossing a c

def EndpointCuts (ps : List Phase) (S H R : Nat) (ledger : Nat → List Residence) : Prop :=
  ∀ s, s < S → ∀ (x y : Nat) (ia ic oa oc : Endpoint ps) (ga gc : Prop),
    (ga → endpointRow H R x ia oa ∈ ledger s) →
    (gc → endpointRow H R y ic oc ∈ ledger s) → ga → gc →
    ¬ (beforeEndpoint H R ia ic ∧ beforeEndpoint H R ic oa ∧ beforeEndpoint H R oa oc)

/-- The canonical assignment covers move comparisons and each mixed-endpoint
Cut. R may be zero or one. Raw valid plans suffice for this exact-time layer. -/
theorem v8_exact_time_lifo_sound {H lb1 k : Nat} {initial : List (List Nat)}
    {ps : List Phase} {ledger : Nat → List Residence}
    (plan : Physical H (lb1+k) initial ps ledger) (budget : cost ps ≤ lb1+k) :
    OrderClauses ps H (lb1+k) ∧ GuardedCut initial.length ledger ∧
      EndpointCuts ps initial.length H (lb1+k) ledger := by
  have real : GuardedCut initial.length ledger := by
    intro s hs a c ga gc ha hc activeA activeC
    obtain ⟨_, run⟩ := plan.stacks s hs
    have history := replay_invariant run (stack_chronology (plan.capacity s hs) budget)
    exact history.nested a (ha activeA) c (hc activeC)
  refine ⟨order_clauses budget, real, ?_⟩
  intro s hs x y ia ic oa oc ga gc ha hc
  exact real s hs _ _ ga gc ha hc

/-- Reconstruct a block's visits from the physical pop ledger in exit order.
The initial visit has index zero. A completed block with n moves has n+1
visits, since its final pop is its retrieval. -/
def blockRows (S : Nat) (ledger : Nat → List Residence) (x : Nat) :
    List (Nat × Residence) :=
  let allRows := (List.range S).flatMap (fun s => (ledger s).map (fun r => (s,r)))
  (allRows.filter (fun v => v.2.entry.block == x)).mergeSort
    (fun a b => decide (a.2.leave ≤ b.2.leave))

inductive DeepRow where
  | parking   -- Q or GQ
  | finalRow  -- F3 or G3

def pickRow (kind : DeepRow) (xs : List (Nat × Residence)) : Option (Nat × Residence) :=
  match kind with
  | .parking => if xs.length = 4 then xs[2]? else none
  | .finalRow => if 4 ≤ xs.length then xs[xs.length-1]? else none

private theorem pick_mem {kind xs v} (h : pickRow kind xs = some v) : v ∈ xs := by
  cases kind <;> simp only [pickRow] at h <;> split at h
  all_goals first | exact List.mem_of_getElem? h | contradiction

private theorem picked_physical {S ledger x kind s a}
    (h : pickRow kind (blockRows S ledger x) = some (s,a)) : a ∈ ledger s := by
  have hm := pick_mem h
  unfold blockRows at hm
  have allMem := (List.mem_filter.mp (List.mem_mergeSort.mp hm)).1
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp allMem
  obtain ⟨r, hr, eqn⟩ := List.mem_map.mp hu
  have hs : u = s := congrArg Prod.fst eqn
  have ha : r = a := congrArg Prod.snd eqn
  rw [← hs, ← ha]
  exact hr

/-- In particular, instantiate the exact cut with actual v8 selectors on
both blocks, without supplying guarded-membership premises. -/
theorem v8_projected_exact_time_cut {H lb1 k : Nat} {initial : List (List Nat)}
    {ps : List Phase} {ledger : Nat → List Residence}
    (plan : Physical H (lb1+k) initial ps ledger) (budget : cost ps ≤ lb1+k)
    {s x y ka kc a c} (hs : s < initial.length)
    (ha : pickRow ka (blockRows initial.length ledger x) = some (s,a))
    (hc : pickRow kc (blockRows initial.length ledger y) = some (s,c)) :
    ¬ Crossing a c := by
  exact (v8_exact_time_lifo_sound plan budget).2.1 s hs a c True True
    (fun _ => picked_physical ha) (fun _ => picked_physical hc) trivial trivial

end UbrpV8Soundness

#print axioms UbrpV8Soundness.v8_excess_charge_sound
#print axioms UbrpV8Soundness.v8_total_slack_sound
#print axioms UbrpV8Soundness.v8_last_move_stay_sound
#print axioms UbrpV8Soundness.v8_exact_time_lifo_sound
#print axioms UbrpV8Soundness.v8_projected_exact_time_cut

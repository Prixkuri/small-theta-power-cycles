import Erdos64.FiberCollision
import Erdos64.Stage

namespace Erdos64.FiberCollision

open SimpleGraph Erdos64.Nonbacktracking

variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

private theorem isCycle_of_tail_injective {u : V} (p : G.Walk u u) (hlen : 3 ≤ p.length)
    (hinj : Set.InjOn p.getVert {i | 0 < i ∧ i ≤ p.length}) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | @cons _ v _ h q =>
    have hq : q.IsPath := (Walk.IsPath.getVert_injOn_iff q).mp (by
      intro i hi j hj he
      have h := hinj (x₁ := i+1) (x₂ := j+1)
        (show 0 < i+1 ∧ i+1 ≤ q.length+1 from ⟨Nat.zero_lt_succ _, Nat.succ_le_succ hi⟩)
        (show 0 < j+1 ∧ j+1 ≤ q.length+1 from ⟨Nat.zero_lt_succ _, Nat.succ_le_succ hj⟩) he
      omega)
    refine (Walk.cons_isCycle_iff q h).2 ⟨hq, ?_⟩
    cases q with
    | nil => simp at hlen
    | @cons _ w _ h' r =>
      rw [Walk.edges_cons, List.mem_cons]
      rintro (he | he)
      · have hwu : u = w := by
          rw [Sym2.mk_eq_mk_iff] at he
          rcases he with he | he
          · exact (h.ne (congrArg Prod.fst he)).elim
          · exact congrArg Prod.fst he
        subst w
        have hr := (r.isPath_iff_eq_nil.mp hq.of_cons)
        cases hr
        simp at hlen
      · exact (Walk.cons_isPath_iff _ _ |>.mp hq).2 (r.snd_mem_support_of_mem_edges he)

/-- Closing a walk of length at least three with distinct vertices at the
marked times 0 through length-1 gives mathlib's simple cycle predicate. -/
theorem isCycle_of_initial_injective {u : V} (p : G.Walk u u) (hlen : 3 ≤ p.length)
    (hinj : Set.InjOn p.getVert {i | i < p.length}) : p.IsCycle := by
  apply Walk.isCycle_reverse.mp
  apply isCycle_of_tail_injective _ (by simpa using hlen)
  intro i hi j hj he
  simp only [Set.mem_setOf_eq, Walk.length_reverse] at hi hj
  simp only [Walk.getVert_reverse] at he
  have := hinj (x₁ := p.length-i) (x₂ := p.length-j)
    (show p.length-i < p.length by omega) (show p.length-j < p.length by omega) he
  omega

variable [DecidableEq V]

private theorem eq_of_zero_seq {d e : G.Dart} (p : TransitionSeq 0 d e) : d = e := by
  by_contra h
  have hp := p.down.isLt
  simp [h] at hp

private theorem follows_of_step {d e : G.Dart}
    (p : Fin (if CanFollow d e then 1 else 0)) : CanFollow d e := by
  by_contra h
  have hp := p.isLt
  simp [h] at hp

/-- The vertex walk underlying a dart transition history. The final dart
marks the endpoint, so exactly n edges are traversed for n transitions. -/
def vertexWalk : (n : ℕ) → (d e : G.Dart) → TransitionSeq n d e → G.Walk d.fst e.fst
  | 0, d, _, p => (Walk.nil : G.Walk d.fst d.fst).copy rfl (congrArg (·.fst) (eq_of_zero_seq p))
  | n+1, d, e, ⟨f,b,q⟩ =>
    Walk.cons ((follows_of_step b).1 ▸ d.adj) (vertexWalk n f e q)

theorem length_vertexWalk (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) :
    (vertexWalk n d e p).length = n := by
  induction n generalizing d with
  | zero => simp [vertexWalk]
  | succ n ih => exact congrArg (· + 1) (ih p.1 p.2.2)

theorem getVert_vertexWalk (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) (i : ℕ) :
    (vertexWalk n d e p).getVert i = (dartAt G n d e p i).fst := by
  induction n generalizing d i with
  | zero =>
    obtain rfl := eq_of_zero_seq p
    rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ _

omit [DecidableEq V] in
private theorem getVert_map_walk (φ : G →g J) {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.map φ).getVert i = φ (p.getVert i) := by
  induction p generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- A collision-free projected trace history supplies the actual cycle
witness in the target simple graph, even for a noninjective homomorphism. -/
theorem hasCycleLength_of_history (φ : G →g J) {t : ℕ} (ht : 3 ≤ t)
    (d : G.Dart) (p : TransitionSeq t d d)
    (hi : Function.Injective (fun i : Fin t => φ (dartAt G t d d p i).fst)) :
    HasCycleLength J t := by
  let w := (vertexWalk t d d p).map φ
  have hl : w.length = t := by simp [w, length_vertexWalk]
  refine ⟨_, w, isCycle_of_initial_injective w (hl ▸ ht) ?_, hl⟩
  intro i h₁ j h₂ he
  change i < w.length at h₁
  change j < w.length at h₂
  rw [hl] at h₁ h₂
  have hh : φ (dartAt G t d d p i).fst = φ (dartAt G t d d p j).fst := by
    simpa [w, getVert_map_walk, getVert_vertexWalk] using he
  exact congrArg Fin.val (hi (a₁ := ⟨i,h₁⟩) (a₂ := ⟨j,h₂⟩) hh)

variable [Fintype V] [DecidableRel G.Adj]

/-- A strict inequality between the actual number of bad histories and the
dart trace gives a simple cycle in the target. -/
theorem hasCycleLength_of_badCount_lt_trace (φ : G →g J) {t : ℕ} (ht : 3 ≤ t)
    (h : badCount G φ t < Matrix.trace ((matrix G (R := ℕ)) ^ t)) : HasCycleLength J t := by
  classical
  by_contra hn
  have allBad (d : G.Dart) (p : TransitionSeq t d d) :
      ¬ Function.Injective (fun i : Fin t => φ (dartAt G t d d p i.val).fst) :=
    fun hi => hn (hasCycleLength_of_history φ ht d p hi)
  rw [trace_pow_eq_card, Fintype.card_sigma] at h
  simp [badCount, allBad] at h

/-- The two-cut estimate (F9) connected directly to the simple-cycle witness. -/
theorem hasCycleLength_of_fibre_traces_lt [Fintype W] [DecidableEq W]
    (φ : G →g J) {t : ℕ} (ht : 3 ≤ t)
    (h : (∑ q : Times t, ∑ v : W,
      let k := q.1.2.val - q.1.1.val
      let F := Matrix.diagonal (sel φ v)
      Matrix.trace (F * openCount G (k-1) * F * openCount G (t-k-1))) <
        Matrix.trace ((matrix G (R := ℕ)) ^ t)) : HasCycleLength J t :=
  hasCycleLength_of_badCount_lt_trace φ ht ((badCount_le_fibre_traces G φ t).trans_lt h)

end Erdos64.FiberCollision

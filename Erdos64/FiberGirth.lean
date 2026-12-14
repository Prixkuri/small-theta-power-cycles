import Erdos64.FiberCollision
import Erdos64.Stage

namespace Erdos64.FiberCollision

open SimpleGraph Erdos64.Nonbacktracking
open scoped BigOperators

variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

/-- An internally nonbacktracking walk shorter than the girth is simple.
Only its internal two-edge subwalks are tested. -/
theorem path_of_no_reverse_lt_girth {x y : V} (w : G.Walk x y)
    (h : ∀ i, i+2 ≤ w.length → w.getVert i ≠ w.getVert (i+2))
    (hg : w.length < G.girth) : w.IsPath := by
  classical
  induction w with
  | nil => simp
  | @cons u v z huv q ih =>
    have hq : q.IsPath := ih (fun i hi => h (i+1) (Nat.succ_le_succ hi)) (by
      simp only [Walk.length_cons] at hg; omega)
    rw [Walk.cons_isPath_iff]
    refine ⟨hq, ?_⟩
    intro hm
    let cut := q.takeUntil u hm
    have he : s(u,v) ∉ q.edges := by
      cases q with
      | nil => simp
      | @cons _ a _ hva r =>
        rw [Walk.edges_cons, List.mem_cons]
        rintro (eq | inc)
        · rw [Sym2.mk_eq_mk_iff] at eq
          rcases eq with eq | eq
          · exact huv.ne (congrArg Prod.fst eq)
          · apply h 0 (by simp)
            simpa using (show u = a from congrArg Prod.fst eq)
        · exact (Walk.cons_isPath_iff _ _ |>.mp hq).2 (r.snd_mem_support_of_mem_edges inc)
    have hcycle : (Walk.cons huv cut).IsCycle :=
      (Walk.cons_isCycle_iff _ _).mpr ⟨hq.takeUntil hm, fun mem => he (q.edges_takeUntil_subset hm mem)⟩
    have hl := girth_le_length hcycle
    have hlen := q.length_takeUntil_le hm
    simp only [Walk.length_cons] at hl hg
    change G.girth ≤ (q.takeUntil u hm).length + 1 at hl
    omega

variable [DecidableEq V]

private theorem stop_eq {d e : G.Dart} (p : TransitionSeq 0 d e) : d = e := by
  by_contra h
  have hp := p.down.isLt
  simp [h] at hp

private theorem follows_step {d e : G.Dart} (b : Fin (if CanFollow d e then 1 else 0)) :
    CanFollow d e := by
  by_contra h
  have hb := b.isLt
  simp [h] at hb

/-- For a positive-length open path the final dart is traversed as well. -/
def projectedOpenWalk (φ : G →g J) : (n : ℕ) → (d e : G.Dart) → TransitionSeq n d e →
    J.Walk (φ d.fst) (φ e.snd)
  | 0, d, _, p => ((φ.map_adj d.adj).toWalk).copy rfl (congrArg (fun b : G.Dart => φ b.snd) (stop_eq p))
  | n+1, d, e, ⟨f,b,q⟩ => Walk.cons (φ.map_adj ((follows_step b).1 ▸ d.adj))
      (projectedOpenWalk φ n f e q)

theorem projectedOpen_length (φ : G →g J) (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) :
    (projectedOpenWalk φ n d e p).length = n+1 := by
  induction n generalizing d with
  | zero => simp [projectedOpenWalk]
  | succ n ih =>
    rcases p with ⟨f,b,q⟩
    exact congrArg (· + 1) (ih f q)

private theorem projectedOpen_first (φ : G →g J) (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) :
    (projectedOpenWalk φ n d e p).getVert 1 = φ d.snd := by
  cases n with
  | zero => obtain rfl := stop_eq p; rfl
  | succ n =>
    change (projectedOpenWalk φ n p.1 e p.2.2).getVert 0 = _
    rw [Walk.getVert_zero, (follows_step p.2.1).1]

theorem projectedOpen_reduced (φ : G →g J)
    (hφ : ∀ v : V, Set.InjOn φ (G.neighborSet v))
    (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) (i : ℕ) (hi : i+2 ≤ n+1) :
    (projectedOpenWalk φ n d e p).getVert i ≠ (projectedOpenWalk φ n d e p).getVert (i+2) := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    rcases p with ⟨f,b,q⟩
    cases i with
    | succ i => exact ih f q i (by omega)
    | zero =>
      change φ d.fst ≠ (projectedOpenWalk φ n f e q).getVert 1
      rw [projectedOpen_first]
      intro he
      have hf := follows_step b
      have ht : d.snd = f.fst := hf.1
      have hne := hφ d.snd (x₁ := d.fst) (x₂ := f.snd) d.adj.symm (ht ▸ f.adj) he
      exact hf.2 (Dart.ext _ _ (Prod.ext ht.symm hne.symm))

theorem no_short_fibre_history (φ : G →g J)
    (hφ : ∀ v : V, Set.InjOn φ (G.neighborSet v))
    {n : ℕ} {d e : G.Dart} (hg : n+1 < J.girth) (he : φ d.fst = φ e.snd) :
    IsEmpty (TransitionSeq n d e) := by
  constructor
  intro p
  let w := projectedOpenWalk φ n d e p
  have hl : w.length = n+1 := projectedOpen_length _ _ _ _ _
  have hw := path_of_no_reverse_lt_girth w
    (fun i hi => projectedOpen_reduced φ hφ _ _ _ _ i (hl ▸ hi)) (hl ▸ hg)
  have hleq : w.getVert 0 = w.getVert w.length := by simpa using he
  have hh := hw.getVert_injOn (x₁ := 0) (x₂ := w.length)
    (show 0 ≤ w.length from Nat.zero_le _) (show w.length ≤ w.length from le_rfl) hleq
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- Positive short open nonbacktracking paths cannot join a fibre to itself,
including when the endpoints in the source graph are distinct. -/
theorem openCount_eq_zero_of_lt_girth (φ : G →g J)
    (hφ : ∀ v : V, Set.InjOn φ (G.neighborSet v)) (n : ℕ) (hg : n+1 < J.girth)
    {x y : V} (hxy : φ x = φ y) : openCount G n x y = 0 := by
  classical
  simp only [openCount, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hy : e.snd = y
  · rw [show ends G e y = 1 by simp [ends, hy], mul_one]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hx : d.fst = x
    · letI := no_short_fibre_history φ hφ (d := d) (e := e) hg (by simpa [hx,hy] using hxy)
      rw [pow_apply_eq_card, Fintype.card_eq_zero, mul_zero]
    · simp [starts, hx]
  · simp [ends, hy]

theorem fibre_trace_eq_zero_of_short_arc [DecidableEq W]
    (φ : G →g J) (hφ : ∀ v : V, Set.InjOn φ (G.neighborSet v)) (v : W)
    {k t : ℕ} (hpos : 0 < k) (hk : k < t) (hg : k < J.girth ∨ t-k < J.girth) :
    let F := Matrix.diagonal (sel φ v)
    Matrix.trace (F * openCount G (k-1) * F * openCount G (t-k-1)) = 0 := by
  classical
  let F := Matrix.diagonal (sel φ v)
  change Matrix.trace (F * openCount G (k-1) * F * openCount G (t-k-1)) = 0
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  simp only [F, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : φ x = v
  · by_cases hy : φ y = v
    · have hxy := hx.trans hy.symm
      rcases hg with h|h
      · rw [openCount_eq_zero_of_lt_girth φ hφ (k-1) (by omega) hxy]
        simp
      · rw [openCount_eq_zero_of_lt_girth φ hφ (t-k-1) (by omega) hxy.symm]
        simp
    · simp [sel, hy]
  · simp [sel, hx]

theorem badCount_eq_zero_of_half_lt_girth [Fintype W] [DecidableEq W]
    (φ : G →g J) (hφ : ∀ v : V, Set.InjOn φ (G.neighborSet v))
    (t : ℕ) (hg : t < 2*J.girth) : badCount G φ t = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply (badCount_le_fibre_traces G (fun x => φ x) t).trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro v _
  let k := q.1.2.val - q.1.1.val
  have hpos : 0 < k := Nat.sub_pos_of_lt q.2
  have hk : k < t := (Nat.sub_le _ _).trans_lt q.1.2.isLt
  exact fibre_trace_eq_zero_of_short_arc φ hφ v hpos hk (by omega)

end Erdos64.FiberCollision

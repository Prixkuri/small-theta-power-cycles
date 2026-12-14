import Erdos64.CoreSpectralBound

namespace Erdos64.FiberCollision

open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] {J : SimpleGraph W}

/-- F9 after summing the actual increasing time pairs. Only long arcs
need a common bound: short arcs are eliminated by the girth of the image. -/
theorem badCount_le_time_sq (φ : G →g J) (hφ : ∀ x : V, Set.InjOn φ (G.neighborSet x))
    (t : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ k, 0 < k → k < t → J.girth ≤ k → J.girth ≤ t-k →
      (∑ v : W, ((Matrix.diagonal (sel φ v) * openCount G (k-1) *
        Matrix.diagonal (sel φ v) * openCount G (t-k-1)).trace : ℝ)) ≤ M) :
    (badCount G φ t : ℝ) ≤ (t:ℝ)^2 * M := by
  classical
  let cost (k : ℕ) (v : W) := (Matrix.diagonal (sel φ v) * openCount G (k-1) *
    Matrix.diagonal (sel φ v) * openCount G (t-k-1)).trace
  have hall : (badCount G φ t : ℝ) ≤
      ∑ q : Times t, ∑ v : W, (cost (q.1.2.val-q.1.1.val) v : ℝ) := by
    exact_mod_cast badCount_le_fibre_traces G (fun x => φ x) t
  apply hall.trans
  calc
    _ ≤ ∑ _q : Times t, M := by
      apply Finset.sum_le_sum
      intro q _
      let k := q.1.2.val-q.1.1.val
      have hk₀ : 0 < k := Nat.sub_pos_of_lt q.2
      have hk : k < t := (Nat.sub_le _ _).trans_lt q.1.2.isLt
      by_cases h : J.girth ≤ k ∧ J.girth ≤ t-k
      · exact bound k hk₀ hk h.1 h.2
      · have hz (v : W) : cost k v = 0 := fibre_trace_eq_zero_of_short_arc φ hφ v hk₀ hk (by omega)
        change (∑ v : W, (cost k v : ℝ)) ≤ M
        simpa only [hz, Nat.cast_zero, Finset.sum_const_zero] using hM
    _ ≤ _ := by
      have hc := Fintype.card_le_of_injective (Subtype.val : Times t → Fin t × Fin t)
        Subtype.val_injective
      simp only [Fintype.card_prod, Fintype.card_fin] at hc
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      rw [sq]
      exact_mod_cast hc

end Erdos64.FiberCollision

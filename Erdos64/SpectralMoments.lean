import Erdos64.GramPolynomial
import Erdos64.CoreSpectralBound
import Erdos64.CollisionMoments

namespace Erdos64.HighEvenGirth

open Polynomial Erdos64.FiberCollision Erdos64.PathPolynomial
open scoped BigOperators Matrix

noncomputable section

/-- Using the unnormalized scale throughout cancels all common powers of two. -/
def rawBase (s x : ℝ) := 2 * max (scale x) s

def pathConstant (s : ℝ) := 2/(1-(Real.sqrt 2/2)/s)

private theorem pathConstant_nonneg {s : ℝ} (hs : Real.sqrt 2/2 < s) : 0 ≤ pathConstant s := by
  have hs₀ : 0 < s := (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans_lt hs
  exact div_nonneg (by norm_num) (sub_nonneg.mpr ((div_lt_one hs₀).mpr hs).le)

theorem rawBase_nonneg {s : ℝ} (hs : Real.sqrt 2/2 < s) (x : ℝ) : 0 ≤ rawBase s x := by
  have hs₀ : 0 ≤ s := (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans hs.le
  exact mul_nonneg (by norm_num) (hs₀.trans (le_max_right _ _))

theorem raw_poly_upper {s : ℝ} (hs : Real.sqrt 2/2 < s) (x : ℝ) (n : ℕ) :
    |aeval x (poly n)| ≤ pathConstant s * rawBase s x ^ n := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (scalar_upper x hs n)
  simpa [rawBase, pathConstant, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

/-- One eigenvalue's contribution to F3. No eigenvalue-size assumption
on a symmetric dilation is required. -/
theorem raw_core_scalar {s : ℝ} (hs : Real.sqrt 2/2 < s) (x : ℝ) {t : ℕ} (ht : Even t) :
    rawBase s x ^ t ≤ 2 * aeval x (poly t) + (1+2*pathConstant s) * (2*s)^t := by
  have hs₀ : 0 ≤ s := (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans hs.le
  rcases le_or_gt (scale x) s with h|h
  · have hbase : rawBase s x = 2*s := by rw [rawBase, max_eq_right h]
    have hu := raw_poly_upper hs x t
    rw [hbase] at hu ⊢
    linarith [(abs_le.mp hu).1]
  · have hx : 8 < x^2 := by
      by_contra! hn
      rw [scale_inner x hn] at h
      linarith
    have hl := (scalar_outer_lower x hx t).2 ht
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^t)] at hl
    rw [rawBase, max_eq_left h.le, mul_pow]
    nlinarith only [hl, mul_nonneg (show 0 ≤ 1+2*pathConstant s by
      linarith [pathConstant_nonneg hs]) (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs₀) t)]

/-- Local even moment at h=2r, ready for the Gram estimate (F8). -/
theorem raw_mid_scalar {s : ℝ} (hs : Real.sqrt 2/2 < s) (x : ℝ) (r : ℕ) :
    rawBase s x ^ (r+r) ≤ (2*s)^(r+r) + 4*(aeval x (poly r))^2 := by
  have hs₀ : 0 ≤ s := (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans hs.le
  rcases le_or_gt (scale x) s with h|h
  · simp only [rawBase, max_eq_right h]
    linarith [sq_nonneg (aeval x (poly r))]
  · have hx : 8 < x^2 := by
      by_contra! hn
      rw [scale_inner x hn] at h
      linarith
    have hl := (scalar_outer_lower x hx r).1
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^r)] at hl
    have hh : (2*scale x)^r ≤ 2*|aeval x (poly r)| := by rw [mul_pow]; linarith
    have ha := hs₀.trans h.le
    have hsq := pow_le_pow_left₀ (pow_nonneg (mul_nonneg (by norm_num) ha) r) hh 2
    rw [rawBase, max_eq_left h.le, pow_add]
    nlinarith only [hsq, sq_abs (aeval x (poly r)), pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs₀) (r+r)]

variable {I : Type*} [Fintype I]

/-- Sum F3 over the core coordinates in an arbitrary real eigensystem. -/
theorem raw_core_moment {s : ℝ} (hs : Real.sqrt 2/2 < s) (ev w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {t : ℕ} (ht : Even t) :
    ∑ i, w i * rawBase s (ev i)^t ≤ 2 * ∑ i, w i * aeval (ev i) (poly t) +
       (1+2*pathConstant s) * (∑ i, w i) * (2*s)^t := by
  calc
    _ ≤ ∑ i, w i * (2 * aeval (ev i) (poly t) + (1+2*pathConstant s)*(2*s)^t) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (raw_core_scalar hs (ev i) ht) (hw i)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Combine the projected trace identity, the tail estimate from the
original subcubic graph, and the spectral error into F6. -/
theorem raw_core_moment_le_mass (hdeg : ∀ x, G.degree x ≤ 3) {s : ℝ}
    (hs : Real.sqrt 2/2 < s) (ev w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsize : ∑ i, w i = Fintype.card V) (m : ℕ)
    (htrace : ∑ i, w i * aeval (ev i) (poly (2*m+2)) =
      ((openCount G (2*m+1)).trace : ℝ))
    (hsmall : (Fintype.card V:ℝ)*(2*s)^(2*m+2) ≤ realDartMass G (2*m+2)) :
    ∑ i, w i * rawBase s (ev i)^(2*m+2) ≤
      (8*tailFactor (2*s)+1+2*pathConstant s)*realDartMass G (2*m+2) := by
  have hg := core_open_trace_le_real_mass hdeg (c := 2*s) (by linarith) m
  have hfac : 0 ≤ tailFactor (2*s) := by
    unfold tailFactor
    apply div_nonneg (sq_nonneg _)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      mul_nonneg (show 0 ≤ 2*s-Real.sqrt 2 by linarith)
        (show 0 ≤ 2*s+Real.sqrt 2 by linarith [Real.sqrt_nonneg (2:ℝ)])]
  have hh := raw_core_moment hs ev w hw (t := 2*m+2) (by exact ⟨m+1, by omega⟩)
  rw [hsize, htrace] at hh
  have hC : 0 ≤ 1+2*pathConstant s := by linarith [pathConstant_nonneg hs]
  nlinarith only [hh,hg, mul_le_mul_of_nonneg_left hsmall hC,
    mul_le_mul_of_nonneg_left hsmall hfac]

end
end Erdos64.HighEvenGirth

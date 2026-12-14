import Erdos64.SpectralMoments
import Erdos64.CoreCoordinates
import Erdos64.PathDilation
import Erdos64.SymmetricCalculus

namespace Erdos64.HighEvenGirth

open Polynomial Erdos64.FiberCollision Erdos64.PathPolynomial
open scoped BigOperators Matrix

noncomputable section

variable {V W Y : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] {J : SimpleGraph W} [Fintype Y] [DecidableEq Y]

/-- F7 and F9–F11 for an actual locally injective projection and any finite
matrix dilation that reproduces the core path counts through the target length.
All quantities here are unnormalized. -/
theorem dilation_badCount_le_moment (φ : G →g J) (hφ : ∀ x, Set.InjOn φ (G.neighborSet x))
    (e : V ↪ Y) (A U : Matrix Y Y ℝ) (ev : Y → ℝ) (hU : U*Uᵀ=1)
    (hdiag : ∀ p : ℝ[X], aeval A p = spectralOperator U (fun k => aeval (ev k) p))
    (t r : ℕ) (hg : 2*(r+1) < J.girth) (ht : 2*(r+1) ≤ t)
    (hmatch : ∀ n, n+1 ≤ t → ∀ x y, (aeval A (poly (n+1))) (e x) (e y) = (openCount G n x y : ℝ))
    {s : ℝ} (hs : Real.sqrt 2/2 < s) :
    (badCount G φ t : ℝ) ≤ (t:ℝ)^2 * (pathConstant s ^ 2 * (8*(2*s)^(2*(r+1))) *
      ∑ k, coreWeight U e k * rawBase s (ev k)^(t-2*(r+1))) := by
  let h := 2*(r+1)
  let C := pathConstant s
  let c := 2*s
  let b (k : Y) := rawBase s (ev k)
  let p (j : ℕ) (k : Y) := aeval (ev k) (poly j)
  let F (v : W) := fibreProjection (fibreSet e φ v)
  let w := coreWeight U e
  have hb (k : Y) : 0 ≤ b k := rawBase_nonneg hs _
  have hC : 0 ≤ C := by
    have : 0 < s := (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans_lt hs
    exact div_nonneg (by norm_num) (sub_nonneg.mpr ((div_lt_one this).mpr hs).le)
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.sqrt_nonneg (2:ℝ)]
  have hf (v : W) : F v * F v = F v := by
    simp only [F, fibreProjection, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; split_ifs <;> norm_num
  have hgram (v : W) : F v * spectralOperator U (fun k => p (r+1) k ^ 2) * F v =
      (3*2^r : ℝ) • F v := by
    have hzero (i : ℕ) (hi : i ≤ r) : F v * aeval A (poly (2*i+2)) * F v = 0 := by
      ext a b'
      simp only [F, fibreProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
      by_cases ha : a ∈ fibreSet e φ v
      · by_cases hb' : b' ∈ fibreSet e φ v
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb'
          have hxy := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
          rw [if_pos ha, if_pos hb', one_mul, mul_one, hmatch (2*i+1) (by omega),
            openCount_eq_zero_of_lt_girth φ hφ (2*i+1) (by omega) hxy, Nat.cast_zero]
        · simp [hb']
      · simp [ha]
    have he := projected_gram A (F v) (hf v) r hzero
    have hd := hdiag (poly (r+1)^2)
    simp only [map_pow] at hd
    simpa only [p, ← hd] using he
  have hm (k : Y) : b k ^ h ≤ c ^ h + 4 * p (r+1) k ^ 2 := by
    simpa [h, two_mul, c, p, b] using raw_mid_scalar hs (ev k) (r+1)
  have hconst : c^h + 4 * ((3:ℝ)*2^r) ≤ 8*c^h := by
    have hge : Real.sqrt 2 ≤ c := by dsimp [c]; linarith
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge h
    have hroot : Real.sqrt 2 ^ h = (2:ℝ)^r*2 := by
      rw [show h=2*(r+1) by rfl, pow_mul, Real.sq_sqrt (by norm_num), pow_succ]
    rw [hroot] at he
    linarith only [he, pow_nonneg hc h]
  have hweight : 0 ≤ ∑ k, w k * b k ^ (t-h) := Finset.sum_nonneg
    fun k _ => mul_nonneg (coreWeight_nonneg _ _ _) (pow_nonneg (hb k) _)
  apply badCount_le_time_sq φ hφ t (show 0 ≤ C^2*(8*c^h) * ∑ k, w k*b k^(t-h) from
    mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hc _))) hweight)
  intro j hj hjt hg₁ hg₂
  have hi : h ≤ j := by dsimp [h]; omega
  have hj' : h ≤ t-j := by dsimp [h]; omega
  have hat (n : ℕ) (hn : n < t) (x y : V) :
      spectralOperator U (p (n+1)) (e x) (e y) = (openCount G n x y : ℝ) := by
    rw [show spectralOperator U (p (n+1)) = _ from (hdiag (poly (n+1))).symm]
    exact hmatch n (by omega) x y
  let D (v : W) (k : Y) := (Uᵀ * F v * U) k k
  have localBound (v : W) :
      ((Matrix.diagonal (sel φ v) * openCount G (j-1) * Matrix.diagonal (sel φ v) *
        openCount G (t-j-1)).trace : ℝ) ≤
      C^2*((c^h+4*(3*2^r))*∑ k, D v k*b k^(t-h)) := by
    rw [core_fibre_trace e (fun x => φ x) v _ _ _ _ (hat (j-1) (by omega)) (hat (t-j-1) (by omega))]
    have hp (n : ℕ) (k : Y) : |p n k| ≤ C*b k^n := raw_poly_upper hs _ _
    have hp₁ (k : Y) : |p (j-1+1) k| ≤ C*b k^(j-h+h) := by
      simpa only [show j-1+1=j by omega, show j-h+h=j by omega] using hp j k
    have hp₂ (k : Y) : |p (t-j-1+1) k| ≤ C*b k^(t-j-h+h) := by
      simpa only [show t-j-1+1=t-j by omega, show t-j-h+h=t-j by omega] using hp (t-j) k
    have z := two_cut_le_of_fibre_gram U hU (fibreSet e φ v) b
      (p (j-1+1)) (p (t-j-1+1)) (p (r+1)) C (3*2^r) (c^h) (j-h) (t-j-h) h hb hC
      hp₁ hp₂ (hgram v) hm
    simpa only [show j-h+(t-j-h)+h=t-h by omega] using z
  apply (Finset.sum_le_sum fun v _ => localBound v).trans
  simp only [← Finset.mul_sum]
  have htotal : (∑ v : W, ∑ k : Y, D v k*b k^(t-h)) = ∑ k, w k*b k^(t-h) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_mul]
    exact congrArg (· * b k^(t-h)) (fibreWeights_sum U e (fun x => φ x) k)
  rw [htotal, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (sq_nonneg C)) hweight

/-- The full moment-and-collision output of the finite symmetric dilation.
The only graph on the source side is the given degree-two-or-three graph. -/
theorem exists_projected_moments (φ : G →g J) (hφ : ∀ x, Set.InjOn φ (G.neighborSet x))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    {t : ℕ} (hte : Even t) (r : ℕ) (hg : 2*(r+1) < J.girth) (ht : 2*(r+1) ≤ t)
    {s : ℝ} (hs : Real.sqrt 2/2 < s)
    (hsmall : (Fintype.card V:ℝ)*(2*s)^t ≤ realDartMass G t) :
    ∃ b w : PathDilation.Layers t V → ℝ,
      (∀ k, 0 ≤ b k) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k = Fintype.card V) ∧
      (∑ k, w k * b k^t ≤ (8*tailFactor (2*s)+1+2*pathConstant s)*realDartMass G t) ∧
      (badCount G φ t : ℝ) ≤ (t:ℝ)^2 * (pathConstant s ^ 2 * (8*(2*s)^(2*(r+1))) *
        ∑ k, w k * b k^(t-2*(r+1))) := by
  classical
  let e : V ↪ PathDilation.Layers t V := ⟨(fun x => (0,x)), fun _ _ h => congrArg Prod.snd h⟩
  let A := PathDilation.dilation G t
  obtain ⟨U,ev,_,hU,hd⟩ := symmetric_polynomial_calculus A (PathDilation.dilation_symm G t)
  have hmatch (n : ℕ) (hn : n+1 ≤ t) (x y : V) :
      (aeval A (poly (n+1))) (e x) (e y) = (openCount G n x y : ℝ) :=
    PathDilation.core_polynomial G hdeg t n hn x y
  have hw := coreWeight_sum U hU e
  refine ⟨fun k => rawBase s (ev k), coreWeight U e, fun k => rawBase_nonneg hs _, 
    coreWeight_nonneg U e, hw, ?_,
    dilation_badCount_le_moment φ hφ e A U ev hU hd t r hg ht hmatch hs⟩
  obtain ⟨j,hj⟩ := hte
  let m := j-1
  have hm : 2*m+2=t := by dsimp [m]; omega
  have htrace : ∑ k, coreWeight U e k * aeval (ev k) (poly (2*m+2)) =
      ((openCount G (2*m+1)).trace : ℝ) := by
    rw [coreWeight_trace, ← hd]
    simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact hmatch (2*m+1) (by omega) x x
  have hbound := raw_core_moment_le_mass (G := G)
    (fun v => by rcases hdeg v with hv|hv <;> omega)
    hs ev (coreWeight U e) (coreWeight_nonneg U e) hw m htrace (hm ▸ hsmall)
  rwa [hm] at hbound

end
end Erdos64.HighEvenGirth

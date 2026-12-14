import Erdos64.HighEvenGirth
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.MeanInequalities

namespace Erdos64.HighEvenGirth

open scoped BigOperators Matrix

variable {X I W : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

/-- Projection onto precisely the listed vertex coordinates. -/
def fibreProjection (s : Finset X) : Matrix X X ℝ :=
  Matrix.diagonal (fun x => if x ∈ s then 1 else 0)

def spectralOperator (U : Matrix X I ℝ) (p : I → ℝ) : Matrix X X ℝ :=
  U * Matrix.diagonal p * Uᵀ

private def block (U : Matrix X I ℝ) (s : Finset X) : Matrix I I ℝ :=
  Uᵀ * fibreProjection s * U

omit [Fintype I] [DecidableEq I] in
private theorem block_symm (U : Matrix X I ℝ) (s : Finset X) (k l : I) :
    block U s l k = block U s k l := by
  have h : (block U s)ᵀ = block U s := by
    simp [block, fibreProjection, Matrix.transpose_mul, Matrix.mul_assoc]
  exact congrArg (fun A : Matrix I I ℝ => A k l) h

private theorem proj_idem (s : Finset X) : fibreProjection s * fibreProjection s = fibreProjection s := by
  rw [fibreProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> norm_num

omit [DecidableEq I] in
private theorem block_idem (U : Matrix X I ℝ) (hU : U * Uᵀ = 1) (s : Finset X) :
    block U s * block U s = block U s := by
  unfold block
  calc
    _ = Uᵀ * (fibreProjection s * (U * Uᵀ) * fibreProjection s) * U := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, proj_idem]

omit [DecidableEq I] in
private theorem sum_sq_block (U : Matrix X I ℝ) (hU : U * Uᵀ = 1) (s : Finset X) (k : I) :
    ∑ l, (block U s k l)^2 = block U s k k := by
  have h := congrArg (fun A : Matrix I I ℝ => A k k) (block_idem U hU s)
  change (∑ l, block U s k l * block U s l k) = _ at h
  simpa only [block_symm U s k, sq] using h

private theorem sum_weighted_sq_block (U : Matrix X I ℝ) (s : Finset X)
    (p : I → ℝ) (c : ℝ)
    (hgram : fibreProjection s * spectralOperator U (fun i => p i ^ 2) * fibreProjection s =
      c • fibreProjection s) (k : I) :
    ∑ l, (block U s k l)^2 * p l ^ 2 = c * block U s k k := by
  have h : block U s * Matrix.diagonal (fun i => p i ^ 2) * block U s = c • block U s := by
    calc
      _ = Uᵀ * (fibreProjection s * spectralOperator U (fun i => p i ^ 2) *
          fibreProjection s) * U := by simp only [block, spectralOperator, Matrix.mul_assoc]
      _ = _ := by rw [hgram]; simp [block]
  have hd := congrArg (fun A : Matrix I I ℝ => A k k) h
  change (∑ l, _ * block U s l k) = c * block U s k k at hd
  rw [← hd]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal, block_symm U s k l]
  ring

/-- Compression of a scalar spectral majorant. The local Gram identity on
the actual vertex fibre supplies the row moment used in (F10). -/
theorem row_moment_of_fibre_gram (U : Matrix X I ℝ) (hU : U * Uᵀ = 1)
    (s : Finset X) (p b : I → ℝ) (c q : ℝ) (h : ℕ)
    (hgram : fibreProjection s * spectralOperator U (fun i => p i ^ 2) * fibreProjection s =
      c • fibreProjection s) (hb : ∀ l, b l ^ h ≤ q + 4 * p l ^ 2) (k : I) :
    let E := Uᵀ * fibreProjection s * U
    (∑ l, E k l ^ 2 * b l ^ h) ≤ (q + 4*c) * E k k := by
  change (∑ l, block U s k l ^ 2 * b l ^ h) ≤ (q + 4*c) * block U s k k
  calc
    _ ≤ ∑ l, (q * block U s k l ^ 2 + 4 * (block U s k l ^ 2 * p l ^ 2)) :=
      Finset.sum_le_sum fun l _ => (mul_le_mul_of_nonneg_left (hb l) (sq_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                   sum_sq_block U hU, sum_weighted_sq_block U s p c hgram]; ring

/-- The actual two-cut trace in vertex coordinates, expanded in the common
spectral basis. Both arcs use the same projection, so the coefficients are squares. -/
theorem two_cut_spectral_expansion (U : Matrix X I ℝ) (s : Finset X) (p q : I → ℝ) :
    let F := fibreProjection s
    let E := Uᵀ * F * U
    Matrix.trace (F * spectralOperator U p * F * spectralOperator U q) =
      ∑ k, ∑ l, (E k l)^2 * (p l * q k) := by
  let F := fibreProjection s
  calc
    _ = Matrix.trace ((F * U * Matrix.diagonal p * Uᵀ * F * U * Matrix.diagonal q) * Uᵀ) := by
      simp only [spectralOperator, Matrix.mul_assoc, F]
    _ = _ := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((block U s * Matrix.diagonal p * block U s) * Matrix.diagonal q) := by
      simp only [block, F, Matrix.mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_diagonal, block_symm U s k l]
      change block U s k l * p l * block U s k l * q k = (block U s k l)^2 * (p l * q k)
      ring

/-- The fibre trace contribution in (F11), with both arc lengths at least
the moment length h. The two arc polynomials can have negative values. -/
theorem two_cut_le_of_fibre_gram (U : Matrix X I ℝ) (hU : U * Uᵀ = 1)
    (s : Finset X) (b p q mid : I → ℝ) (C c u : ℝ) (i j h : ℕ)
    (hb : ∀ k, 0 ≤ b k) (hC : 0 ≤ C)
    (hp : ∀ k, |p k| ≤ C * b k ^ (i+h)) (hq : ∀ k, |q k| ≤ C * b k ^ (j+h))
    (hgram : fibreProjection s * spectralOperator U (fun k => mid k ^ 2) * fibreProjection s =
      c • fibreProjection s) (hmid : ∀ k, b k ^ h ≤ u + 4 * mid k ^ 2) :
    let F := fibreProjection s
    let E := Uᵀ * F * U
    Matrix.trace (F * spectralOperator U p * F * spectralOperator U q) ≤
      C ^ 2 * ((u + 4*c) * ∑ k, E k k * b k ^ (i+j+h)) := by
  let E := block U s
  have hr := collision_sum_le_of_row_moment (fun k l => E k l ^ 2) b
    (fun k => E k k) (u + 4*c) j i h (fun _ _ => sq_nonneg _)
    (fun k l => by dsimp [E]; rw [block_symm U s k l]) hb
    (row_moment_of_fibre_gram U hU s mid b c u h hgram hmid)
  rw [Nat.add_comm j i] at hr
  dsimp only
  rw [two_cut_spectral_expansion]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have ht : p l * q k ≤ (C * b l ^ (i+h)) * (C * b k ^ (j+h)) := calc
    _ ≤ |p l * q k| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul (hp l) (hq k) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (hb _) _))
  change E k l ^ 2 * (p l * q k) ≤ _
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)

omit [DecidableEq I] in
/-- The interpolation in (F11)–(F12), by weighted AM–GM at the spectral
cutoff q. No division by an eigenvector's weight is necessary. -/
theorem weighted_short_moment (b w : I → ℝ) {q D : ℝ} {j h : ℕ}
    (hq : 0 ≤ q) (hw : ∀ k, 0 ≤ w k) (hb : ∀ k, 0 ≤ b k) (ht : 0 < j+h)
    (hm : ∑ k, w k * b k ^ (j+h) ≤ D) (hn : (∑ k, w k) * q ^ (j+h) ≤ D) :
    (∑ k, w k * b k ^ j) * q ^ h ≤ D := by
  let t : ℝ := (j+h : ℕ)
  have ht₀ : 0 < t := by dsimp [t]; exact_mod_cast ht
  have hx : 0 ≤ (j : ℝ)/t := by positivity
  have hy : 0 ≤ (h : ℝ)/t := by positivity
  have hxy : (j : ℝ)/t + (h : ℝ)/t = 1 := by
    rw [← add_div]
    simpa [t, Nat.cast_add] using div_self ht₀.ne'
  have powers (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
      (z ^ (j+h) : ℝ) ^ ((k : ℝ)/t) = z ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    change z ^ (t * ((k : ℝ)/t)) = z ^ k
    rw [show t * ((k : ℝ)/t) = k by field_simp, Real.rpow_natCast]
  have term (k : I) : w k * b k ^ j * q ^ h ≤
      ((j : ℝ)/t) * (w k * b k ^ (j+h)) + ((h : ℝ)/t) * (w k * q ^ (j+h)) := by
    have hh := Real.geom_mean_le_arith_mean2_weighted hx hy
      (pow_nonneg (hb k) (j+h)) (pow_nonneg hq (j+h)) hxy
    rw [powers _ (hb k), powers _ hq] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (hw k)]
  rw [Finset.sum_mul]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun k _ => term k)
    _ = (j : ℝ)/t * (∑ k, w k * b k ^ (j+h)) + (h : ℝ)/t * ((∑ k, w k) * q ^ (j+h)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (j : ℝ)/t * D + (h : ℝ)/t * D :=
      add_le_add (mul_le_mul_of_nonneg_left hm hx) (mul_le_mul_of_nonneg_left hn hy)
    _ = _ := by rw [← add_mul, hxy, one_mul]

end Erdos64.HighEvenGirth

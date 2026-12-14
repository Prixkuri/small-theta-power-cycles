import Erdos64.PathPolynomial

namespace Erdos64.PathPolynomial

open Polynomial

private theorem path_step (n : ℕ) :
    poly (n+3) = poly (n+2)*X - (poly (n+1) + poly (n+1)) := rfl

private theorem even_step (n : ℕ) :
    poly (n+5) = poly (n+3) * (X^2-4) - 4 * poly (n+1) := by
  rw [path_step (n+2), path_step (n+1), path_step n]
  ring

private noncomputable def squareDiff (n : ℕ) := poly (n+2)^2 - 2 * poly (n+1)^2

private noncomputable def evenDiff (n : ℕ) := poly (2*n+4) - poly (2*n+2)

private theorem squareDiff_step (n : ℕ) :
    squareDiff (n+2) = squareDiff (n+1)*(X^2-4) - 4*squareDiff n := by
  unfold squareDiff
  rw [path_step (n+1), path_step n]
  ring

private theorem evenDiff_step (n : ℕ) :
    evenDiff (n+2) = evenDiff (n+1)*(X^2-4) - 4*evenDiff n := by
  have h := even_step (2*n+3)
  have h' := even_step (2*n+1)
  simp only [evenDiff, Nat.mul_add, Nat.mul_one, Nat.reduceMul,
    Nat.add_assoc, Nat.reduceAdd] at h h' ⊢
  linear_combination h - h'

/-- Polynomial product identity for the compressed symmetric completion.
Here n+1 is the positive radius r. -/
theorem square_step : ∀ n : ℕ,
    poly (n+2)^2 - 2 * poly (n+1)^2 = poly (2*n+4) - poly (2*n+2)
  | 0 => by norm_num [poly]; ring
  | 1 => by norm_num [poly]; ring
  | n+2 => by
    change squareDiff (n+2) = evenDiff (n+2)
    rw [squareDiff_step, evenDiff_step]
    have h₀ : squareDiff n = evenDiff n := square_step n
    have h₁ : squareDiff (n+1) = evenDiff (n+1) := square_step (n+1)
    rw [h₀, h₁]

/-- F7 for any linear compression of the polynomial calculus whose
positive even local moments vanish through degree 2(k+1). -/
theorem compressed_square {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : ℝ[X] →ₗ[ℝ] M) (k : ℕ) (h : ∀ i ≤ k, L (poly (2*i+2)) = 0) :
    L (poly (k+1)^2) = (3*2^k : ℝ) • L 1 := by
  induction k with
  | zero =>
    have h₀ := h 0 le_rfl
    have e : poly 1 ^ 2 = poly 2 + (3:ℝ) • (1 : ℝ[X]) := by
      simp [poly, Algebra.smul_def, map_ofNat]
    rw [e, map_add, map_smul, show L (poly 2) = 0 from h₀, zero_add]
    simp
  | succ k ih =>
    have h' := congrArg L (square_step k)
    have h₂ : 2 * poly (k+1)^2 = (2:ℝ) • poly (k+1)^2 := by
      simp [two_smul, two_mul]
    rw [h₂, map_sub, map_sub, map_smul] at h'
    rw [show 2*k+4=2*(k+1)+2 by omega, h (k+1) le_rfl, h k (by omega), sub_zero] at h'
    rw [sub_eq_zero.mp h', ih (fun i hi => h i (by omega)), smul_smul, pow_succ]
    ring_nf

/-- Matrix version for the square-root-two chain completion. Symmetry of
A is only required later, to choose a real orthonormal eigenbasis. -/
theorem projected_gram {U : Type*} [Fintype U] [DecidableEq U]
    (A F : Matrix U U ℝ) (hF : F*F = F) (k : ℕ)
    (h : ∀ i ≤ k, F * (aeval A (poly (2*i+2))) * F = 0) :
    F * (aeval A (poly (k+1)))^2 * F = (3*2^k : ℝ) • F := by
  let L : ℝ[X] →ₗ[ℝ] Matrix U U ℝ :=
    { toFun := fun p => F * aeval A p * F
      map_add' := fun p q => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a p => by simp }
  have he := compressed_square L k h
  change F * aeval A (poly (k+1)^2) * F = _ • (F * aeval A 1 * F) at he
  simpa [hF] using he

end Erdos64.PathPolynomial

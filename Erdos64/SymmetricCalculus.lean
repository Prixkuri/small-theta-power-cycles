import Erdos64.CollisionMoments
import Mathlib.LinearAlgebra.Matrix.Spectrum

namespace Erdos64.HighEvenGirth

open Polynomial
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem spectral_product (U : Matrix X X ℝ) (h : Uᵀ * U = 1) (p q : X → ℝ) :
    spectralOperator U p * spectralOperator U q = spectralOperator U (p*q) := by
  unfold spectralOperator
  calc
    _ = U * (Matrix.diagonal p * ((Uᵀ * U) * Matrix.diagonal q)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul, Matrix.diagonal_mul_diagonal']; rfl

private theorem spectral_constant (U : Matrix X X ℝ) (h : U*Uᵀ = 1) (c : ℝ) :
    spectralOperator U (fun _ => c) = algebraMap ℝ (Matrix X X ℝ) c := by
  have hdiag : Matrix.diagonal (fun _ : X => c) = c • (1 : Matrix X X ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [spectralOperator, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h,
    Algebra.algebraMap_eq_smul_one]

/-- A single real orthogonal eigenbasis gives the polynomial calculus for
all polynomials simultaneously, on the original finite index type. -/
theorem symmetric_polynomial_calculus (A : Matrix X X ℝ) (hA : A.IsSymm) :
    ∃ (U : Matrix X X ℝ) (eigenvalue : X → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ p : ℝ[X], aeval A p = spectralOperator U (fun i => aeval (eigenvalue i) p) := by
  have hHerm : A.IsHermitian := by
    change A.conjTranspose = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  let U : Matrix X X ℝ := hHerm.eigenvectorUnitary
  let e := hHerm.eigenvalues
  have hstar : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hu : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.property
  have hu' : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.property
  have heq : A = spectralOperator U e := by
    change A = U * Matrix.diagonal e * Uᵀ
    rw [← hstar]
    exact hHerm.spectral_theorem
  refine ⟨U, e, hu', hu, fun p => ?_⟩
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, Algebra.algebraMap_self_apply]
    exact (spectral_constant U hu c).symm
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, spectralOperator]
    rw [show Matrix.diagonal (fun i => (aeval (e i)) p + (aeval (e i)) q) =
      Matrix.diagonal (fun i => (aeval (e i)) p) + Matrix.diagonal (fun i => (aeval (e i)) q)
      from (Matrix.diagonal_add _ _).symm, Matrix.mul_add, Matrix.add_mul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul, aeval_X]
    rw [map_mul] at ih
    rw [ih, heq, spectral_product U hu']
    congr 1
    funext i
    simp only [Pi.mul_apply, map_mul]

end Erdos64.HighEvenGirth

import Erdos64.DartSpectrum
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Erdos64.Nonbacktracking

open Module
open scoped BigOperators

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

/-- The (finite) support of the generalized eigenspace decomposition. -/
noncomputable def eigenSupport (f : End ℂ M) : Finset ℂ :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace).toFinset

private theorem trace_pow_one_root (g : End ℂ M) (z : ℂ)
    (hg : IsNilpotent (g - algebraMap ℂ _ z)) (t : ℕ) :
    LinearMap.trace ℂ M (g ^ t) = (finrank ℂ M : ℂ) * z ^ t := by
  induction t with
  | zero => simp [LinearMap.trace_one]
  | succ t ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z ((Commute.refl g).pow_left t) hg,
      ih, pow_succ]
    ring

/-- Trace of a power with algebraic multiplicities. The proof uses the
generalized eigenspaces, including nondiagonalizable matrices. -/
theorem trace_pow_eq_sum_eigenSupport (f : End ℂ M) (t : ℕ) :
    LinearMap.trace ℂ M (f ^ t) = ∑ z ∈ eigenSupport f,
      (finrank ℂ (f.maxGenEigenspace z) : ℂ) * z ^ t := by
  classical
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have maps (z : ℂ) := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) z
  have mpow (z : ℂ) : Set.MapsTo (f ^ t) (f.maxGenEigenspace z) (f.maxGenEigenspace z) :=
    Module.End.pow_apply_mem_of_forall_mem t (maps z)
  rw [LinearMap.trace_eq_sum_trace_restrict' hd
    (WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace) mpow]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Module.End.pow_restrict t (maps z)]
  apply trace_pow_one_root
  exact f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- (F1) before division by the common normalization. Real eigenvalues carry
their full multiplicity. The error depends on the order of the original graph. -/
theorem real_spectral_mass_le_dart_trace (hdeg : ∀ v, G.degree v ≤ 3)
    (t : ℕ) (ht : Even t) :
    let B : Matrix G.Dart G.Dart ℂ := matrix G
    let f : End ℂ (G.Dart → ℂ) := B.toLin'
    (∑ z ∈ (eigenSupport f).filter (fun z => z.im = 0),
      (finrank ℂ (f.maxGenEigenspace z) : ℝ) * |z.re| ^ t) ≤
      (B ^ t).trace.re + 3 * Fintype.card V * Real.sqrt 2 ^ t := by
  classical
  let B : Matrix G.Dart G.Dart ℂ := matrix G
  let f : End ℂ (G.Dart → ℂ) := B.toLin'
  let m (z : ℂ) := (finrank ℂ (f.maxGenEigenspace z) : ℝ)
  let s := eigenSupport f
  have ht' (k : ℕ) : (B ^ k).trace.re = ∑ z ∈ s, m z * (z ^ k).re := by
    have h := trace_pow_eq_sum_eigenSupport f k
    rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq] at h
    rw [h, Complex.re_sum]
    simp [s, m, Complex.mul_re]
  have hcard : (∑ z ∈ s, m z) ≤ 3 * Fintype.card V := by
    have he := ht' 0
    simp [Matrix.trace_one] at he
    rw [← he, SimpleGraph.dart_card_eq_sum_degrees]
    exact_mod_cast (show ∑ v, G.degree v ≤ 3 * Fintype.card V by
      calc
        _ ≤ ∑ _v : V, 3 := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = _ := by simp [Nat.mul_comm])
  have hn (z : ℂ) (hmem : z ∈ s) (hz : z.im ≠ 0) : ‖z‖ ≤ Real.sqrt 2 := by
    have he : f.HasUnifEigenvalue z ⊤ := by
      simpa [s, eigenSupport, Module.End.HasUnifEigenvalue] using hmem
    have hev : f.HasEigenvalue z := he.lt (show (0 : ℕ∞) < 1 by decide)
    obtain ⟨a, ha⟩ := hev.exists_hasEigenvector
    have h := normSq_le_two_of_nonreal_eigenvector hdeg hz a ha.2 ha.apply_eq_smul
    rw [← Complex.sq_norm] at h
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  change (∑ z ∈ s.filter _, m z * |z.re| ^ t) ≤ _
  rw [ht' t, Finset.sum_filter]
  have H : (∑ z ∈ s, if z.im = 0 then m z * |z.re| ^ t else 0) ≤
      ∑ z ∈ s, (m z * (z ^ t).re + m z * Real.sqrt 2 ^ t) := by
    apply Finset.sum_le_sum
    intro z hz
    have hm : 0 ≤ m z := Nat.cast_nonneg _
    split_ifs with h
    · have hre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
      have he : (z ^ t).re = |z.re| ^ t := by
        rw [ht.pow_abs, ← hre, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg hm (pow_nonneg (Real.sqrt_nonneg _) _))
    · have hb : -(Real.sqrt 2 ^ t) ≤ (z ^ t).re := calc
        _ ≤ -‖z ^ t‖ := by rw [norm_pow]; exact neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) (hn z hz h) _)
        _ ≤ _ := (abs_le.mp (Complex.abs_re_le_norm (z ^ t))).1
      nlinarith [mul_nonneg hm (show 0 ≤ (z ^ t).re + Real.sqrt 2 ^ t by linarith)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_right hcard (by positivity)) _)

end Erdos64.Nonbacktracking

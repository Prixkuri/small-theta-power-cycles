import Erdos64.DartTrace
import Erdos64.FiberWitness
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

namespace Erdos64.HighEvenGirth

open Erdos64.Nonbacktracking Erdos64.FiberCollision Module
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem trace_cast_darts (t : ℕ) :
    (matrix G (R := ℂ) ^ t).trace.re = ((matrix G (R := ℕ) ^ t).trace : ℝ) := by
  let h := Nat.castRingHom ℂ
  have hb : h.mapMatrix (matrix G (R := ℕ)) = matrix G (R := ℂ) := by
    ext d e
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, matrix, h, apply_ite]
  rw [← hb, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]
  simp [h]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The real spectral mass in (F1) without the common factor of 2⁻ᵗ. -/
noncomputable def realDartMass (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℝ := by
  classical
  let f : End ℂ (G.Dart → ℂ) := (matrix G (R := ℂ)).toLin'
  exact ∑ z ∈ (eigenSupport f).filter (fun z => z.im = 0),
    (finrank ℂ (f.maxGenEigenspace z) : ℝ) * |z.re| ^ t

/-- Above the nonreal band, a radius-maximizing root must be real. -/
theorem rate_pow_le_realDartMass [Nonempty G.Dart] {rate : ℝ}
    (hrate : Real.sqrt 2 < rate) (hρ : ENNReal.ofReal rate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    (hdeg : ∀ v, G.degree v ≤ 3) (t : ℕ) : rate ^ t ≤ realDartMass G t := by
  classical
  let B := matrix G (R := ℂ)
  let f : End ℂ (G.Dart → ℂ) := B.toLin'
  obtain ⟨z, hz, hmod⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  have hzn : rate ≤ ‖z‖ := by
    rw [← hmod] at hρ
    simpa [ENNReal.ofReal_eq_coe_nnreal (le_trans (Real.sqrt_nonneg _) hrate.le)] using
      (ENNReal.toReal_mono (ENNReal.coe_ne_top) hρ)
  have hs : z ∈ spectrum ℂ f := by
    change z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' B)
    rwa [AlgEquiv.spectrum_eq]
  have hev : f.HasEigenvalue z := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs
  have him : z.im = 0 := by
    by_contra hn
    obtain ⟨p, hp⟩ := hev.exists_hasEigenvector
    have h := normSq_le_two_of_nonreal_eigenvector hdeg hn p hp.2 hp.apply_eq_smul
    rw [← Complex.sq_norm] at h
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hre := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)
  have hnorm : ‖z‖ = |z.re| := by
    conv_lhs => rw [← hre, Complex.norm_real, Real.norm_eq_abs]
  have hmajor : f.maxGenEigenspace z ≠ ⊥ := Module.End.HasUnifEigenvalue.le le_top hev
  have hmem : z ∈ eigenSupport f := by simpa [eigenSupport] using hmajor
  have hdim : (1 : ℝ) ≤ finrank ℂ (f.maxGenEigenspace z) := by
    exact_mod_cast (Submodule.one_le_finrank_iff.mpr hmajor)
  unfold realDartMass
  calc
    _ ≤ |z.re| ^ t := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hrate.le) (hnorm ▸ hzn) _
    _ ≤ (finrank ℂ (f.maxGenEigenspace z) : ℝ) * |z.re| ^ t :=
      le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hdim
    _ ≤ _ := Finset.single_le_sum (f := fun u =>
      (finrank ℂ (f.maxGenEigenspace u) : ℝ) * |u.re| ^ t)
      (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨hmem, him⟩)

theorem realDartMass_le_dart_count (hdeg : ∀ v, G.degree v ≤ 3) {t : ℕ} (ht : Even t) :
    realDartMass G t ≤ ((matrix G (R := ℕ) ^ t).trace : ℝ) +
      3 * Fintype.card V * Real.sqrt 2 ^ t := by
  rw [← trace_cast_darts (G := G)]
  exact real_spectral_mass_le_dart_trace hdeg t ht

theorem rate_pow_le_dart_count [Nonempty G.Dart] {rate : ℝ}
    (hrate : Real.sqrt 2 < rate) (hρ : ENNReal.ofReal rate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    (hdeg : ∀ v, G.degree v ≤ 3) {t : ℕ} (ht : Even t) :
    rate ^ t ≤ ((matrix G (R := ℕ) ^ t).trace : ℝ) + 3 * Fintype.card V * Real.sqrt 2 ^ t :=
  (rate_pow_le_realDartMass hrate hρ hdeg t).trans (realDartMass_le_dart_count hdeg ht)

/-- Strict domination of colliding histories by the spectral main term
produces a cycle in the actual image graph. -/
theorem hasCycleLength_of_spectral_count [Nonempty G.Dart] {J : SimpleGraph W}
    (φ : G →g J) {rate : ℝ} (hrate : Real.sqrt 2 < rate)
    (hρ : ENNReal.ofReal rate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    (hdeg : ∀ v, G.degree v ≤ 3) {t : ℕ} (ht : Even t) (ht₃ : 3 ≤ t)
    (hbad : (badCount G φ t : ℝ) + 3 * Fintype.card V * Real.sqrt 2 ^ t < rate ^ t) :
    HasCycleLength J t := by
  apply hasCycleLength_of_badCount_lt_trace φ ht₃
  have h := rate_pow_le_dart_count hrate hρ hdeg ht
  exact_mod_cast (show (badCount G φ t : ℝ) < ((matrix G (R := ℕ) ^ t).trace : ℝ) by linarith)

/-- The terminal comparison of Sections 3.1 and 3.6. Both masses refer to
the same dart matrix, and the conclusion is a cycle in the target graph. -/
theorem hasCycleLength_of_quarter_mass [Nonempty G.Dart] {J : SimpleGraph W}
    (φ : G →g J) (hdeg : ∀ v, G.degree v ≤ 3) (hN : 4 ≤ Fintype.card V)
    (hρ : ENNReal.ofReal ((2 : ℝ) ^ (1/2 + 1/40000 : ℝ)) ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    {t : ℕ} (ht : Even t) (ht₃ : 3 ≤ t) (hl : 160000 * Real.logb 2 (Fintype.card V) ≤ t)
    (hbad : (badCount G φ t : ℝ) ≤ realDartMass G t / 4) : HasCycleLength J t := by
  let N : ℝ := Fintype.card V
  let α := (2 : ℝ) ^ (1/2 + 1/40000 : ℝ)
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hn₀ : 0 < N := by linarith
  have hb : (0 : ℝ) < 2 := by norm_num
  have hα : Real.sqrt 2 < α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hαpos : 0 < α := (Real.sqrt_nonneg _).trans_lt hα
  have hm := rate_pow_le_realDartMass hα hρ hdeg t
  have hratio : Real.sqrt 2 / α ≤ (2 : ℝ) ^ (-3/160000 : ℝ) := by
    dsimp [α]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hb]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hs := small_spectral_term hn₀ hl
  rw [Real.rpow_natCast, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hn₀.le, Real.rpow_two] at hs
  have hr : N * (Real.sqrt 2 / α) ^ t ≤ 1 / 16 := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hαpos.le) hratio t) hn₀.le
    _ ≤ _ := hs
    _ ≤ _ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hαpos t)] at hr
  have hf := realDartMass_le_dart_count hdeg ht
  change realDartMass G t ≤ _ + 3 * N * Real.sqrt 2 ^ t at hf
  have hd : 0 < realDartMass G t := (pow_pos hαpos t).trans_le hm
  apply hasCycleLength_of_badCount_lt_trace φ ht₃
  exact_mod_cast (show (badCount G φ t : ℝ) < ((matrix G (R := ℕ) ^ t).trace : ℝ) by
    nlinarith only [hr, hm, hf, hd, hbad])

end Erdos64.HighEvenGirth

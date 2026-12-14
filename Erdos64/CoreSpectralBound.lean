import Erdos64.FiberGram
import Erdos64.ProjectedTrace

namespace Erdos64.HighEvenGirth

open Nonbacktracking FiberCollision Module
open scoped BigOperators

/-- The unnormalized geometric factor in the tail bound. -/
noncomputable def tailFactor (c : ℝ) := c^2/(c^2-2)

private theorem log_two_lower : (7:ℝ)/12 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  have h' := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
  have e := Real.log_mul (show (3/2:ℝ) ≠ 0 by norm_num) (show (4/3:ℝ) ≠ 0 by norm_num)
  norm_num at h h' e
  linarith

/-- A uniform explicit bound for the two geometric denominators. -/
theorem reciprocal_cutoff_le {d : ℝ} (hd : 0 < d) :
    (1-(2:ℝ)^(-1/d))⁻¹ ≤ 1+12*d/7 := by
  let q := (2:ℝ)^(1/d)
  have hq : 1+(7/12)/d ≤ q := by
    dsimp [q]
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h := Real.add_one_le_exp (Real.log 2 * (1/d))
    have hh := div_le_div_of_nonneg_right log_two_lower hd.le
    rw [mul_one_div] at h ⊢
    linarith
  have hg : 0 < q-1 := by linarith [div_pos (by norm_num : (0:ℝ)<7/12) hd]
  have hq0 : 0 < q := by linarith
  have hden : 0 < 1-q⁻¹ := by
    rw [sub_pos, inv_lt_one₀ hq0]
    linarith
  rw [show (-1/d:ℝ) = -(1/d) by ring, Real.rpow_neg (by norm_num)]
  change (1-q⁻¹)⁻¹ ≤ _
  apply (inv_le_iff_one_le_mul₀ hden).mpr
  apply (le_of_mul_le_mul_right (a := q) ?_ hq0)
  rw [mul_assoc, sub_mul, inv_mul_cancel₀ hq0.ne', one_mul]
  have hlin : (7/12)/d ≤ q-1 := by linarith
  have hmult := (div_le_iff₀ hd).mp hlin
  nlinarith

theorem explicit_tailFactor_bounds :
    let c := (2:ℝ) ^ (1/2+1/160000 : ℝ)
    0 ≤ tailFactor c ∧ tailFactor c ≤ 160000 := by
  intro c
  have he : c ^ 2 = 2*(2:ℝ)^(1/80000:ℝ) := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show ((1/2+1/160000:ℝ)*(2:ℕ)) = 1+1/80000 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  let q := (2:ℝ)^(1/80000:ℝ)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq0 : q ≠ 0 := by linarith
  have hqm : q-1 ≠ 0 := by linarith
  have heq : tailFactor c = (1-(2:ℝ)^(-1/80000:ℝ))⁻¹ := by
    unfold tailFactor
    rw [he, show (-1/80000:ℝ) = -(1/80000) by norm_num,
      Real.rpow_neg (by norm_num)]
    change 2*q / (2*q-2) = (1-q⁻¹)⁻¹
    field_simp
  constructor
  · unfold tailFactor; rw [he]; change 0 ≤ 2*q / (2*q-2)
    exact div_nonneg (by linarith) (by linarith)
  · rw [heq]
    exact (reciprocal_cutoff_le (d := 80000) (by norm_num)).trans (by norm_num)

private theorem geometric_tail_sum {c a : ℝ} (hc : Real.sqrt 2 < c) (ha : 0 ≤ a) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (2:ℝ)^(m-i) * a^(2*i+2)) ≤
      tailFactor c * (max a c)^(2*m+2) := by
  let b := max a c
  have hc0 : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  have hb0 : 0 ≤ b := ha.trans (le_max_left _ _)
  have h2 : 2 < c^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),
      mul_pos (sub_pos.mpr hc) (add_pos_of_pos_of_nonneg hc0 (Real.sqrt_nonneg 2))]
  have hd : 0 < c^2-2 := by linarith
  have hfac : 1 ≤ tailFactor c := (le_div_iff₀ hd).mpr (by linarith)
  have hstep : 2 * tailFactor c + b^2 ≤ tailFactor c * b^2 := by
    have hb : c^2 ≤ b^2 := pow_le_pow_left₀ hc0.le (le_max_right _ _) 2
    have he : tailFactor c * (c^2-2) = c^2 := div_mul_cancel₀ _ hd.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr hfac) (sub_nonneg.mpr hb)]
  induction m with
  | zero =>
    simp only [Finset.sum_range_one, Nat.zero_sub, pow_zero, one_mul, mul_zero, zero_add]
    exact (pow_le_pow_left₀ ha (le_max_left _ _) _).trans
      (le_mul_of_one_le_left (pow_nonneg hb0 _) hfac)
  | succ m ih =>
    rw [Finset.sum_range_succ (n := m+1)]
    have hs : (∑ i ∈ Finset.range (m+1), (2:ℝ)^(m+1-i)*a^(2*i+2)) =
        2*∑ i ∈ Finset.range (m+1), (2:ℝ)^(m-i)*a^(2*i+2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show m+1-i=(m-i)+1 by have := Finset.mem_range.mp hi; omega, pow_succ]
      ring
    rw [hs]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hpow := pow_le_pow_left₀ ha (le_max_left a c) (2*(m+1)+2)
    change a ^ _ ≤ b ^ _ at hpow
    change _ ≤ tailFactor c * b^(2*(m+1)+2)
    simp only [show 2*(m+1)+2=(2*m+2)+2 by omega, pow_add _ (2*m+2) 2] at hpow ⊢
    change _ ≤ tailFactor c * b^(2*m+2) at ih
    nlinarith only [ih, hpow, mul_le_mul_of_nonneg_right hstep (pow_nonneg hb0 (2*m+2))]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Core open traces are controlled by the spectrum of the original dart
matrix, independently of the order of a later cubic completion (F4–F5). -/
theorem core_open_trace_le_real_mass (hc : ∀ x, G.degree x ≤ 3) {c : ℝ}
    (hs : Real.sqrt 2 < c) (m : ℕ) :
    ((openCount G (2*m+1)).trace : ℝ) ≤
      tailFactor c * (realDartMass G (2*m+2) + 3*Fintype.card V * c^(2*m+2)) := by
  classical
  let B := matrix G (R := ℂ)
  let f : End ℂ (G.Dart → ℂ) := B.toLin'
  let s := eigenSupport f
  let w (z : ℂ) := (finrank ℂ (f.maxGenEigenspace z) : ℝ)
  let T (n : ℕ) := ((matrix G (R := ℕ)^n).trace : ℝ)
  have tr (n : ℕ) : T n = ∑ z ∈ s, w z * (z^n).re := by
    have h := trace_pow_eq_sum_eigenSupport f n
    rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq] at h
    dsimp [T]
    rw [← trace_cast_darts, show (matrix G (R := ℂ)^n).trace = _ from h, Complex.re_sum]
    simp [s, w, Complex.mul_re]
  have dim : (∑ z ∈ s, w z) ≤ 3*Fintype.card V := by
    have h := tr 0
    simp [T, Matrix.trace_one] at h
    rw [← h, SimpleGraph.dart_card_eq_sum_degrees]
    exact_mod_cast (show ∑ v, G.degree v ≤ 3 * Fintype.card V from
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => hc v).trans_eq (by simp [Nat.mul_comm]))
  have band (z : ℂ) (hz : z ∈ s) (hi : z.im ≠ 0) : ‖z‖ ≤ c := by
    have he : f.HasUnifEigenvalue z ⊤ := by
      simpa [s, eigenSupport, Module.End.HasUnifEigenvalue] using hz
    have hev : f.HasEigenvalue z := he.lt (show (0 : ℕ∞) < 1 by decide)
    obtain ⟨a, ha⟩ := hev.exists_hasEigenvector
    have h := normSq_le_two_of_nonreal_eigenvector hc hi a ha.2 ha.apply_eq_smul
    rw [← Complex.sq_norm] at h
    apply le_trans _ hs.le
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  let n := 2*m+2
  have hc0 := (Real.sqrt_nonneg _).trans hs.le
  have hd : 0 < c^2-2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),
      mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg ((Real.sqrt_nonneg _).trans_lt hs)
        (Real.sqrt_nonneg 2))]
  have hf : 0 ≤ tailFactor c := div_nonneg (sq_nonneg _) hd.le
  have hF4 : ((openCount G (2*m+1)).trace : ℝ) ≤
      ∑ i ∈ Finset.range (m+1), (2:ℝ)^(m-i) * T (2*i+2) := by
    dsimp [T]
    exact_mod_cast even_open_trace_le G hc m
  apply hF4.trans
  simp_rw [tr, Finset.mul_sum]
  rw [Finset.sum_comm]
  have major (z : ℂ) (hz : z ∈ s) :
      (∑ i ∈ Finset.range (m+1), (2:ℝ)^(m-i) * (w z * (z^(2*i+2)).re)) ≤
        tailFactor c * ((if z.im=0 then w z * |z.re|^n else 0) + w z * c^n) := by
    have hw : 0 ≤ w z := Nat.cast_nonneg _
    calc
      _ ≤ w z * ∑ i ∈ Finset.range (m+1), (2:ℝ)^(m-i) * ‖z‖^(2*i+2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hr := (Complex.abs_re_le_norm (z^(2*i+2))).trans_eq (norm_pow _ _)
        have hle := (le_abs_self _).trans hr
        nlinarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(m-i)) hw)]
      _ ≤ w z * (tailFactor c * (max ‖z‖ c)^n) :=
        mul_le_mul_of_nonneg_left (geometric_tail_sum hs (norm_nonneg z) m) hw
      _ ≤ _ := by
        by_cases hi : z.im=0
        · have hre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)
          have hnorm : ‖z‖ = |z.re| := by conv_lhs => rw [← hre, Complex.norm_real, Real.norm_eq_abs]
          simp only [if_pos hi, hnorm]
          rcases le_total |z.re| c with h|h
          · rw [max_eq_right h]; nlinarith [mul_nonneg (mul_nonneg hf hw) (pow_nonneg (abs_nonneg z.re) n)]
          · rw [max_eq_left h]; nlinarith [mul_nonneg (mul_nonneg hf hw) (pow_nonneg hc0 n)]
        · rw [if_neg hi, zero_add, max_eq_right (band z hz hi)]; ring_nf; exact le_rfl
  apply (Finset.sum_le_sum major).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hf
  apply add_le_add _ (mul_le_mul_of_nonneg_right dim (pow_nonneg hc0 n))
  unfold realDartMass
  rw [Finset.sum_filter]

end Erdos64.HighEvenGirth

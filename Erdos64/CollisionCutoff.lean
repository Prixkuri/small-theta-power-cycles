import Erdos64.SpectralMoments
import Erdos64.ProjectedTrace

namespace Erdos64.HighEvenGirth

open Erdos64.Nonbacktracking Erdos64.FiberCollision
open scoped BigOperators

noncomputable section

def cutoffS : ℝ := (2 : ℝ)^(-1/2+1/160000 : ℝ)
def cutoffRate : ℝ := (2 : ℝ)^(1/2+1/40000 : ℝ)
def momentMultiplier : ℝ := 8*tailFactor (2*cutoffS)+1+2*pathConstant cutoffS
private def q : ℝ := (2 : ℝ)^(1/2+1/40000-1/160000 : ℝ)

private theorem two_mul_cutoff :
    2*cutoffS = (2 : ℝ)^(1/2+1/160000 : ℝ) := by
  unfold cutoffS
  conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  norm_num

theorem cutoff_above_edge : Real.sqrt 2 / 2 < cutoffS := by
  rw [Real.sqrt_eq_rpow, cutoffS]
  conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_sub (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

private theorem constants :
    0 ≤ pathConstant cutoffS ∧ pathConstant cutoffS ≤ 2 * 640000^(2 : ℕ) ∧
    0 ≤ tailFactor (2*cutoffS) ∧ tailFactor (2*cutoffS) ≤ 160000 := by
  have hk : Real.sqrt 2/2/cutoffS = (2 : ℝ)^(-1/160000 : ℝ) := by
    rw [cutoffS, Real.sqrt_eq_rpow]
    conv_lhs => lhs; rhs; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_sub (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1
    norm_num
  have hsmall : (2 : ℝ)^(-1/160000 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC : pathConstant cutoffS =
      2 * (1-(2:ℝ)^(-1/160000 : ℝ))⁻¹ := by rw [pathConstant, hk, div_eq_mul_inv]
  have h := reciprocal_cutoff_le (d := 160000) (by norm_num)
  have ht := explicit_tailFactor_bounds
  rw [two_mul_cutoff]
  refine ⟨?_, ?_, ht.1, ht.2⟩
  · rw [hC]
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le))
  · rw [hC]
    linarith

private theorem multiplier_one : 1 ≤ momentMultiplier := by
  unfold momentMultiplier
  linarith [constants.1, constants.2.2.1]

private theorem q_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
private theorem rate_pos : 0 < cutoffRate := Real.rpow_pos_of_pos (by norm_num) _

/-- The lower endpoint for the length absorbs the entire number of core
vertices into the exponential main term. -/
theorem cutoff_short_mass {N t : ℕ} (hN : 0 < N)
    (ht : 160000 * Real.logb 2 (N : ℝ) ≤ t) :
    (N : ℝ) * q^t ≤ cutoffRate^t := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, q, cutoffRate,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  conv_lhs => lhs; rw [← Real.rpow_logb (b := (2:ℝ)) (by norm_num) (by norm_num) hN']
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem cutoff_small_mass {N t : ℕ} (hN : 0 < N)
    (ht : 160000 * Real.logb 2 (N : ℝ) ≤ t) :
    (N : ℝ) * (2*cutoffS)^t ≤ cutoffRate^t := by
  apply le_trans _ (cutoff_short_mass hN ht)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by unfold cutoffS; positivity)
  rw [two_mul_cutoff, q]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem graph_cutoff_small_mass {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty G.Dart] (hdeg : ∀ v, G.degree v ≤ 3)
    (hρ : ENNReal.ofReal cutoffRate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    {t : ℕ} (ht : 160000 * Real.logb 2 (Fintype.card V) ≤ t) :
    (Fintype.card V : ℝ)*(2*cutoffS)^t ≤ realDartMass G t := by
  letI : Nonempty V := ⟨(Classical.choice (inferInstance : Nonempty G.Dart)).fst⟩
  apply (cutoff_small_mass Fintype.card_pos ht).trans
  apply rate_pow_le_realDartMass _ hρ hdeg t
  rw [Real.sqrt_eq_rpow, cutoffRate]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

private theorem ratio :
    (2*cutoffS) / q = (2 : ℝ)^(-1/80000 : ℝ) := by
  rw [two_mul_cutoff, q, ← Real.rpow_sub (by norm_num)]
  congr 1
  norm_num

set_option exponentiation.threshold 512 in
theorem size_bounds {n N : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hN : 2*(n:ℝ)/5 ≤ N) :
    4 ≤ N ∧ 2^(2^(332:ℕ)) ≤ N := by
  have he : 4 ≤ 2^(400:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 2 ≤ 400)
  have hn' : 7 ≤ n := (show 7 ≤ 2^(4:ℕ) by decide).trans
    ((Nat.pow_le_pow_right (by decide) he).trans hn)
  have hbig := core_order_ge_pow_pow (k := 399) hn hn' hN
  have h332 : 2^(2^(332:ℕ)) ≤ N := (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by decide : 332 ≤ 399))).trans hbig
  exact ⟨(show 4 ≤ 2^(2:ℕ) by decide).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd (by positivity)
      (dvd_pow_self (2:ℕ) (by decide : 332 ≠ 0)))).trans h332), h332⟩

private theorem half_girth_rounding (g : ℕ) : g ≤ 2*((g-1)/2)+2 := by omega
private theorem time_split {t g : ℕ} (hg : 2*g ≤ t) :
    t-2*((g-1)/2)+2*((g-1)/2)=t := by omega

/-- This inequality discharges the last, high-order collision factor in
F12. The cutoff, core order, and time window are the original graph
parameters, not assumed numerical small-error bounds. -/
theorem cutoff_quarter {n N t g : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hNlo : 2*(n:ℝ)/5 ≤ N) (hNhi : N ≤ 15*n)
    (hg : ⌈200000 * Real.logb 2 (Real.logb 2 (15 * (n:ℝ)))⌉₊ ≤ g)
    (ht : (t:ℝ) ≤ 320000 * Real.logb 2 (N:ℝ)) :
    8 * (pathConstant cutoffS)^2 * momentMultiplier * (t:ℝ)^2 *
      ((2*cutoffS)/q)^(2*((g-1)/2)) ≤ 1/4 := by
  let A := 8 * (pathConstant cutoffS)^2 * momentMultiplier
  let h := 2*((g-1)/2)
  let L := Real.logb 2 (N:ℝ)
  have hNfour := (size_bounds hn hNlo).1
  have hN' : (1:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) hNfour)
  have hL : 0 < L := Real.logb_pos (by norm_num) hN'
  have hcmp : Real.logb 2 L ≤ Real.logb 2 (Real.logb 2 (15*(n:ℝ))) := by
    apply Real.logb_le_logb_of_le (by norm_num) hL
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hNhi)
  have hg' : (200000 : ℝ)*Real.logb 2 L ≤ g := by
    apply (mul_le_mul_of_nonneg_left hcmp (by norm_num)).trans
    exact (Nat.le_ceil _).trans (by exact_mod_cast hg)
  have hh : (200000 : ℝ) * Real.logb 2 L - 2 ≤ h := by
    have hnat : g ≤ h+2 := half_girth_rounding g
    have hreal : (g:ℝ) ≤ h+2 := by exact_mod_cast hnat
    linarith only [hg',hreal]
  have hdec := projection_error_decay hN' (Nat.cast_nonneg t) ht hh
  have hthreshold := spectral_order_threshold constants.1 constants.2.2.1
    constants.2.1 constants.2.2.2
  let K := (320000:ℝ)^2 * (2:ℝ)^(1/40000:ℝ)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (zero_le_one.trans multiplier_one)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hNpow : (2:ℝ)^((4*A*K)^2) ≤ N := by
    have hglobal : max 4 ((2:ℝ)^((4*A*(320000:ℝ)^2*(2:ℝ)^(1/40000:ℝ))^2)) ≤ (N:ℝ) :=
      Nat.ceil_le.mp (hthreshold.trans (size_bounds hn hNlo).2)
    rw [show 4*A*K = 4*A*(320000:ℝ)^2*(2:ℝ)^(1/40000:ℝ) by dsimp [K]; ring]
    exact (le_max_right _ _).trans hglobal
  have hsquared := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _) hNpow
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hsquared
  change (4*A*K)^2 ≤ L at hsquared
  have hroot : 4*A*K ≤ Real.sqrt L := (Real.le_sqrt_of_sq_le hsquared)
  have hinv : L^(-1/2:ℝ) = (Real.sqrt L)⁻¹ := by
    rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg hL.le, ← Real.sqrt_eq_rpow]
  change A*(t:ℝ)^2*(((2*cutoffS)/q)^h) ≤ _
  rw [ratio]
  have hhdec := mul_le_mul_of_nonneg_left hdec hA
  change A * ((t:ℝ)^2 * ((2:ℝ)^(-1/80000:ℝ))^(h:ℝ)) ≤ A*(K*L^(-1/2:ℝ)) at hhdec
  rw [Real.rpow_natCast] at hhdec
  rw [mul_assoc]
  apply hhdec.trans
  rw [hinv, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hL)).mpr
  linarith

/-- Apply the short-moment interpolation to the actual coefficients in
the two-cut estimate and compare the result directly to the real dart
mass. All powers here are unnormalized. -/
theorem bad_le_quarter_of_moments {I : Type*} [Fintype I] (w b : I → ℝ)
    {n N t g : ℕ} {bad D : ℝ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hNlo : 2*(n:ℝ)/5 ≤ N) (hNhi : N ≤ 15*n)
    (hg : ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ g)
    (htlo : 160000*Real.logb 2 (N:ℝ) ≤ t) (hthi : (t:ℝ) ≤ 320000*Real.logb 2 (N:ℝ))
    (hgt : 2*g ≤ t) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hsize : ∑ i, w i = N) (hD : cutoffRate^t ≤ D)
    (hfull : ∑ i, w i*b i^t ≤ momentMultiplier*D)
    (hbad : bad ≤ (t:ℝ)^2 * ((pathConstant cutoffS)^2 *
      (8*(2*cutoffS)^(2*((g-1)/2))) *
      (∑ i, w i * b i^(t-2*((g-1)/2))))) :
    bad ≤ D/4 := by
  let h := 2*((g-1)/2)
  let C := pathConstant cutoffS
  let c := 2*cutoffS
  have htN := (size_bounds hn hNlo).1
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) htN
  have htpos : 0 < t := by
    have hn' : 1 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) htN)
    have hlog := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn'
    exact Nat.cast_pos.mp (show (0:ℝ) < t by linarith only [hlog,htlo])
  have hsplit : t-h+h = t := time_split hgt
  have hD₀ := (pow_nonneg rate_pos.le t).trans hD
  have hqraw := (cutoff_short_mass hN htlo).trans hD
  have hscaled : D ≤ momentMultiplier * D := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right multiplier_one hD₀
  have hinterp : (∑ i, w i*b i^(t-h))*q^h ≤ momentMultiplier*D := by
    apply weighted_short_moment b w q_pos.le hw hb
    · rwa [hsplit]
    · rwa [hsplit]
    · rw [hsplit, hsize]
      exact hqraw.trans hscaled
  have hqpow := pow_pos q_pos h
  have hshort := (le_div_iff₀ hqpow).mpr hinterp
  have hc : 0 ≤ c := by dsimp [c,cutoffS]; positivity
  have hquarter := cutoff_quarter hn hNlo hNhi hg hthi
  change 8*C^2*momentMultiplier*(t:ℝ)^2*(c/q)^h ≤ 1/4 at hquarter
  calc
    bad ≤ (t:ℝ)^2 * (C^2*(8*c^h)*(∑ i, w i*b i^(t-h))) := hbad
    _ ≤ (t:ℝ)^2 * (C^2*(8*c^h)*(momentMultiplier*D/q^h)) := by gcongr
    _ = (8*C^2*momentMultiplier*(t:ℝ)^2*(c/q)^h)*D := by rw [div_pow]; ring
    _ ≤ _ := by simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hquarter hD₀

end
end Erdos64.HighEvenGirth

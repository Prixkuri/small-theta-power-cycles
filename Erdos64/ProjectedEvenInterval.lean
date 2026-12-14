import Erdos64.DilationMoments
import Erdos64.CollisionCutoff

namespace Erdos64.HighEvenGirth

open Erdos64.Nonbacktracking Erdos64.FiberCollision

variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] {J : SimpleGraph W}

private theorem of_moment_comparison (φ : G →g J) (hφ : ∀ x, Set.InjOn φ (G.neighborSet x))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hρ : ENNReal.ofReal cutoffRate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    (hN : 4 ≤ Fintype.card V) (hg₅ : 5 ≤ J.girth)
    {t : ℕ} (hte : Even t) (htlo : 160000*Real.logb 2 (Fintype.card V) ≤ t)
    (finish : ∀ w b : PathDilation.Layers t V → ℝ, 2*J.girth ≤ t →
      (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ b k) → ∑ k, w k = (Fintype.card V:ℝ) →
      cutoffRate^t ≤ realDartMass G t →
      ∑ k, w k*b k^t ≤ momentMultiplier*realDartMass G t →
      (badCount G φ t : ℝ) ≤ (t:ℝ)^2 * ((pathConstant cutoffS)^2 *
        (8*(2*cutoffS)^(2*((J.girth-1)/2))) * ∑ k, w k*b k^(t-2*((J.girth-1)/2))) →
      (badCount G φ t : ℝ) ≤ realDartMass G t/4) : HasCycleLength J t := by
  classical
  have hlog : 1 ≤ Real.logb 2 (Fintype.card V:ℝ) := by
    rw [← Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 2 ≤ Fintype.card V by omega))
  have ht₃ : 3 ≤ t := by exact_mod_cast (show (3:ℝ) ≤ t by linarith)
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rcases hdeg x with h|h <;> omega)
  letI : Nonempty G.Dart := ⟨⟨(x,y),hy⟩⟩
  have hd (v : V) : G.degree v ≤ 3 := by rcases hdeg v with h|h <;> omega
  have hr : Real.sqrt 2 < cutoffRate := by
    rw [Real.sqrt_eq_rpow, cutoffRate]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hD := rate_pow_le_realDartMass hr hρ hd t
  apply hasCycleLength_of_quarter_mass φ hd hN hρ hte ht₃ htlo
  by_cases hgt : 2*J.girth ≤ t
  · let j := (J.girth-1)/2
    have hj : j-1+1=j := by dsimp [j]; omega
    have hhalf : 2*(j-1+1) < J.girth := by dsimp [j]; omega
    obtain ⟨b,w,hb,hw,hsize,hfull,hbad⟩ := exists_projected_moments φ hφ hdeg hte (j-1) hhalf
      (by omega) cutoff_above_edge (graph_cutoff_small_mass hd hρ htlo)
    rw [hj] at hbad
    exact finish w b hgt hw hb hsize hD hfull hbad
  · rw [badCount_eq_zero_of_half_lt_girth φ hφ t (by omega), Nat.cast_zero]
    exact div_nonneg ((pow_nonneg ((Real.sqrt_nonneg _).trans hr.le) t).trans hD) (by norm_num)

/-- The projected interval lemma at the explicit order bound. A single
subcubic source and the same locally injective homomorphism work for the
whole even interval. The conclusion is a simple cycle in the target graph. -/
theorem projected_even_interval (φ : G →g J) (hφ : ∀ x, Set.InjOn φ (G.neighborSet x))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hρ : ENNReal.ofReal cutoffRate ≤ spectralRadius ℂ (matrix G (R := ℂ)))
    {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hNlo : 2*(n:ℝ)/5 ≤ Fintype.card V) (hNhi : Fintype.card V ≤ 15*n)
    (hg : ⌈200000 * Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ J.girth)
    {t : ℕ} (hte : Even t) (htlo : 160000*Real.logb 2 (Fintype.card V) ≤ t)
    (hthi : (t:ℝ) ≤ 320000*Real.logb 2 (Fintype.card V)) : HasCycleLength J t :=
  of_moment_comparison φ hφ hdeg hρ (size_bounds hn hNlo).1
    ((explicit_cutoff_bound hn).1.trans hg) hte htlo fun w b =>
      bad_le_quarter_of_moments w b hn hNlo hNhi hg htlo hthi

end Erdos64.HighEvenGirth

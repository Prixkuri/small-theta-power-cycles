import Erdos64.Nonbacktracking
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos64.SpectralGrowth

open scoped BigOperators Topology
open Filter

variable {I : Type*} [Fintype I]

/-- The local log-sum inequality, using natural logarithms. Here `b`
counts transitions, so every transition of positive probability has at
least one copy. Terms of zero probability contribute zero. -/
private theorem row_log (p x : I → ℝ) (b : I → ℕ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hx : ∀ j, 0 < x j)
    (hb : ∀ j, 0 < p j → 0 < b j) :
    (∑ j, p j * Real.log (x j)) - (∑ j, p j * Real.log (p j)) ≤
      Real.log (∑ j, (b j : ℝ) * x j) := by
  let y := ∑ j, (b j : ℝ) * x j
  have hpex : ∃ j, 0 < p j := by
    by_contra! h
    have he (j) : p j = 0 := le_antisymm (h j) (hp j)
    simp [he] at hs
  obtain ⟨j, hj⟩ := hpex
  have hy : 0 < y := (mul_pos (by exact_mod_cast hb j hj) (hx j)).trans_le
    (Finset.single_le_sum (f := fun l => (b l : ℝ) * x l)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hx l).le) (Finset.mem_univ j))
  have hterm (j) : p j * (Real.log (x j) - Real.log (p j) - Real.log y) ≤
      ((b j : ℝ) * x j) / y - p j := by
    rcases (hp j).eq_or_lt with hz | hpos
    · rw [← hz]
      simpa using div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx j).le) hy.le
    · have h := Real.log_le_sub_one_of_pos (div_pos (div_pos (hx j) hpos) hy)
      rw [Real.log_div (div_ne_zero (hx j).ne' hpos.ne') hy.ne',
        Real.log_div (hx j).ne' hpos.ne'] at h
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      have hm : p j * (x j / p j / y - 1) = x j / y - p j := by
        field_simp
      rw [hm] at hmul
      apply hmul.trans
      have hb' : (1 : ℝ) ≤ b j := by exact_mod_cast hb j hpos
      gcongr
      simpa using mul_le_mul_of_nonneg_right hb' (hx j).le
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    hs, one_mul] at hsum
  change _ ≤ y / y - 1 at hsum
  rw [div_self hy.ne'] at hsum
  change _ ≤ Real.log y
  dsimp [y] at *
  linarith

variable [DecidableEq I]

/-- Number of open trajectories starting in a specified state. -/
def rowCount (B : Matrix I I ℕ) (k : ℕ) (i : I) : ℕ := ∑ j, (B ^ k) i j

private theorem rowCount_succ (B : Matrix I I ℕ) (k : ℕ) (i : I) :
    rowCount B (k+1) i = ∑ j, B i j * rowCount B k j := by
  simp only [rowCount, pow_succ', Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

variable (B : Matrix I I ℕ) (P : Matrix I I ℝ) (π : I → ℝ)

/-- Natural-log entropy per stationary transition. -/
noncomputable def entropyRate := -(∑ i, π i * ∑ j, P i j * Real.log (P i j))

private theorem rowCount_pos (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsupp : ∀ i j, 0 < P i j → 0 < B i j) (k : ℕ) (i : I) :
    0 < rowCount B k i := by
  induction k generalizing i with
  | zero => simp [rowCount, Matrix.one_apply]
  | succ k ih =>
    rw [rowCount_succ]
    have hh : 0 < ∑ j, P i j := by rw [hrow]; norm_num
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hP i j)).mp hh
    exact (Nat.mul_pos (hsupp i j hj) (ih j)).trans_le
      (Finset.single_le_sum (f := fun l => B i l * rowCount B k l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- Entropy times the number of steps is bounded by the stationary mean
of the logarithms of the actual row counts of the matrix power. -/
theorem entropy_le_mean_log_rowCount (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j)
    (hsupp : ∀ i j, 0 < P i j → 0 < B i j) (k : ℕ) :
    k * entropyRate P π ≤ ∑ i, π i * Real.log (rowCount B k i) := by
  induction k with
  | zero => simp [rowCount, Matrix.one_apply]
  | succ k ih =>
    let x := fun j => (rowCount B k j : ℝ)
    have hlog (i) := row_log (P i) x (B i) (hP i) (hrow i)
      (fun j => by dsimp [x]; exact_mod_cast rowCount_pos B P hP hrow hsupp k j) (hsupp i)
    have hstep := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hlog i) (hπ i))
    have hsteady :
        (∑ i, π i * ∑ j, P i j * Real.log (x j)) = ∑ j, π j * Real.log (x j) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hstat]
    simp only [mul_sub, Finset.sum_sub_distrib, hsteady] at hstep
    simp only [rowCount_succ, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    unfold entropyRate at *
    dsimp [x] at hstep
    linarith

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The spectral radius of the complex matrix bounds the exponential of
the entropy rate of every supported stationary transition law. This
compares the open row counts with the maximum absolute row sum at every
power, then applies Gelfand's formula. -/
theorem exp_entropy_le_spectralRadius (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hstat : ∀ j, ∑ i, π i * P i j = π j)
    (hsupp : ∀ i j, 0 < P i j → 0 < B i j) :
    ENNReal.ofReal (Real.exp (entropyRate P π)) ≤
      spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix B) := by
  let A := (Nat.castRingHom ℂ).mapMatrix B
  have hex : Nonempty I := by
    by_contra! h
    letI := h
    simp at hπsum
  letI := hex
  have hcount (k : ℕ) (i : I) : (rowCount B k i : ℝ) ≤ ‖A ^ k‖ := by
    rw [Matrix.linfty_opNorm_def, ← map_pow]
    have h := Finset.le_sup (s := Finset.univ)
      (f := fun i : I => ∑ j, ‖((Nat.castRingHom ℂ).mapMatrix (B ^ k)) i j‖₊)
      (Finset.mem_univ i)
    apply le_trans _ (NNReal.coe_le_coe.mpr h)
    simp [rowCount, RingHom.mapMatrix, Matrix.map_apply]
  have hpowers (k : ℕ) : Real.exp (entropyRate P π) ^ k ≤ ‖A ^ k‖ := by
    have h := entropy_le_mean_log_rowCount B P π hP hrow hπ hstat hsupp k
    have hpos (i : I) : (0 : ℝ) < rowCount B k i := by
      exact_mod_cast rowCount_pos B P hP hrow hsupp k i
    have hid := Classical.choice hex
    have hnorm := (hpos hid).trans_le (hcount k hid)
    have hbound := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i) (hcount k i)) (hπ i)
    rw [← Finset.sum_mul, hπsum, one_mul] at hbound
    have hexp := Real.exp_le_exp.mpr (h.trans hbound)
    simpa only [Real.exp_nat_mul, Real.exp_log hnorm] using hexp
  apply ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  filter_upwards [eventually_ge_atTop 1] with k hk
  apply ENNReal.ofReal_le_ofReal
  rw [one_div, ← Real.pow_rpow_inv_natCast (Real.exp_pos (entropyRate P π)).le
    (show k ≠ 0 by omega)]
  exact Real.rpow_le_rpow (pow_nonneg (Real.exp_pos _).le _) (hpowers k)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Specialization to the graph's actual directed-edge matrix. -/
theorem dart_entropy_le_spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Matrix G.Dart G.Dart ℝ) (π : G.Dart → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hstat : ∀ j, ∑ i, π i * P i j = π j)
    (hsupp : ∀ i j, 0 < P i j → Nonbacktracking.CanFollow i j) :
    ENNReal.ofReal (Real.exp (entropyRate P π)) ≤
      spectralRadius ℂ (Nonbacktracking.matrix G (R := ℂ)) := by
  have hs (i j : G.Dart) (h : 0 < P i j) :
      0 < Nonbacktracking.matrix G (R := ℕ) i j := by
    simp [Nonbacktracking.matrix, hsupp i j h]
  have he : (Nat.castRingHom ℂ).mapMatrix (Nonbacktracking.matrix G (R := ℕ)) =
      Nonbacktracking.matrix G (R := ℂ) := by
    ext i j
    by_cases h : Nonbacktracking.CanFollow i j <;>
      simp [Nonbacktracking.matrix, RingHom.mapMatrix, Matrix.map_apply, h]
  rw [← he]
  exact exp_entropy_le_spectralRadius _ P π hP hrow hπ hπsum hstat hs

section UniformDarts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Nonbacktracking

private theorem succ_card (d : G.Dart) :
    (Finset.univ.filter (CanFollow d)).card = G.degree d.snd - 1 := by
  have he : Finset.univ.filter (CanFollow d) = (outgoing G d.snd).erase d.symm := by
    ext e
    simp [CanFollow, SimpleGraph.DartAdj, outgoing, and_comm, eq_comm]
  rw [he, Finset.card_erase_of_mem (by simp [outgoing]), card_outgoing]

/-- Choose uniformly among the legal successors of a dart. -/
noncomputable def uniformStep (d e : G.Dart) : ℝ :=
  if CanFollow d e then ((G.degree d.snd - 1 : ℕ) : ℝ)⁻¹ else 0

theorem uniformStep_row (hdeg : ∀ v, 2 ≤ G.degree v) (d : G.Dart) :
    ∑ e, uniformStep G d e = 1 := by
  classical
  have hne : ((G.degree d.snd - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show G.degree d.snd - 1 ≠ 0 by have := hdeg d.snd; omega)
  simp only [uniformStep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    succ_card, mul_inv_cancel₀ hne]

theorem uniformStep_column (hdeg : ∀ v, 2 ≤ G.degree v) (e : G.Dart) :
    ∑ d, uniformStep G d e = 1 := by
  let s : G.Dart ≃ G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_symm,
      SimpleGraph.Dart.symm_symm⟩
  calc
    ∑ d, uniformStep G d e = ∑ d, uniformStep G e.symm d := by
      apply Fintype.sum_equiv s
      intro d
      change uniformStep G d e = uniformStep G e.symm d.symm
      by_cases hd : CanFollow d e
      · have he : d.toProd.2 = e.toProd.1 := hd.1
        simp [uniformStep, hd, (canFollow_symm_iff d e).mp hd]
        exact congrArg (fun v => G.degree v - 1) he
      · simp [uniformStep, hd, (canFollow_symm_iff d e).not.mp hd]
    _ = 1 := uniformStep_row G hdeg _

/-- The uniform choice gives the mean log branching factor as a spectral
lower bound. No connectivity, aperiodicity, or regularity is needed. -/
theorem uniform_growth [Nonempty G.Dart] (hdeg : ∀ v, 2 ≤ G.degree v) :
    ENNReal.ofReal (Real.exp ((∑ d : G.Dart, Real.log (G.degree d.snd - 1 : ℕ)) /
      Fintype.card G.Dart)) ≤ spectralRadius ℂ (matrix G (R := ℂ)) := by
  let π := fun _ : G.Dart => (Fintype.card G.Dart : ℝ)⁻¹
  have hc : (Fintype.card G.Dart : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp (i j) : 0 ≤ uniformStep G i j := by unfold uniformStep; split <;> positivity
  have hmass : ∑ i, π i = 1 := by simp [π, hc]
  have hstat (j) : ∑ i, π i * uniformStep G i j = π j := by
    simp [π, ← Finset.mul_sum, uniformStep_column G hdeg]
  have hsupp (i j) (h : 0 < uniformStep G i j) : CanFollow i j := by
    by_contra hn
    simp [uniformStep, hn] at h
  have hbound := dart_entropy_le_spectralRadius G (uniformStep G) π hp (uniformStep_row G hdeg)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hmass hstat hsupp
  have hsum (i : G.Dart) : (∑ j, uniformStep G i j * Real.log (uniformStep G i j)) =
      -Real.log (G.degree i.snd - 1 : ℕ) := by
    calc
      _ = ∑ j, uniformStep G i j * (-Real.log (G.degree i.snd - 1 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : CanFollow i j <;> simp [uniformStep, h, Real.log_inv]
      _ = _ := by rw [← Finset.sum_mul, uniformStep_row G hdeg, one_mul]
  simpa [entropyRate, π, hsum, ← Finset.mul_sum, div_eq_inv_mul] using hbound

private theorem sum_targets (f : V → ℝ) :
    ∑ d : G.Dart, f d.snd = ∑ v, (G.degree v : ℝ) * f v := by
  let s : G.Dart ≃ G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_symm,
      SimpleGraph.Dart.symm_symm⟩
  calc
    ∑ d : G.Dart, f d.snd = ∑ d : G.Dart, f d.fst := Fintype.sum_equiv s _ _ (fun _ => rfl)
    _ = ∑ d : G.Dart, ∑ v : V, if d.fst = v then f v else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        G.dart_fst_fiber_card_eq_degree]

def trivalent := Finset.univ.filter (fun v => G.degree v = 3)

omit [DecidableEq V] in
theorem dart_card_two_three (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    Fintype.card G.Dart = 2 * Fintype.card V + (trivalent G).card := by
  rw [G.dart_card_eq_sum_degrees]
  calc
    ∑ v, G.degree v = ∑ v, (2 + (if G.degree v = 3 then 1 else 0) : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases hdeg v with h | h <;> simp [h]
    _ = _ := by simp [Finset.sum_add_distrib, trivalent, mul_comm]

/-- The degree-two/degree-three formula on the actual dart matrix,
with both the number of vertices and the number of degree-three vertices
read from the graph. -/
theorem degree_two_three_growth [Nonempty G.Dart]
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    let a : ℕ := (Finset.univ.filter (fun v => G.degree v = 3)).card
    ENNReal.ofReal ((2 : ℝ) ^ (3 * (a : ℝ) / (2 * Fintype.card V + a))) ≤
      spectralRadius ℂ (matrix G (R := ℂ)) := by
  classical
  let a := (Finset.univ.filter (fun v => G.degree v = 3)).card
  have hcard : Fintype.card G.Dart = 2 * Fintype.card V + a := dart_card_two_three G hdeg
  have hlogs : ∑ d : G.Dart, Real.log (G.degree d.snd - 1 : ℕ) =
      (a : ℝ) * (3 * Real.log 2) := by
    rw [sum_targets G (fun v => Real.log (G.degree v - 1 : ℕ))]
    calc
      _ = ∑ v, (if G.degree v = 3 then 3 * Real.log 2 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        rcases hdeg v with h | h <;> norm_num [h]
      _ = _ := by simp [← Finset.sum_filter, a]
  have h := uniform_growth G (fun v => by rcases hdeg v with h | h <;> omega)
  rw [hlogs, hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  change ENNReal.ofReal ((2 : ℝ) ^ (3 * (a : ℝ) / (2 * Fintype.card V + a))) ≤ _
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  convert h using 3
  ring

/-- Extra mass is needed only on edges directly joining two degree-three
vertices. Keeping the other components at baseline mass makes every
transition row available for normalization. -/
noncomputable def tiltMass (d : G.Dart) : ℝ :=
  if G.degree d.fst = 3 ∧ G.degree d.snd = 3 then 402 else 400

omit [DecidableEq V] in
private theorem mass_symm (d : G.Dart) : tiltMass G d.symm = tiltMass G d := by
  simp [tiltMass, and_comm]

omit [DecidableEq V] in
private theorem mass_bounds (d : G.Dart) : 400 ≤ tiltMass G d ∧ tiltMass G d ≤ 402 := by
  unfold tiltMass
  split <;> norm_num

private def nextDarts (d : G.Dart) := (outgoing G d.snd).erase d.symm

private theorem mem_next (d e : G.Dart) : e ∈ nextDarts G d ↔ CanFollow d e := by
  simp [nextDarts, outgoing, CanFollow, SimpleGraph.DartAdj, eq_comm, and_comm]

private theorem card_next (d : G.Dart) : (nextDarts G d).card = G.degree d.snd - 1 := by
  rw [nextDarts, Finset.card_erase_of_mem (by simp [outgoing]), card_outgoing]

/-- At a trivalent vertex the flow between two distinct ports is half
the sum of their masses minus half the third port's mass. Its expression
via the full sum around the vertex makes the reversal symmetry explicit. -/
noncomputable def tiltFlow (d e : G.Dart) : ℝ :=
  if CanFollow d e then
    if G.degree d.snd = 3 then
      tiltMass G d + tiltMass G e - (∑ f ∈ outgoing G d.snd, tiltMass G f) / 2
    else tiltMass G d
  else 0

private theorem flow_three {d a b : G.Dart} (hg : G.degree d.snd = 3) (hab : a ≠ b)
    (hn : nextDarts G d = {a,b}) :
    tiltFlow G d a = (tiltMass G d + tiltMass G a - tiltMass G b) / 2 := by
  have hm : CanFollow d a := (mem_next G _ _).mp (by simp [hn])
  have hr : d.symm ∈ outgoing G d.snd := by simp [outgoing]
  have hsum := Finset.sum_erase_add (outgoing G d.snd) (tiltMass G) hr
  change (∑ j ∈ nextDarts G d, tiltMass G j) + tiltMass G d.symm = _ at hsum
  rw [hn, Finset.sum_pair hab, mass_symm] at hsum
  rw [tiltFlow, if_pos hm, if_pos hg, ← hsum]
  ring

private theorem tilt_row_data (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (d : G.Dart) :
    (∀ e, 0 ≤ tiltFlow G d e) ∧ (∑ e, tiltFlow G d e) = tiltMass G d := by
  have hz (e) (h : e ∉ nextDarts G d) : tiltFlow G d e = 0 := by
    simp [tiltFlow, (mem_next G d e).not.mp h]
  have heq : (∑ e, tiltFlow G d e) = ∑ e ∈ nextDarts G d, tiltFlow G d e := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hz e he)
  rw [heq]
  rcases hdeg d.snd with h | h
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by simp [card_next G, h] :
        (nextDarts G d).card = 1)
    have hf : CanFollow d e := (mem_next G d e).mp (by simp [he])
    have hv : tiltFlow G d e = tiltMass G d := by simp [tiltFlow, hf, h]
    refine ⟨fun j => ?_, by simp [he, hv]⟩
    by_cases hje : j = e
    · rw [hje, hv]
      linarith [(mass_bounds G d).1]
    · rw [hz _ (by simp [he, hje])]
  · obtain ⟨a,b,hab,hn⟩ := Finset.card_eq_two.mp (by simp [card_next G, h] :
        (nextDarts G d).card = 2)
    have ha := flow_three G h hab hn
    have hb := flow_three G h hab.symm (hn.trans (Finset.pair_comm _ _))
    refine ⟨fun j => ?_, by rw [hn, Finset.sum_pair hab, ha, hb]; ring⟩
    by_cases hja : j = a
    · rw [hja, ha]
      linarith [(mass_bounds G d).1, (mass_bounds G a).1, (mass_bounds G b).2]
    by_cases hjb : j = b
    · rw [hjb, hb]
      linarith [(mass_bounds G d).1, (mass_bounds G b).1, (mass_bounds G a).2]
    · rw [hz _ (by simp [hn, hja, hjb])]

private theorem flow_reverse (d e : G.Dart) : tiltFlow G d e = tiltFlow G e.symm d.symm := by
  by_cases h : CanFollow d e
  · have he : d.snd = e.fst := h.1
    have hr : e.symm.snd = d.snd := he.symm
    by_cases hn : G.degree d.snd = 3
    · have hn' : G.degree e.symm.snd = 3 := by rwa [hr]
      simp only [tiltFlow, if_pos h, if_pos ((canFollow_symm_iff d e).mp h), if_pos hn,
        if_pos hn', mass_symm, hr, add_comm]
    · have hnone : G.degree e.symm.snd ≠ 3 := by rwa [hr]
      have hn' : G.degree e.fst ≠ 3 := by rwa [← he]
      simp only [tiltFlow, if_pos h, if_pos ((canFollow_symm_iff d e).mp h), if_neg hn,
        if_neg hnone, mass_symm]
      simp [tiltMass, hn, hn']
  · simp [tiltFlow, h, (canFollow_symm_iff d e).not.mp h]

private theorem tilt_column (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (e : G.Dart) :
    (∑ d, tiltFlow G d e) = tiltMass G e := by
  let s : G.Dart ≃ G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_symm,
      SimpleGraph.Dart.symm_symm⟩
  calc
    _ = ∑ d, tiltFlow G e.symm d := Fintype.sum_equiv s _ _ (fun d => flow_reverse G d e)
    _ = _ := (tilt_row_data G hdeg e.symm).2.trans (mass_symm G e)

noncomputable def tiltStep (d e : G.Dart) : ℝ := tiltFlow G d e / tiltMass G d

/-- A direct log inequality suffices at the small tilt in the proof. -/
private theorem binary_entropy {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : p + q = 1) (hlo : -(1/200 : ℝ) ≤ p - q) (hhi : p - q ≤ 1/200) :
    p * Real.log p + q * Real.log q ≤ -Real.log 2 + 1/40000 := by
  have ha := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
  have hb := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hq)
  rw [Real.log_mul (by norm_num) hp.ne'] at ha
  rw [Real.log_mul (by norm_num) hq.ne'] at hb
  have hpa := mul_le_mul_of_nonneg_left ha hp.le
  have hqb := mul_le_mul_of_nonneg_left hb hq.le
  have hh := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
  have he : q = 1-p := by linarith
  rw [he] at hqb hh ⊢
  nlinarith only [hpa, hqb, hh]

private theorem tilt_entropy_row (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (d : G.Dart) :
    (∑ e, tiltStep G d e * Real.log (tiltStep G d e)) ≤
      if G.degree d.snd = 3 then -Real.log 2 + 1/40000 else 0 := by
  have hpos : 0 < tiltMass G d := by linarith [(mass_bounds G d).1]
  have hz (e) (h : e ∉ nextDarts G d) : tiltStep G d e = 0 := by
    simp [tiltStep, tiltFlow, (mem_next G d e).not.mp h]
  have heq : (∑ e, tiltStep G d e * Real.log (tiltStep G d e)) =
      ∑ e ∈ nextDarts G d, tiltStep G d e * Real.log (tiltStep G d e) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    simp [hz e he]
  rw [heq]
  rcases hdeg d.snd with hg | hg
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by simp [card_next G, hg] :
        (nextDarts G d).card = 1)
    have hf : CanFollow d e := (mem_next G d e).mp (by simp [he])
    simp [he, hg, tiltStep, tiltFlow, hf, hpos.ne']
  · obtain ⟨a,b,hab,hn⟩ := Finset.card_eq_two.mp (by simp [card_next G, hg] :
        (nextDarts G d).card = 2)
    have ha := flow_three G hg hab hn
    have hb := flow_three G hg hab.symm (hn.trans (Finset.pair_comm _ _))
    rw [hn, Finset.sum_pair hab, if_pos hg]
    unfold tiltStep
    rw [ha, hb]
    apply binary_entropy
    · apply div_pos _ hpos
      linarith [(mass_bounds G d).1, (mass_bounds G a).1, (mass_bounds G b).2]
    · apply div_pos _ hpos
      linarith [(mass_bounds G d).1, (mass_bounds G b).1, (mass_bounds G a).2]
    · field_simp
      ring
    · rw [← sub_div, le_div_iff₀ hpos]
      linarith [(mass_bounds G d).1, (mass_bounds G a).1, (mass_bounds G b).2]
    · rw [← sub_div, div_le_iff₀ hpos]
      linarith [(mass_bounds G d).1, (mass_bounds G a).2, (mass_bounds G b).1]

/-- Sum of the masses of the darts, or of those ending at a branching
vertex. Both sums include every component of the original graph. -/
noncomputable def totalMass : ℝ := ∑ d, tiltMass G d
noncomputable def branchMass : ℝ := ∑ d : G.Dart, if G.degree d.snd = 3 then tiltMass G d else 0

theorem tilted_growth [Nonempty G.Dart] (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    ENNReal.ofReal (Real.exp ((Real.log 2 - 1/40000) * branchMass G / totalMass G)) ≤
      spectralRadius ℂ (matrix G (R := ℂ)) := by
  let π := fun d : G.Dart => tiltMass G d / totalMass G
  have hm (i : G.Dart) : 0 < tiltMass G i := by linarith [(mass_bounds G i).1]
  have ht : 0 < totalMass G := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hp (i j) : 0 ≤ tiltStep G i j := div_nonneg ((tilt_row_data G hdeg i).1 j) (hm i).le
  have hrow (i) : ∑ j, tiltStep G i j = 1 := by
    simp only [tiltStep, ← Finset.sum_div, (tilt_row_data G hdeg i).2, div_self (hm i).ne']
  have hπ (i) : 0 ≤ π i := div_nonneg (hm i).le ht.le
  have hπsum : ∑ i, π i = 1 := by
    simp only [π, ← Finset.sum_div]
    exact div_self ht.ne'
  have hstat (j) : ∑ i, π i * tiltStep G i j = π j := by
    change _ = tiltMass G j / totalMass G
    rw [← tilt_column G hdeg j, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [π, tiltStep]
    field_simp [(hm i).ne']
  have hsupp (i j) (h : 0 < tiltStep G i j) : CanFollow i j := by
    by_contra hn
    simp [tiltStep, tiltFlow, hn] at h
  apply le_trans _ (dart_entropy_le_spectralRadius G (tiltStep G) π hp hrow hπ hπsum hstat hsupp)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hbound := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (tilt_entropy_row G hdeg i) (hπ i)
  have he : (∑ i : G.Dart, π i * (if G.degree i.snd = 3 then -Real.log 2 + 1/40000 else 0)) =
      -( (Real.log 2 - 1/40000) * branchMass G / totalMass G) := by
    simp only [branchMass, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : G.degree i.snd = 3
    · simp [hi, π]
      ring
    · simp [hi]
  rw [he] at hbound
  unfold entropyRate
  linarith

def branchingDarts := Finset.univ.filter (fun d : G.Dart => G.degree d.snd = 3)

def directDarts := Finset.univ.filter (fun d : G.Dart => G.degree d.fst = 3 ∧ G.degree d.snd = 3)

private theorem mass_counts :
    totalMass G = 400 * Fintype.card G.Dart + 2 * (directDarts G).card ∧
    branchMass G = 400 * (branchingDarts G).card + 2 * (directDarts G).card := by
  have h0 (d : G.Dart) : tiltMass G d =
      400 + (if d ∈ directDarts G then 2 else 0) := by
    simp only [tiltMass, directDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> norm_num
  have h1 (d : G.Dart) :
      (if G.degree d.snd = 3 then tiltMass G d else 0) =
      (if d ∈ branchingDarts G then 400 else 0) + (if d ∈ directDarts G then 2 else 0) := by
    simp only [h0, directDarts, branchingDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : G.degree d.snd = 3 <;> simp [h]
  constructor
  · simp only [totalMass, h0, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  · simp only [branchMass, h1, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

private theorem log_two_lower : (7/12 : ℝ) ≤ Real.log 2 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2/3)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/4)
  have h := Real.log_mul (by norm_num : (2/3 : ℝ) ≠ 0) (by norm_num : (3/4 : ℝ) ≠ 0)
  rw [show (2/3 : ℝ) * (3/4) = 2⁻¹ by norm_num, Real.log_inv] at h
  linarith

/-- The critical case of Theorem 4 as a test on dart counts in the
original graph. `branchingDarts` counts arrivals at trivalent vertices;
`directDarts` counts the two orientations of every length-one chain. -/
theorem critical_dart_growth [Nonempty G.Dart] (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hdensity : Fintype.card G.Dart ≤ 2 * (branchingDarts G).card)
    (hshort : (branchingDarts G).card ≤ 25 * (directDarts G).card) :
    ENNReal.ofReal ((2 : ℝ) ^ (1/2 + 1/40000 : ℝ)) ≤
      spectralRadius ℂ (matrix G (R := ℂ)) := by
  apply le_trans _ (tilted_growth G hdeg)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hpos : 0 < totalMass G := Finset.sum_pos
    (fun i _ => by linarith [(mass_bounds G i).1]) Finset.univ_nonempty
  have hd : (Fintype.card G.Dart : ℝ) ≤ 2 * (branchingDarts G).card := by exact_mod_cast hdensity
  have hs : ((branchingDarts G).card : ℝ) ≤ 25 * (directDarts G).card := by exact_mod_cast hshort
  have hm : 5001 * totalMass G ≤ 10001 * branchMass G := by
    rw [(mass_counts G).1, (mass_counts G).2]
    linarith
  have hlog : 0 ≤ Real.log 2 - 1/40000 := by linarith [log_two_lower]
  have hm' := mul_le_mul_of_nonneg_left hm hlog
  have hcoef : Real.log 2 * (1/2 + 1/40000) * 10001 ≤
      (Real.log 2 - 1/40000) * 5001 := by linarith [log_two_lower]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef hpos.le
  apply (le_div_iff₀ hpos).mpr
  nlinarith only [hcoef', hm']

theorem branchingDarts_card : (branchingDarts G).card = 3 * (trivalent G).card := by
  have he (v : V) : (G.degree v : ℝ) * (if G.degree v = 3 then 1 else 0) =
      (if G.degree v = 3 then (3 : ℝ) else 0) := by
    by_cases h : G.degree v = 3 <;> simp [h]
  have h := sum_targets G (fun v => if G.degree v = 3 then (1 : ℝ) else 0)
  simp only [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  dsimp [branchingDarts, trivalent]
  exact_mod_cast (h.trans (mul_comm _ _))

/-- Either the degree-density test or the alternative direct-edge test
gives the exact uniform spectral threshold used in the trace argument. -/
theorem theoremFour_growth [Nonempty G.Dart] (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hcase : 40002 * Fintype.card V ≤ 99999 * (trivalent G).card ∨
      (2 * Fintype.card V ≤ 5 * (trivalent G).card ∧
       3 * (trivalent G).card ≤ 25 * (directDarts G).card)) :
    ENNReal.ofReal ((2 : ℝ) ^ (1/2 + 1/40000 : ℝ)) ≤
      spectralRadius ℂ (matrix G (R := ℂ)) := by
  rcases hcase with h | ⟨hd, hs⟩
  · apply le_trans _ (degree_two_three_growth G hdeg)
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change _ ≤ 3 * ((trivalent G).card : ℝ) / (2 * (Fintype.card V : ℝ) + (trivalent G).card)
    have hv : Nonempty V := ⟨(Classical.choice (inferInstance : Nonempty G.Dart)).fst⟩
    letI := hv
    have hpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : (40002 : ℝ) * Fintype.card V ≤ 99999 * (trivalent G).card := by exact_mod_cast h
    linarith
  · apply critical_dart_growth G hdeg
    · rw [dart_card_two_three G hdeg, branchingDarts_card]
      omega
    · rwa [branchingDarts_card]

end UniformDarts

end Erdos64.SpectralGrowth

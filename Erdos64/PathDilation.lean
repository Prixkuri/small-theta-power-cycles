import Erdos64.PathPolynomial

namespace Erdos64.PathDilation

open Erdos64.FiberCollision Erdos64.PathPolynomial Polynomial
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The radial coordinates of the finite binary trees up to the specified
depth. A degree-three vertex has zero coupling to its auxiliary coordinates. -/
abbrev Layers (T : ℕ) (V : Type*) := Fin (T+1) × V

def linkWeight (i : ℕ) (x : V) : ℝ :=
  if i = 0 then (if G.degree x = 2 then 1 else 0) else Real.sqrt 2

private def upward (T : ℕ) : Matrix (Layers T V) (Layers T V) ℝ :=
  Matrix.of fun u v => if u.1.val + 1 = v.1.val ∧ u.2 = v.2 then linkWeight G u.1.val u.2 else 0

private def atCore (T : ℕ) : Matrix (Layers T V) (Layers T V) ℝ :=
  Matrix.of fun u v => if u.1.val = 0 ∧ v.1.val = 0 then G.adjMatrix ℝ u.2 v.2 else 0

def dilation (T : ℕ) : Matrix (Layers T V) (Layers T V) ℝ :=
  atCore G T + (upward G T + (upward G T)ᵀ)

theorem dilation_symm (T : ℕ) : (dilation G T).IsSymm := by
  have hc : (atCore G T)ᵀ = atCore G T := by
    ext u v
    simp only [atCore, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hu : u.1.val = 0 <;> by_cases hv : v.1.val = 0 <;>
      simp only [hu, hv, and_self, false_and, and_false, if_true, if_false]
    exact (G.isSymm_adjMatrix (α := ℝ)).apply _ _
  unfold Matrix.IsSymm dilation
  rw [Matrix.transpose_add, hc, Matrix.transpose_add, Matrix.transpose_transpose, add_comm _ (upward G T)]

private theorem sum_layer (T k : ℕ) (f : Fin (T+1) → ℝ) :
    (∑ i : Fin (T+1), if i.val = k then f i else 0) =
      if hk : k ≤ T then f ⟨k, by omega⟩ else 0 := by
  split_ifs with hk
  · let j : Fin (T+1) := ⟨k, by omega⟩
    have iff_val (i : Fin (T+1)) : i.val = k ↔ i = j := by
      change i.val = j.val ↔ i = j
      exact Fin.ext_iff.symm
    simp [iff_val, j]
  · apply Finset.sum_eq_zero
    intro i _
    have : i.val ≠ k := by have := i.isLt; omega
    simp [this]

/-- Multiplication by the finite symmetric operator, with the row extended
by zero beyond layer T. This recurrence also covers the outer boundary. -/
theorem row_dilation (T : ℕ) (F : ℕ → V → ℝ) (hF : ∀ i > T, ∀ x, F i x = 0)
    (j : Fin (T+1)) (y : V) :
    (∑ v : Layers T V, F v.1.val v.2 * dilation G T v (j,y)) =
      (if j.val = 0 then ∑ x, F 0 x * G.adjMatrix ℝ x y else 0) +
      (if j.val = 0 then 0 else F (j.val-1) y * linkWeight G (j.val-1) y) +
      F (j.val+1) y * linkWeight G j.val y := by
  simp only [dilation, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have core : (∑ v : Layers T V, F v.1 v.2 * atCore G T v (j,y)) =
      if j.val = 0 then ∑ x, F 0 x * G.adjMatrix ℝ x y else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      simp [atCore, hj', mul_ite]
    · have hj' : j ≠ 0 := fun h => hj (congrArg Fin.val h)
      simp [atCore, hj']
  have up : (∑ v : Layers T V, F v.1 v.2 * upward G T v (j,y)) =
      if j.val = 0 then 0 else F (j.val-1) y * linkWeight G (j.val-1) y := by
    rw [Fintype.sum_prod_type]
    have inner (i : Fin (T+1)) :
        (∑ x, F i.val x * upward G T (i,x) (j,y)) =
          if i.val+1 = j.val then F i.val y * linkWeight G i.val y else 0 := by
      by_cases h : i.val+1 = j.val <;>
        simp only [upward, Matrix.of_apply, h, true_and, false_and, if_false, if_true,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]
    simp_rw [inner]
    by_cases hj : j.val = 0
    · simp [hj]
    · have h (i : Fin (T+1)) : i.val + 1 = j.val ↔ i.val = j.val-1 := by omega
      simp [h, hj, sum_layer, show j.val-1 ≤ T by have := j.isLt; omega]
  have down : (∑ v : Layers T V, F v.1 v.2 * (upward G T)ᵀ v (j,y)) =
      F (j.val+1) y * linkWeight G j.val y := by
    rw [Fintype.sum_prod_type]
    have inner (i : Fin (T+1)) :
        (∑ x, F i.val x * (upward G T)ᵀ (i,x) (j,y)) =
          if i.val = j.val+1 then F i.val y * linkWeight G j.val y else 0 := by
      by_cases h : j.val+1 = i.val <;>
        simp only [upward, Matrix.transpose_apply, Matrix.of_apply, h, eq_comm (a := i.val),
          true_and, false_and, if_false, if_true, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, Finset.sum_const_zero]
    simp_rw [inner]
    rw [sum_layer]
    split_ifs with hj
    · rfl
    · rw [hF _ (by omega), zero_mul]
  rw [core, up, down, add_assoc]

private def coreCount : ℕ → Matrix V V ℝ
  | 0 => 1
  | n+1 => (openCount G n).map (Nat.castRingHom ℝ)

private def correction (n : ℕ) : ℝ := if n = 0 then 3 else 2

private theorem core_step (hg : ∀ y, G.degree y = 2 ∨ G.degree y = 3) (n : ℕ) (x y : V) :
    coreCount G (n+2) x y =
      (∑ z, coreCount G (n+1) x z * G.adjMatrix ℝ z y) +
      coreCount G n x y * (linkWeight G 0 y)^2 - correction n * coreCount G n x y := by
  cases n with
  | zero =>
    have e := congrArg (fun M : Matrix V V ℝ => M x y) (openCount_two G)
    simp only [Matrix.sub_apply, pow_two, Matrix.mul_apply] at e
    simp only [coreCount, openCount_one, correction, if_true]
    rw [e]
    rcases hg y with h | h <;> by_cases hxy : x = y <;>
      simp_all [degreeDiagonal, linkWeight, Matrix.one_apply]
    all_goals ring
  | succ n =>
    have e := congrArg (fun M : Matrix V V ℝ => M x y) (openCount_succ_succ G n)
    simp only [Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_one, degreeDiagonal,
      Matrix.mul_diagonal] at e
    simp only [Matrix.mul_apply] at e
    simp only [coreCount, correction, Nat.succ_ne_zero, if_false]
    rw [e]
    rcases hg y with h | h <;> simp [linkWeight, h] <;> ring

/-- The row at a positive depth is obtained by taking its last step away
from the core. The square-root weights count the radial binary branches. -/
private def radial (x : V) : ℕ → ℕ → V → ℝ
  | n, 0, y => coreCount G n x y
  | 0, _+1, _ => 0
  | n+1, i+1, y => radial x n i y * linkWeight G i y

private theorem radial_support (x : V) (n i : ℕ) (hi : n < i) (y : V) :
    radial G x n i y = 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp_all [radial]
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => simp [radial, ih i (by omega)]

private theorem radial_step (hg : ∀ y, G.degree y = 2 ∨ G.degree y = 3)
    (x : V) (n j : ℕ) (y : V) :
    radial G x (n+2) j y =
      (if j = 0 then ∑ z, radial G x (n+1) 0 z * G.adjMatrix ℝ z y else 0) +
      (if j = 0 then 0 else radial G x (n+1) (j-1) y * linkWeight G (j-1) y) +
      radial G x (n+1) (j+1) y * linkWeight G j y - correction n * radial G x n j y := by
  cases j with
  | zero => simpa [radial, pow_two, mul_assoc] using core_step G hg n x y
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.add_one_sub_one,
      radial, linkWeight, Nat.succ_ne_zero, if_false]
    have hs := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    cases n <;> simp only [correction, if_true, Nat.succ_ne_zero, if_false, radial]
    all_goals try rw [mul_assoc _ (Real.sqrt 2) (Real.sqrt 2), hs]
    all_goals ring

private theorem poly_step (A : Matrix (Layers T V) (Layers T V) ℝ) (n : ℕ) :
    aeval A (poly (n+2)) = aeval A (poly (n+1)) * A -
      correction n • aeval A (poly n) := by
  cases n with
  | zero =>
    simp only [poly, correction, if_true, map_sub, map_ofNat, aeval_X, map_one, pow_two, map_mul]
    congr 1
    rw [show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
    norm_num
  | succ n =>
    simp only [correction, Nat.succ_ne_zero, if_false, two_smul]
    change aeval A (poly (n+2) * X - (poly (n+1) + poly (n+1))) = _
    rw [map_sub, map_mul, aeval_X, map_add]

private theorem radial_formula (hg : ∀ y, G.degree y = 2 ∨ G.degree y = 3) (T n : ℕ)
    (hn : n ≤ T) (x : V) (j : Fin (T+1)) (y : V) :
    (aeval (dilation G T) (poly n)) (0,x) (j,y) = radial G x n j.val y := by
  match n with
  | 0 =>
    rcases j with ⟨_ | j, hj⟩
    · simp [poly, radial, coreCount, Matrix.one_apply]
    · simp [poly, radial, Prod.ext_iff, Fin.ext_iff]
  | 1 =>
    rcases j with ⟨_ | _ | j, hj⟩
    · simp [poly, radial, coreCount, dilation, atCore, upward]
      exact (congrArg (fun M : Matrix V V ℝ => M x y) (openCount_one G)).symm
    · simp [poly, radial, coreCount, dilation, atCore, upward, Matrix.one_apply]
      split_ifs with h <;> simp_all
    · simp [poly, radial, dilation, atCore, upward]
  | n+2 =>
    rw [poly_step, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      radial_formula hg T n (by omega)]
    have h (v : Layers T V) : (aeval (dilation G T) (poly (n+1))) (0,x) v =
        radial G x (n+1) v.1.val v.2 := radial_formula hg T (n+1) (by omega) x v.1 v.2
    simp_rw [h]
    rw [row_dilation G T _ (fun i hi y => radial_support G x _ i (by omega) y)]
    exact (radial_step G hg x n j.val y).symm
termination_by n

/-- One finite real symmetric matrix realizes every open nonbacktracking count
of the actual degree-two/three graph through depth T on its core coordinates. -/
theorem core_polynomial (hg : ∀ y, G.degree y = 2 ∨ G.degree y = 3) (T n : ℕ)
    (hn : n+1 ≤ T) (x y : V) :
    aeval (dilation G T) (poly (n+1)) (0,x) (0,y) = (openCount G n x y : ℝ) :=
  radial_formula G hg T (n+1) hn x 0 y

end

end Erdos64.PathDilation

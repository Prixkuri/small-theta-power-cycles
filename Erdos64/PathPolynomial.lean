import Erdos64.FiberCollision
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Erdos64.PathPolynomial

noncomputable section

open Nonbacktracking FiberCollision Polynomial
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def S := (starts G).map (Nat.castRingHom ℝ)
private def E := (ends G).map (Nat.castRingHom ℝ)
private def U : Matrix G.Dart V ℝ := Matrix.of fun d v => if d.fst = v then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
private theorem S_apply (x : V) (d : G.Dart) :
    S G x d = if d.fst = x then 1 else 0 := by
  by_cases h : d.fst = x <;> simp [S, starts, h]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem E_apply (d : G.Dart) (x : V) :
    E G d x = if d.snd = x then 1 else 0 := by
  by_cases h : d.snd = x <;> simp [E, ends, h]

private theorem sum_target (x y : V) :
    (∑ d ∈ outgoing G x, E G d y) = G.adjMatrix ℝ x y := by
  simp only [E_apply, ← Finset.sum_filter, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj x y
  · let d : G.Dart := ⟨(x,y),h⟩
    have he : (outgoing G x).filter (fun e => e.snd = y) = {d} := by
      ext e
      simp only [Finset.mem_filter, mem_outgoing, Finset.mem_singleton]
      exact ⟨fun ⟨h₁,h₂⟩ => SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂),
        fun he => by subst e; exact ⟨rfl,rfl⟩⟩
    simp [h, he]
  · have he : (outgoing G x).filter (fun e => e.snd = y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp he
      exact h (mem_outgoing.mp hx ▸ hy ▸ e.adj)
    simp [h, he]

private theorem SE : S G * E G = G.adjMatrix ℝ := by
  ext x y
  simp only [Matrix.mul_apply, S_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact sum_target G x y

private theorem BE :
    matrix G (R := ℝ) * E G = E G * G.adjMatrix ℝ - (U G : Matrix G.Dart V ℝ) := by
  ext d y
  change (matrix G).mulVec (fun e => E G e y) d = _
  rw [mulVec_apply]
  change (∑ e ∈ outgoing G d.snd, E G e y) - E G d.symm y = _
  rw [sum_target]
  simp only [Matrix.sub_apply, Matrix.mul_apply, E_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, U]
  rfl

private theorem BU (hg : ∀ x, G.degree x = 3) :
    matrix G (R := ℝ) * (U G : Matrix G.Dart V ℝ) = E G + E G := by
  ext d y
  change (matrix G).mulVec (fun e => U G e y) d = _
  rw [mulVec_apply]
  have hs : vertexSum (fun e => U G e y) d.snd =
      ∑ _e ∈ outgoing G d.snd, (if d.snd = y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [U, Matrix.of_apply, mem_outgoing.mp he]
  rw [hs]
  by_cases h : d.snd = y <;> norm_num [U, E_apply, h, card_outgoing, hg]

private theorem SU (hg : ∀ x, G.degree x = 3) :
    S G * (U G : Matrix G.Dart V ℝ) = 3 := by
  ext x y
  simp only [Matrix.mul_apply, S_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  change (∑ e ∈ outgoing G x, U G e y) = _
  have he : (∑ e ∈ outgoing G x, U G e y) =
      ∑ _e ∈ outgoing G x, (if x = y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [U, mem_outgoing.mp he]
  rw [he, show (3 : Matrix V V ℝ) = 1 + 1 + 1 by norm_num]
  by_cases h : x = y <;> simp [h, card_outgoing, hg]
  all_goals norm_num

private def C (n : ℕ) := S G * matrix G (R := ℝ) ^ n * E G

/-- Vertex degrees on the diagonal, in the same real coordinates as `adjMatrix`. -/
def degreeDiagonal : Matrix V V ℝ := Matrix.diagonal (fun v => (G.degree v : ℝ))

private theorem SU_general : S G * U G = degreeDiagonal G := by
  ext x y
  simp only [Matrix.mul_apply, S_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  change (∑ e ∈ outgoing G x, U G e y) = _
  calc
    _ = ∑ _e ∈ outgoing G x, (if x = y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      simp [U, mem_outgoing.mp he]
    _ = _ := by by_cases h : x = y <;> simp [degreeDiagonal, h, card_outgoing]

private theorem BU_general : matrix G (R := ℝ) * U G = E G * (degreeDiagonal G - 1) := by
  ext d y
  change (matrix G).mulVec (fun e => U G e y) d = _
  rw [mulVec_apply]
  have hs : vertexSum (fun e => U G e y) d.snd =
      ∑ _e ∈ outgoing G d.snd, (if d.snd = y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [U, mem_outgoing.mp he]
  rw [hs, Matrix.mul_sub, Matrix.mul_one]
  by_cases h : d.snd = y <;>
    simp [U, Matrix.mul_diagonal, degreeDiagonal, E_apply, h, card_outgoing]

private theorem cast_openCount (n : ℕ) :
    (openCount G n).map (Nat.castRingHom ℝ) = C G n := by
  have h : (Nat.castRingHom ℝ).mapMatrix (matrix G (R := ℕ)) = matrix G (R := ℝ) := by
    ext d e
    by_cases he : CanFollow d e <;> simp [matrix, he, RingHom.mapMatrix]
  simp only [openCount, Matrix.map_mul, C, S, E]
  congr 2
  exact (map_pow (Nat.castRingHom ℝ).mapMatrix _ n).trans (congrArg (fun M => M ^ n) h)

theorem openCount_one :
    (openCount G 0).map (Nat.castRingHom ℝ) = G.adjMatrix ℝ := by
  rw [cast_openCount]
  simp [C, SE]

/-- The special first subtraction counts every immediate reversal. -/
theorem openCount_two :
    (openCount G 1).map (Nat.castRingHom ℝ) = (G.adjMatrix ℝ)^2 - degreeDiagonal G := by
  rw [cast_openCount]
  simp only [C, pow_one]
  rw [Matrix.mul_assoc, BE, Matrix.mul_sub, ← Matrix.mul_assoc, SE, SU_general, pow_two]

/-- In arbitrary finite graphs the degree correction is on the right for
this recurrence. Each `openCount G n` counts `n+1` edges. -/
theorem openCount_succ_succ (n : ℕ) :
    (openCount G (n+2)).map (Nat.castRingHom ℝ) =
      (openCount G (n+1)).map (Nat.castRingHom ℝ) * G.adjMatrix ℝ -
      (openCount G n).map (Nat.castRingHom ℝ) * (degreeDiagonal G - 1) := by
  simp only [cast_openCount, C]
  let B := matrix G (R := ℝ)
  have hrec : S G * B^(n+1) * U G =
      S G * B^n * E G * (degreeDiagonal G-1) := by
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc _ B, BU_general]
    simp only [Matrix.mul_assoc]
  change S G * B^(n+2) * E G = (S G * B^(n+1) * E G) * G.adjMatrix ℝ - _
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc _ B, BE G, Matrix.mul_sub, hrec]
  simp only [B, Matrix.mul_assoc]

private theorem higher (hg : ∀ x, G.degree x = 3) (n : ℕ) :
    C G (n+2) = C G (n+1) * G.adjMatrix ℝ - (C G n + C G n) := by
  let B := matrix G (R := ℝ)
  let A := G.adjMatrix ℝ
  have hrec : S G * B^(n+1) * (U G : Matrix G.Dart V ℝ) = C G n + C G n := by
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc _ B, BU G hg, Matrix.mul_add]
    rfl
  change S G * B^(n+2) * E G = (S G * B^(n+1) * E G) * A - _
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc _ B, BE G, Matrix.mul_sub, hrec,
    Matrix.mul_assoc]
  simp only [A, Matrix.mul_assoc]

/-- Vertex walk polynomials, indexed by the number of edges. -/
noncomputable def poly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 - 3
  | n+3 => poly (n+2) * X - (poly (n+1) + poly (n+1))

/-- Evaluation at the actual adjacency matrix counts actual open walks.
`openCount G n` has `n+1` edges and only its internal seams are checked. -/
theorem aeval_eq_openCount (hg : ∀ x, G.degree x = 3) (n : ℕ) :
    (Polynomial.aeval (G.adjMatrix ℝ)) (poly (n+1)) = (openCount G n).map (Nat.castRingHom ℝ) := by
  rw [cast_openCount]
  match n with
  | 0 => simp [poly, C, SE]
  | 1 =>
    simp only [poly, map_sub, map_pow, aeval_X, map_ofNat, C, pow_one]
    rw [Matrix.mul_assoc, BE, Matrix.mul_sub, ← Matrix.mul_assoc, SE, SU G hg, pow_two]
  | n+2 =>
    have h₁ := (aeval_eq_openCount hg (n+1)).trans (cast_openCount G (n+1))
    have h₀ := (aeval_eq_openCount hg n).trans (cast_openCount G n)
    change (aeval (G.adjMatrix ℝ)) (poly (n+2) * X - (poly (n+1) + poly (n+1))) = _
    rw [map_sub, map_mul, map_add, aeval_X, h₁, h₀, higher G hg]
termination_by n

/-- Complete homogeneous polynomial in the two characteristic roots.
Its definition remains valid when the roots coincide. -/
def rootSum {R : Type*} [Semiring R] (z w : R) : ℕ → R
  | 0 => 1
  | n+1 => z^(n+1) + w * rootSum z w n

theorem rootSum_recurrence {R : Type*} [CommRing R] (z w : R) (n : ℕ) :
    rootSum z w (n+2) = (z+w)*rootSum z w (n+1) - (z*w)*rootSum z w n := by
  rw [rootSum, rootSum, pow_succ z (n+1)]
  ring

/-- Identity with the graph's polynomial, with no division by a root
difference and consequently no exceptional repeated-root case. -/
theorem poly_eq_rootSum {R : Type*} [CommRing R] [Algebra ℝ R] (z w : R) (hw : z*w=2) (n : ℕ) :
    aeval (z+w) (poly (n+2)) = rootSum z w (n+2) - rootSum z w n := by
  match n with
  | 0 =>
    simp [poly, rootSum, map_ofNat]
    linear_combination hw
  | 1 =>
    simp [poly, rootSum, map_ofNat]
    linear_combination (2*z+2*w)*hw
  | n+2 =>
    have h₀ := poly_eq_rootSum z w hw n
    have h₁ := poly_eq_rootSum z w hw (n+1)
    change aeval (z+w) (poly (n+3)*X - (poly (n+2)+poly (n+2))) = _
    rw [map_sub, map_mul, map_add, aeval_X, h₁, h₀, rootSum_recurrence z w (n+2), hw]
    have hrec := rootSum_recurrence z w n
    rw [hw] at hrec
    linear_combination hrec
termination_by n

private theorem rootSum_scale {R : Type*} [CommRing R] (z w c : R) (n : ℕ) :
    rootSum (z*c) (w*c) n = rootSum z w n * c^n := by
  induction n with
  | zero => simp [rootSum]
  | succ n ih =>
    rw [rootSum, rootSum, ih, mul_pow, pow_succ c]
    ring

/-- When the smaller root is at most a fixed fraction of the comparison
scale, a single geometric bound works both inside and outside the
real-root part of the spectrum. -/
theorem norm_rootSum_le (u v : ℂ) {r b : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hb : 0 ≤ b)
    (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ r*b) (n : ℕ) :
    ‖rootSum u v n‖ ≤ b^n/(1-r) := by
  have hd := sub_pos.mpr hr'
  induction n with
  | zero =>
    simp only [rootSum, norm_one, pow_zero]
    apply (le_div_iff₀ hd).mpr
    linarith
  | succ n ih =>
    rw [rootSum]
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_mul]
    have hprod := mul_le_mul hv ih (norm_nonneg _) (mul_nonneg hr hb)
    apply (add_le_add (pow_le_pow_left₀ (norm_nonneg u) hu _) hprod).trans
    apply le_of_eq
    field_simp
    rw [pow_succ]
    ring

/-- F2 in a slightly stronger form. With `b=max(a,s)` and roots sorted by
modulus, one may take `r=κ/s`. The large root is bounded by `2b`, the
small root by `2rb`. An estimate with `2/(1-r)` also works for double roots. -/
theorem normalized_poly_bound (z w : ℂ) (hw : z*w=2) {r b : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hb : 1 ≤ 2*b)
    (hz : ‖z‖ ≤ 2*b) (hw' : ‖w‖ ≤ r*(2*b)) (j : ℕ) :
    ‖(aeval (z+w) (poly j) : ℂ)‖ / 2^j ≤ (2/(1-r)) * b^j := by
  have hD := sub_pos.mpr hr'
  have hB : 0 ≤ 2*b := by linarith
  have hh (n : ℕ) := norm_rootSum_le z w hr hr' hB hz hw' n
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^j)).mpr
  have htarget : 2/(1-r)*b^j*2^j = 2 * (2*b)^j / (1-r) := by
    rw [mul_pow]
    ring
  rw [htarget]
  match j with
  | 0 =>
    simp only [poly, map_one, norm_one, pow_zero, mul_one]
    apply (le_div_iff₀ hD).mpr
    linarith
  | 1 =>
    simp only [poly, aeval_X, pow_one]
    apply (norm_add_le z w).trans
    apply (le_div_iff₀ hD).mpr
    have hwB := hw'.trans (mul_le_of_le_one_left hB hr'.le)
    have hsmall := mul_le_mul_of_nonneg_left (show 1-r ≤ 1 by linarith)
      (add_nonneg (norm_nonneg z) (norm_nonneg w))
    linarith
  | n+2 =>
    rw [poly_eq_rootSum z w hw n]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hh _) (hh n)).trans
    have hp : (2*b)^n ≤ (2*b)^(n+2) := pow_le_pow_right₀ hb (by omega)
    have hq := div_le_div_of_nonneg_right hp hD.le
    calc
      _ ≤ (2*b)^(n+2)/(1-r) + (2*b)^(n+2)/(1-r) := add_le_add_left hq _
      _ = _ := by ring

theorem F2 (z w : ℂ) (hzw : z*w=2) (horder : ‖w‖ ≤ ‖z‖) {s : ℝ}
    (hs : Real.sqrt 2 / 2 < s) (j : ℕ) :
    ‖(aeval (z+w) (poly j) : ℂ)‖ / 2^j ≤
      (2/(1-(Real.sqrt 2 / 2)/s)) * (max (‖z‖/2) s)^j := by
  have hprod := congrArg norm hzw
  rw [norm_mul] at hprod
  norm_num at hprod
  have hsqr : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hk := Real.sqrt_nonneg (2 : ℝ)
  have hmin : ‖w‖ ≤ Real.sqrt 2 := by
    nlinarith [mul_le_mul_of_nonneg_right horder (norm_nonneg w), norm_nonneg w]
  have hspos : 0 < s := by linarith
  have hr : 0 ≤ (Real.sqrt 2/2)/s := by positivity
  have hr' : (Real.sqrt 2/2)/s < 1 := (div_lt_one hspos).mpr hs
  have hsmall : ‖w‖ ≤ (Real.sqrt 2/2/s) * (2*max (‖z‖/2) s) := by
    have hh := mul_le_mul_of_nonneg_left (le_max_right (‖z‖/2) s) hr
    have he : (Real.sqrt 2/2/s)*s = Real.sqrt 2/2 := div_mul_cancel₀ _ hspos.ne'
    rw [he] at hh
    linarith
  exact normalized_poly_bound z w hzw hr hr' (by nlinarith [le_max_right (‖z‖/2) s])
    (by linarith [le_max_left (‖z‖/2) s]) hsmall j

private theorem lower_root (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) (n : ℕ) :
    z^n ≤ rootSum z w n ∧ z * rootSum z w n ≤ rootSum z w (n+1) := by
  induction n with
  | zero => simpa [rootSum] using hw
  | succ n ih =>
    have hnext := mul_le_mul_of_nonneg_left ih.1 hz
    constructor
    · rw [pow_succ]
      linarith [ih.2]
    · have he := mul_le_mul_of_nonneg_left ih.2 hw
      change z * (z^(n+1) + w*rootSum z w n) ≤ z^(n+2) + w*rootSum z w (n+1)
      rw [pow_succ z (n+1)]
      nlinarith only [he]

/-- In the positive exterior band the larger root already yields a
lower bound on the absolute value, with no degree-dependent loss. -/
theorem positive_root_lower (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) (hsq : 2 ≤ z^2)
    (hzw : z*w=2) (j : ℕ) :
    z^j / 2 ≤ aeval (z+w) (poly j) := by
  match j with
  | 0 => simp [poly]; norm_num
  | 1 => simp [poly]; linarith
  | n+2 =>
    rw [poly_eq_rootSum z w hzw]
    have h := lower_root z w hz hw n
    have h₂ := lower_root z w hz hw (n+1)
    have h₃ := (lower_root z w hz hw (n+2)).1
    have hnon := (pow_nonneg hz n).trans h.1
    have hmul := mul_le_mul_of_nonneg_right hsq hnon
    have hstep := mul_le_mul_of_nonneg_left h.2 hz
    nlinarith only [hmul, hstep, h₂.2, h₃]

theorem eval_neg (x : ℝ) (j : ℕ) :
    aeval (-x) (poly j) = (-1 : ℝ)^j * aeval x (poly j) := by
  match j with
  | 0 => simp [poly]
  | 1 => simp [poly]
  | 2 => simp [poly, map_ofNat]
  | n+3 =>
    have h₁ := eval_neg x (n+2)
    have h₀ := eval_neg x (n+1)
    simp only [poly, map_sub, map_mul, map_add, aeval_X, h₁, h₀]
    ring
termination_by j

/-- Exterior-band estimates for real roots with larger modulus at least
`√2`, including the negative band. At even times the sign is positive. -/
theorem real_root_lower (z w : ℝ) (hzw : z*w=2) (hsq : 2 ≤ z^2) (j : ℕ) :
    |z|^j / 2 ≤ |aeval (z+w) (poly j)| ∧
    (Even j → |z|^j / 2 ≤ aeval (z+w) (poly j)) := by
  have ha : |z| * |w| = 2 := by rw [← abs_mul, hzw]; norm_num
  have h := positive_root_lower |z| |w| (abs_nonneg z) (abs_nonneg w)
    (by simpa only [sq_abs] using hsq) ha j
  have hpos : 0 ≤ aeval (|z|+|w|) (poly j) :=
    (div_nonneg (pow_nonneg (abs_nonneg z) _) (by norm_num)).trans h
  by_cases hz : 0 ≤ z
  · have hw : 0 ≤ w := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hz hn.le]
    rw [abs_of_nonneg hz, abs_of_nonneg hw] at h hpos
    rw [abs_of_nonneg hz, abs_of_nonneg hpos]
    exact ⟨h, fun _ => h⟩
  · have hz' := le_of_not_ge hz
    have hw : w ≤ 0 := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hz' hn.le]
    have he : aeval (z+w) (poly j) = (-1 : ℝ)^j * aeval (|z|+|w|) (poly j) := by
      convert eval_neg (|z|+|w|) j using 2
      rw [abs_of_nonpos hz', abs_of_nonpos hw]
      simp [add_comm]
    rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]
    exact ⟨h, fun hj => by simpa [hj.neg_one_pow] using h⟩

/-- Ordered characteristic roots for a real adjacency eigenvalue,
including the repeated-root endpoints. -/
structure ScalarRoots (x : ℝ) where
  large : ℂ
  small : ℂ
  sum_eq : large+small = x
  prod_eq : large*small = 2
  order : ‖small‖ ≤ ‖large‖
  inner : x^2 ≤ 8 → ‖large‖ = Real.sqrt 2
  outer : 8 < x^2 → ∃ u v : ℝ, large = u ∧ small = v
  bounded : |x| ≤ 3 → ‖large‖ ≤ 2

theorem scalarRoots_nonempty (x : ℝ) : Nonempty (ScalarRoots x) := by
  by_cases hx : x^2 ≤ 8
  · let z : ℂ := ⟨x/2, Real.sqrt (8-x^2)/2⟩
    have hh := Real.sq_sqrt (sub_nonneg.mpr hx)
    have hp : z*star z = 2 := by
      apply Complex.ext
      · change (x/2)*(x/2) - (Real.sqrt (8-x^2)/2)*(-(Real.sqrt (8-x^2)/2)) = 2
        nlinarith
      · change (x/2)*(-(Real.sqrt (8-x^2)/2)) + (Real.sqrt (8-x^2)/2)*(x/2) = 0
        ring
    have hs : z+star z = x := by
      apply Complex.ext <;> dsimp [z] <;> ring
    have hn := congrArg norm hp
    rw [norm_mul, norm_star] at hn
    norm_num at hn
    have hnorm : ‖z‖ = Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_nonneg z,
        Real.sqrt_nonneg (2 : ℝ)]
    exact ⟨⟨z, star z, hs, hp, (norm_star z).le, fun _ => hnorm,
      fun h => (not_lt.mpr hx h).elim,
      fun _ => by nlinarith [norm_nonneg z]⟩⟩
  · let t := Real.sqrt (x^2-8)
    let u := (x+t)/2
    let v := (x-t)/2
    have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
    have ht : t^2=x^2-8 := Real.sq_sqrt (by linarith : 0 ≤ x^2-8)
    have hs : u+v=x := by dsimp [u,v]; ring
    have hp : u*v=2 := by dsimp [u,v]; nlinarith
    have hbounds (h : |x| ≤ 3) : |u| ≤ 2 ∧ |v| ≤ 2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      have ht₁ : t ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x+3 by linarith)]
      constructor <;> apply abs_le.mpr <;> dsimp [u,v] <;> constructor <;> linarith
    have build (a b : ℝ) (hs' : a+b=x) (hp' : a*b=2) (ho : |b| ≤ |a|)
        (hbounded : |x| ≤ 3 → |a| ≤ 2) : Nonempty (ScalarRoots x) := by
      refine ⟨⟨a,b,?_,?_,?_,fun hi => (hx hi).elim,fun _ => ⟨a,b,rfl,rfl⟩,?_⟩⟩
      · exact_mod_cast hs'
      · exact_mod_cast hp'
      · simpa using ho
      · simpa using hbounded
    rcases le_total |v| |u| with ho | ho
    · exact build u v hs hp ho (fun h => (hbounds h).1)
    · exact build v u ((add_comm ..).trans hs) ((mul_comm ..).trans hp) ho
        (fun h => (hbounds h).2)

def roots (x : ℝ) : ScalarRoots x := Classical.choice (scalarRoots_nonempty x)

/-- Half the modulus of the larger characteristic root. -/
def scale (x : ℝ) : ℝ := ‖(roots x).large‖/2

theorem scale_inner (x : ℝ) (h : x^2 ≤ 8) : scale x = Real.sqrt 2/2 := by
  rw [scale, (roots x).inner h]

theorem scale_le_one (x : ℝ) (hx : |x| ≤ 3) : scale x ≤ 1 := by
  dsimp [scale]
  linarith [(roots x).bounded hx]

theorem scale_lower (x : ℝ) : Real.sqrt 2/2 ≤ scale x := by
  have h := congrArg norm (roots x).prod_eq
  rw [norm_mul] at h
  norm_num at h
  dsimp [scale]
  nlinarith [mul_le_mul_of_nonneg_left (roots x).order (norm_nonneg (roots x).large),
    Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    norm_nonneg (roots x).large]

/-- Uniform F2 estimate with the scale chosen from a real eigenvalue. -/
theorem scalar_upper (x : ℝ) {s : ℝ} (hs : Real.sqrt 2/2 < s) (j : ℕ) :
    |aeval x (poly j)| / 2^j ≤ 2/(1-(Real.sqrt 2/2)/s) * (max (scale x) s)^j := by
  have h := F2 (roots x).large (roots x).small (roots x).prod_eq (roots x).order hs j
  rw [(roots x).sum_eq] at h
  change ‖aeval (algebraMap ℝ ℂ x) (poly j)‖ / 2^j ≤ _ at h
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h
  simpa [scale] using h

theorem scalar_outer_lower (x : ℝ) (hx : 8 < x^2) (j : ℕ) :
    (scale x)^j/2 ≤ |aeval x (poly j)| / 2^j ∧
    (Even j → (scale x)^j/2 ≤ aeval x (poly j) / 2^j) := by
  obtain ⟨u,v,hu,hv⟩ := (roots x).outer hx
  have hp := (roots x).prod_eq
  have hs := (roots x).sum_eq
  rw [hu,hv] at hp hs
  have hprod : u*v=2 := by exact_mod_cast hp
  have hsum : u+v=x := by exact_mod_cast hs
  have hk := scale_lower x
  have he : scale x = |u|/2 := by simp [scale,hu]
  rw [he] at hk ⊢
  have hsq : 2 ≤ u^2 := by
    nlinarith [sq_abs u, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_self_le_mul_self (Real.sqrt_nonneg (2 : ℝ))
        (show Real.sqrt 2 ≤ |u| by linarith)]
  have h := real_root_lower u v hprod hsq j
  rw [hsum] at h
  have lift (y : ℝ) (hh : |u|^j/2 ≤ y) : (|u|/2)^j/2 ≤ y/2^j := by
    rw [div_pow]
    convert div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2^j) using 1
    ring
  exact ⟨lift _ h.1, fun hj => lift _ (h.2 hj)⟩

end
end Erdos64.PathPolynomial

import Erdos64.FiberGirth

namespace Erdos64.FiberCollision

open Erdos64.Nonbacktracking
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def R : Matrix G.Dart G.Dart ℕ :=
  Matrix.of fun d e => if e = d.symm then 1 else 0

private theorem rev_mul {ι : Type*} (A : Matrix G.Dart ι ℕ) (d : G.Dart) (x : ι) :
    (R G * A) d x = A d.symm x := by
  simp [R, Matrix.mul_apply, ite_mul]

private theorem mul_rev {ι : Type*} (A : Matrix ι G.Dart ℕ) (x : ι) (d : G.Dart) :
    (A * R G) x d = A x d.symm := by
  have eqrev (e : G.Dart) : d = e.symm ↔ e = d.symm := by
    constructor <;> rintro rfl <;> simp
  simp [R, Matrix.mul_apply, eqrev, mul_ite]

private theorem R_starts : R G * (starts G)ᵀ = ends G := by
  ext d x; rw [rev_mul]; rfl

private theorem starts_R : starts G * R G = (ends G)ᵀ := by
  ext x d; rw [mul_rev]; rfl

private theorem reverse_B :
    R G * (matrix G)ᵀ = (matrix G : Matrix _ _ ℕ) * R G := by
  ext d e
  rw [rev_mul, mul_rev]
  change (if CanFollow e d.symm then 1 else 0 : ℕ) = if CanFollow d e.symm then 1 else 0
  have h : CanFollow e d.symm ↔ CanFollow d e.symm := by
    simpa only [SimpleGraph.Dart.symm_symm] using canFollow_symm_iff e d.symm
  simp only [h]

private theorem reverse_pow (k : ℕ) :
    R G * ((matrix G : Matrix _ _ ℕ) ^ k)ᵀ = matrix G ^ k * R G := by
  rw [Matrix.transpose_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, reverse_B,
      ← Matrix.mul_assoc, ← pow_succ]

private theorem ends_gram :
    ends G * (ends G)ᵀ = 1 + (matrix G : Matrix _ _ ℕ) * R G := by
  classical
  ext d e
  rw [Matrix.add_apply, mul_rev]
  change (∑ x : V, (if d.snd = x then 1 else 0) * (if e.snd = x then 1 else 0)) =
    (1 : Matrix G.Dart G.Dart ℕ) d e + (if CanFollow d e.symm then 1 else 0)
  have h : CanFollow d e.symm ↔ d.snd = e.snd ∧ d ≠ e := by
    change (d.snd = e.snd ∧ e.symm ≠ d.symm) ↔ _
    have inj : Function.Injective (fun f : G.Dart => f.symm) :=
      Function.LeftInverse.injective SimpleGraph.Dart.symm_symm
    simp [inj.eq_iff, ne_comm]
  by_cases he : d = e
  · subst e; simp [h]
  · by_cases hs : d.snd = e.snd <;> simp [h, he, hs, eq_comm]

/-- Reversing a reduced path preserves its count in the opposite
direction, without an assumption on vertex degrees. -/
theorem openCount_symmetric (k : ℕ) : (openCount G k)ᵀ = openCount G k := by
  unfold openCount
  simp only [Matrix.transpose_mul]
  rw [← starts_R, Matrix.mul_assoc, ← Matrix.mul_assoc (R G) _ _, reverse_pow,
    Matrix.mul_assoc, R_starts, Matrix.mul_assoc]

private theorem branch_entry (d e : G.Dart) :
    ((matrix G : Matrix G.Dart G.Dart ℕ) * (matrix G : Matrix G.Dart G.Dart ℕ)ᵀ :
      Matrix G.Dart G.Dart ℕ) d e =
      if d.snd = e.snd then G.degree d.snd - (if d = e then 1 else 2) else 0 := by
  classical
  let U := outgoing G d.snd
  have hm : (∑ f : G.Dart, (matrix G : Matrix _ _ ℕ) d f * matrix G e f) =
      (Finset.univ.filter fun f => CanFollow d f ∧ CanFollow e f).card := by
    calc
      _ = ∑ f : G.Dart, if CanFollow d f ∧ CanFollow e f then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases h : CanFollow d f <;> simp [matrix, h]
      _ = _ := by simp
  have hn : d.symm ∈ U := by simp [U]
  have hu : U.card = G.degree d.snd := card_outgoing _
  change (∑ f : G.Dart, (matrix G : Matrix _ _ ℕ) d f * matrix G e f) = _
  rw [hm]
  by_cases hs : d.snd = e.snd
  · have he : e.symm ∈ U := by simp [U, hs]
    have hset : (Finset.univ.filter fun f => CanFollow d f ∧ CanFollow e f) =
        (U.erase d.symm).erase e.symm := by
      ext f
      simp [U, CanFollow, SimpleGraph.DartAdj, hs, eq_comm, and_comm, and_left_comm]
      tauto
    rw [hset]
    by_cases heq : d = e
    · subst e
      simp [Finset.card_erase_of_mem hn, hu]
    · have hr : e.symm ≠ d.symm := fun h => heq (by
        simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm h.symm)
      have hm' : e.symm ∈ U.erase d.symm := Finset.mem_erase.mpr ⟨hr,he⟩
      rw [Finset.card_erase_of_mem hm', Finset.card_erase_of_mem hn, hu]
      simp only [if_pos hs, if_neg heq]
      omega
  · have hf : (Finset.univ.filter fun f => CanFollow d f ∧ CanFollow e f) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨h₁,h₂⟩; exact hs (h₁.1.trans h₂.1.symm)
    simp [hf, hs]

omit [DecidableRel G.Adj] in
private theorem cap_entry (d e : G.Dart) :
    ((1 : Matrix G.Dart G.Dart ℕ) + ends G * (ends G)ᵀ) d e =
      if d.snd = e.snd then 3 - (if d = e then 1 else 2) else 0 := by
  change (1 : Matrix G.Dart G.Dart ℕ) d e +
    (∑ x : V, (if d.snd = x then 1 else 0) * (if e.snd = x then 1 else 0)) = _
  by_cases h : d = e
  · subst e; simp
  · by_cases hs : d.snd = e.snd <;> simp [h, hs, eq_comm]

private theorem branch_gram (hc : ∀ x, G.degree x = 3) :
    (matrix G : Matrix _ _ ℕ) * (matrix G)ᵀ = 1 + ends G * (ends G)ᵀ := by
  ext d e; rw [branch_entry, cap_entry, hc]

private theorem branch_le (hc : ∀ x, G.degree x ≤ 3) :
    ∀ d e, ((matrix G : Matrix G.Dart G.Dart ℕ) * (matrix G : Matrix G.Dart G.Dart ℕ)ᵀ :
      Matrix G.Dart G.Dart ℕ) d e ≤ ((1 : Matrix G.Dart G.Dart ℕ) + ends G * (ends G)ᵀ) d e := by
  intro d e
  rw [branch_entry, cap_entry]
  split <;> first | exact Nat.sub_le_sub_right (hc _) _ | exact le_rfl

private def prefixGram (k : ℕ) : Matrix V V ℕ :=
  starts G * (matrix G : Matrix G.Dart G.Dart ℕ) ^ k * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ * (starts G)ᵀ

private theorem starts_gram (hc : ∀ x, G.degree x = 3) :
    starts G * (starts G)ᵀ = 3 • (1 : Matrix V V ℕ) := by
  ext x y
  change (∑ d : G.Dart, (if d.fst = x then 1 else 0) * (if d.fst = y then 1 else 0)) = _
  by_cases he : x = y
  · subst y
    have h := card_outgoing (G := G) x
    simpa +contextual [outgoing, hc, ite_mul, mul_ite] using h
  · simp [he, mul_ite]; exact fun _ hy hx => he (hx.symm.trans hy)

private theorem join_opposed (k : ℕ) :
    starts G * (matrix G : Matrix G.Dart G.Dart ℕ) ^ k * ((matrix G : Matrix G.Dart G.Dart ℕ) * R G) * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ * (starts G)ᵀ =
      openCount G (k+1+k) := by
  rw [openCount, pow_add, pow_succ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R G) _ _, reverse_pow]
  simp only [Matrix.mul_assoc, R_starts]

/-- Splitting pairs of paths at their common end: along different last
darts the pair joins into one internally reduced path. -/
theorem openCount_gram_split (k : ℕ) :
    openCount G k * (openCount G k)ᵀ = prefixGram G k + openCount G (k+1+k) := by
  unfold openCount
  simp only [Matrix.transpose_mul]
  rw [show starts G * (matrix G : Matrix G.Dart G.Dart ℕ) ^ k * ends G *
      ((ends G)ᵀ * (((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ * (starts G)ᵀ)) =
      starts G * (matrix G : Matrix G.Dart G.Dart ℕ) ^ k * (ends G * (ends G)ᵀ) * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ * (starts G)ᵀ
      by simp only [Matrix.mul_assoc]]
  rw [ends_gram, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, join_opposed]
  rfl

private theorem prefixGram_succ (hc : ∀ x, G.degree x = 3) (k : ℕ) :
    prefixGram G (k+1) = (prefixGram G k + prefixGram G k) + openCount G (k+1+k) := by
  unfold prefixGram
  rw [pow_succ, Matrix.transpose_mul]
  rw [show starts G * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k * (matrix G : Matrix G.Dart G.Dart ℕ)) *
      (((matrix G : Matrix G.Dart G.Dart ℕ))ᵀ * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ) * (starts G)ᵀ =
      starts G * (matrix G : Matrix G.Dart G.Dart ℕ) ^ k * ((matrix G : Matrix G.Dart G.Dart ℕ) * ((matrix G : Matrix G.Dart G.Dart ℕ))ᵀ) * ((matrix G : Matrix G.Dart G.Dart ℕ) ^ k)ᵀ * (starts G)ᵀ
      by simp only [Matrix.mul_assoc]]
  rw [branch_gram G hc, ends_gram]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, join_opposed, add_assoc]

/-- Exact entrywise form of F7. The short-path assumption is only imposed
on even lengths from 2 through 2(k+1), at the specified pair of endpoints. -/
theorem cubic_gram_entry (hc : ∀ x, G.degree x = 3) (k : ℕ) (x y : V)
    (hshort : ∀ m ≤ k, openCount G (m+1+m) x y = 0) :
    (openCount G k * (openCount G k)ᵀ) x y =
      (3 * 2 ^ k) * (1 : Matrix V V ℕ) x y := by
  have haux (j : ℕ) (hj : j ≤ k) :
      prefixGram G j x y = (3*2^j) * (1 : Matrix V V ℕ) x y := by
    induction j with
    | zero =>
      simp [prefixGram, starts_gram G hc, Matrix.smul_apply]
    | succ j ih =>
      rw [prefixGram_succ G hc]
      simp only [Matrix.add_apply, hshort j (by omega), add_zero, ih (by omega), pow_succ]
      ring
  rw [openCount_gram_split, Matrix.add_apply, hshort k le_rfl, add_zero, haux k le_rfl]

/-- The genuine matrix compression from F7 can select any core fibre of
a cubic completion. Outside the selected set the projection vanishes. -/
theorem cubic_fibre_gram (hc : ∀ x, G.degree x = 3) (k : ℕ) (S : Finset V)
    (hshort : ∀ x ∈ S, ∀ y ∈ S, ∀ m ≤ k, openCount G (m+1+m) x y = 0) :
    let F := Matrix.diagonal (fun x => if x ∈ S then 1 else 0 : V → ℕ)
    F * openCount G k ^ 2 * F = (3 * 2 ^ k) • F := by
  intro F
  ext x y
  simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, nsmul_eq_mul]
  rw [pow_two, ← openCount_symmetric G k]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have he := cubic_gram_entry G hc k x y (hshort x hx y hy)
      rw [openCount_symmetric G k] at he
      rw [openCount_symmetric G k, he]
      by_cases h : x = y
      · subst y; simp [hx]
      · simp [h, hx, hy]
    · have h : x ≠ y := fun eq => hy (eq ▸ hx)
      simp [hy, h]
  · by_cases h : x = y
    · subst y; simp [hx]
    · simp [h, hx]

/-- F7 in the finite cubic completion. The comparison only involves
core endpoints and lengths within the given radius. The homomorphism
to the target graph is defined solely on the original core. -/
theorem cubic_completion_fibre_gram {U W : Type*} [Fintype U] [DecidableEq U]
    (Y : SimpleGraph U) [DecidableRel Y.Adj] (hc : ∀ u, Y.degree u = 3)
    {J : SimpleGraph W} [DecidableEq W] (φ : G →g J)
    (hφ : ∀ x : V, Set.InjOn φ (G.neighborSet x))
    (ι : V ↪ U) (v : W) (k : ℕ) (hg : 2*(k+1) < J.girth)
    (hcore : ∀ x y m, m ≤ k →
      openCount Y (m+1+m) (ι x) (ι y) ≤ openCount G (m+1+m) x y) :
    let S := (Finset.univ.filter (fun x : V => φ x = v)).map ι
    let F := Matrix.diagonal (fun x => if x ∈ S then 1 else 0 : U → ℕ)
    F * openCount Y k ^ 2 * F = (3 * 2 ^ k) • F := by
  classical
  apply cubic_fibre_gram Y hc
  intro u hu u' hu' m hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu'
  have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  exact Nat.eq_zero_of_le_zero
    ((hcore x y m hm).trans_eq (openCount_eq_zero_of_lt_girth φ hφ _ (by omega) he))

private theorem R_square : R G * R G = 1 := by
  ext d e; rw [rev_mul]; simp [R, Matrix.one_apply, eq_comm]

private theorem reverse_B' :
    R G * (matrix G : Matrix _ _ ℕ) = (matrix G)ᵀ * R G := by
  ext d e
  rw [rev_mul, mul_rev]
  have h := canFollow_symm_iff d.symm e
  simp only [SimpleGraph.Dart.symm_symm] at h
  simp only [matrix, Matrix.of_apply, Matrix.transpose_apply, h]

private theorem ends_starts : ends G * starts G = (matrix G : Matrix _ _ ℕ) + R G := by
  ext d e
  change (∑ x : V, (if d.snd = x then 1 else 0) * (if e.fst = x then 1 else 0)) =
    (if CanFollow d e then 1 else 0) + (if e = d.symm then 1 else 0)
  by_cases he : e = d.symm
  · subst e; simp [CanFollow]
  · by_cases hs : d.snd = e.fst
    · simp [he, hs, CanFollow, SimpleGraph.DartAdj]
    · simp [he, hs, Ne.symm hs, CanFollow, SimpleGraph.DartAdj]

private def tailCount (k : ℕ) : ℕ := Matrix.trace ((matrix G : Matrix _ _ ℕ)^k * R G)

private theorem open_trace (k : ℕ) : Matrix.trace (openCount G k) =
    Matrix.trace ((matrix G : Matrix _ _ ℕ)^(k+1)) + tailCount G k := by
  unfold openCount
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ends_starts,
    Matrix.mul_add, Matrix.trace_add, ← pow_succ]
  rfl

private theorem tail_succ_succ (hc : ∀ x, G.degree x ≤ 3) (k : ℕ) :
    tailCount G (k+2) ≤ 2 * tailCount G k + Matrix.trace ((matrix G : Matrix _ _ ℕ)^(k+1)) := by
  let B : Matrix G.Dart G.Dart ℕ := matrix G
  have mono {A A' C D : Matrix G.Dart G.Dart ℕ} (ha : ∀ x y, A x y ≤ A' x y) :
      Matrix.trace (C*A*D) ≤ Matrix.trace (C*A'*D) := by
    apply Finset.sum_le_sum
    intro x _
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro y _
    apply Nat.mul_le_mul_right
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ha i y)
  calc
    tailCount G (k+2) = Matrix.trace (B * (B^k * B * R G)) := by
      change Matrix.trace (B^(k+2) * _) = _
      rw [show k+2=1+(k+1) by omega, pow_add, pow_one, pow_succ]
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((B^k * B * R G) * B) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B^k * (B*Bᵀ) * R G) := by
      simp only [Matrix.mul_assoc]
      rw [show R G * B = Bᵀ * R G from reverse_B' G]
    _ ≤ Matrix.trace (B^k * (1+ends G * (ends G)ᵀ) * R G) := mono (branch_le G hc)
    _ = _ := by
      rw [ends_gram]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.trace_add]
      have he : B ^ k * ((matrix G : Matrix _ _ ℕ) * R G) * R G = B ^ (k+1) := by
        simp only [Matrix.mul_assoc, R_square, Matrix.mul_one, pow_succ, B]
      rw [he]
      change _ = 2 * Matrix.trace (B^k * R G) + Matrix.trace (B^(k+1))
      omega

/-- Unnormalized tail-stripping estimate (F4) for all finite subcubic
graphs, by exact reversal identities on darts. -/
theorem even_open_trace_le (hc : ∀ x, G.degree x ≤ 3) (m : ℕ) :
    Matrix.trace (openCount G (2*m+1)) ≤ ∑ i ∈ Finset.range (m+1),
      2^(m-i) * Matrix.trace ((matrix G : Matrix _ _ ℕ)^(2*i+2)) := by
  let T (i : ℕ) := Matrix.trace ((matrix G : Matrix _ _ ℕ)^(2*i+2))
  induction m with
  | zero =>
    have ht : tailCount G 1 = 0 := by
      unfold tailCount; rw [pow_one]
      apply Finset.sum_eq_zero
      intro d _
      simp only [Matrix.diag_apply, mul_rev]
      simp [matrix, CanFollow]
    simp [open_trace, ht]
  | succ m ih =>
    let k := 2*m+1
    have ht := tail_succ_succ G hc k
    have ho := open_trace G k
    have hn := open_trace G (k+2)
    have hstep : Matrix.trace (openCount G (k+2)) ≤ T (m+1) + 2*Matrix.trace (openCount G k) := by
      change Matrix.trace (openCount G (k+2)) ≤ Matrix.trace ((matrix G : Matrix _ _ ℕ)^(2*(m+1)+2)) + _
      rw [show 2*(m+1)+2=k+2+1 by dsimp [k]; omega]
      omega
    rw [show 2*(m+1)+1=k+2 by dsimp [k]; omega]
    apply hstep.trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih) (T (m+1))).trans_eq
    rw [Finset.sum_range_succ (n := m+1), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [add_comm]
    apply congrArg (· + T (m+1))
    apply Finset.sum_congr rfl
    intro i hi
    rw [show m+1-i=(m-i)+1 by have := Finset.mem_range.mp hi; omega, pow_succ]
    ring

end Erdos64.FiberCollision

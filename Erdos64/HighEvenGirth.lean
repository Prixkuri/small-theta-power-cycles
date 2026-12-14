import Erdos64.Stage
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Order.Preorder.Finite

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

/-- The even-cycle exclusion in Section 4, stated without a special value for
the least even cycle length when no even cycle exists. -/
def NoShortEvenCycle (G : SimpleGraph V) (threshold : ℝ) : Prop :=
  ∀ t : ℕ, Even t → (t : ℝ) ≤ threshold → ¬ HasCycleLength G t

theorem NoShortEvenCycle.of_le {H : SimpleGraph V} {threshold : ℝ}
    (h : NoShortEvenCycle G threshold) (hle : H ≤ G) : NoShortEvenCycle H threshold := by
  intro t he ht ⟨v, w, hw, hwlen⟩
  exact h t he ht ⟨v, w.mapLe hle, hw.mapLe hle, by simpa using hwlen⟩

/-- The exact target of Section 4 with the constant given in the Markdown. -/
def Statement : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    NoShortEvenCycle G (1000000 * Real.logb 2 (Real.logb 2 (n : ℝ))) →
    HasPowerCycle G

/-- The sharpened statement with the explicit order cutoff from the
standalone proof. The exponent is kept symbolic. -/
def ExplicitStatement : Prop :=
  ∀ n : ℕ, 2 ^ (2 ^ (400 : ℕ)) ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    NoShortEvenCycle G (1000000 * Real.logb 2 (Real.logb 2 (n : ℝ))) →
    HasPowerCycle G

theorem statement_of_explicit (h : ExplicitStatement) : Statement :=
  ⟨2 ^ (2 ^ (400 : ℕ)), h⟩

/-- The initial edge-minimal reduction in Section 4.1. Every surviving edge
has an endpoint of degree three, so vertices of higher degree are independent. -/
theorem exists_spanning_subgraph_with_degree_three_endpoint [Fintype V]
    (hG : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, 3 ≤ Nat.card (H.neighborSet v)) ∧
      ∀ ⦃u v⦄, H.Adj u v → Nat.card (H.neighborSet u) = 3 ∨ Nat.card (H.neighborSet v) = 3 := by
  classical
  let P (H : SimpleGraph V) := ∀ v, 3 ≤ Nat.card (H.neighborSet v)
  obtain ⟨H, hHG, hH⟩ := Finite.exists_le_minimal (p := P) (a := G) hG
  refine ⟨H, hHG, hH.prop, ?_⟩
  intro u v huv
  by_contra! h
  let H' := H.deleteEdges {s(u, v)}
  letI : DecidableRel H'.Adj := fun _ _ => Classical.propDecidable _
  have degree_eq (K : SimpleGraph V) (x : V) : Nat.card (K.neighborSet x) = K.degree x := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have endpoint (x y : V) (he : s(x, y) = s(u, v)) (hd : 4 ≤ H.degree x) :
      3 ≤ H'.degree x := by
    have hsub : (H.neighborFinset x).erase y ⊆ H'.neighborFinset x := by
      intro z hz
      obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hz
      simp only [mem_neighborFinset] at hadj ⊢
      apply deleteEdges_adj.mpr
      refine ⟨hadj, ?_⟩
      simp only [Set.mem_singleton_iff, ← he, Sym2.mk_eq_mk_iff, Prod.swap_prod_mk, Prod.mk.injEq]
      rintro (⟨_, hzy⟩ | ⟨hxy, hzx⟩)
      · exact hne hzy
      · exact hne (hzx.trans hxy)
    have hc := Finset.card_le_card hsub
    have he' : (H.neighborFinset x).card - 1 ≤ ((H.neighborFinset x).erase y).card :=
      Finset.pred_card_le_card_erase
    change H.degree x - 1 ≤ _ at he'
    change _ ≤ H'.degree x at hc
    omega
  have hH' : P H' := by
    intro x
    change 3 ≤ Nat.card (H'.neighborSet x)
    rw [degree_eq]
    by_cases hxu : x = u
    · subst x
      exact endpoint u v rfl (by have hd := hH.prop u; simp only [degree_eq] at hd h; omega)
    by_cases hxv : x = v
    · subst x
      exact endpoint v u Sym2.eq_swap
        (by have hd := hH.prop v; simp only [degree_eq] at hd h; omega)
    have hsub : H.neighborFinset x ⊆ H'.neighborFinset x := by
      intro y hy
      simp only [mem_neighborFinset] at hy ⊢
      apply deleteEdges_adj.mpr
      refine ⟨hy, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.mk_eq_mk_iff, Prod.swap_prod_mk, Prod.mk.injEq]
      rintro (⟨h', _⟩ | ⟨h', _⟩)
      · exact hxu h'
      · exact hxv h'
    have hd := hH.prop x
    rw [degree_eq] at hd
    exact hd.trans (Finset.card_le_card hsub)
  have heq : H' = H := hH.eq_of_le hH' (H.deleteEdges_le _)
  have hdeleted : ¬ H'.Adj u v := by simp [H']
  rw [heq] at hdeleted
  exact hdeleted huv

/-- Counting each edge at a degree-three endpoint gives the bound in 4.1. -/
theorem edge_count_le_of_degree_three_endpoint [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (h : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    G.edgeFinset.card ≤ 3 * Fintype.card V := by
  let low := Finset.univ.filter (fun v : V => G.degree v = 3)
  have cover : G.edgeFinset ⊆ low.biUnion (fun v => G.incidenceFinset v) := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have huv : G.Adj u v := mem_edgeFinset.mp he
      rcases h huv with hu | hv
      · exact Finset.mem_biUnion.mpr ⟨u, by simp [low, hu], by
          simp [huv]⟩
      · exact Finset.mem_biUnion.mpr ⟨v, by simp [low, hv], by
          simp [mk'_mem_incidenceSet_iff, huv]⟩
  calc
    G.edgeFinset.card ≤ (low.biUnion fun v => G.incidenceFinset v).card :=
      Finset.card_le_card cover
    _ ≤ low.card * 3 := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro v hv
      have hdeg : G.degree v = 3 := (Finset.mem_filter.mp hv).2
      simp [hdeg])
    _ ≤ 3 * Fintype.card V := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_univ low)

/-- Every integer between zero and the sum of the local capacities can be
allocated to the individual groups. This is the greedy step of Section 4.2. -/
theorem exists_route_increments (capacities : List ℕ) (q : ℕ) (hq : q ≤ capacities.sum) :
    ∃ increments : List ℕ, List.Forall₂ (· ≤ ·) increments capacities ∧ increments.sum = q := by
  induction capacities generalizing q with
  | nil =>
    exact ⟨[], .nil, (Nat.eq_zero_of_le_zero hq).symm⟩
  | cons c cs ih =>
    have hrest : q - c ≤ cs.sum := by simp at hq; omega
    obtain ⟨xs, hxs, hsum⟩ := ih (q - c) hrest
    refine ⟨min q c :: xs, .cons (min_le_right ..) hxs, ?_⟩
    simp only [List.sum_cons, hsum]
    omega

/-- If at least one local turn has two consecutive choices, the lifted
length interval contains a short even length. -/
theorem even_length_in_lift_interval {t a p s d : ℕ}
    (hgroups : a + p + s + 2 * d ≤ t) (hchoice : 0 < a + s + d) :
    ∃ n : ℕ, Even n ∧ t + a + p + d ≤ n ∧
      n ≤ t + 2 * a + p + s + 3 * d ∧ n ≤ 3 * t := by
  let L := t + a + p + d
  refine ⟨L + L % 2, ?_, ?_, ?_, ?_⟩
  · exact ⟨(L + L % 2) / 2, by omega⟩
  all_goals dsimp [L]; omega

/-- The pointwise inequality behind the symmetrized collision sum in 4.4. -/
theorem symmetrize_collision_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b h : ℕ) :
    x ^ (a + h) * y ^ (b + h) + y ^ (a + h) * x ^ (b + h) ≤
      x ^ (a + b + h) * y ^ h + y ^ (a + b + h) * x ^ h := by
  have hab : 0 ≤ (x ^ a - y ^ a) * (x ^ b - y ^ b) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
  simp only [pow_add]
  nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hx h) (pow_nonneg hy h)) hab]

open scoped BigOperators in
/-- Summing the pointwise rearrangement against the symmetric collision
kernel, then using the row moment bound of Section 4.4. -/
theorem collision_sum_le_of_row_moment {ι : Type*} [Fintype ι]
    (H : ι → ι → ℝ) (x w : ι → ℝ) (C : ℝ) (a b h : ℕ)
    (hH : ∀ k l, 0 ≤ H k l) (hsymm : ∀ k l, H k l = H l k) (hx : ∀ k, 0 ≤ x k)
    (hrow : ∀ k, ∑ l, H k l * x l ^ h ≤ C * w k) :
    ∑ k, ∑ l, H k l * (x k ^ (a + h) * x l ^ (b + h)) ≤
      C * ∑ k, w k * x k ^ (a + b + h) := by
  let F (u v : ℕ) := ∑ k, ∑ l, H k l * (x k ^ u * x l ^ v)
  have swapped (u v : ℕ) : (∑ k, ∑ l, H k l * (x l ^ u * x k ^ v)) = F u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by rw [hsymm l k]
  have hsum : F (a + h) (b + h) ≤ F (a + b + h) h := by
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
        mul_le_mul_of_nonneg_left (symmetrize_collision_powers (hx k) (hx l) a b h) (hH k l)))
    simp only [mul_add, Finset.sum_add_distrib] at hle
    rw [swapped, swapped] at hle
    change F (a + h) (b + h) + F (a + h) (b + h) ≤
      F (a + b + h) h + F (a + b + h) h at hle
    linarith
  refine hsum.trans ?_
  unfold F
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc
    _ = (∑ l, H k l * x l ^ h) * x k ^ (a + b + h) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ (C * w k) * x k ^ (a + b + h) :=
      mul_le_mul_of_nonneg_right (hrow k) (pow_nonneg (hx k) _)
    _ = _ := by ring

/-- Once both normalized counting bounds of (4.4e) are strict, at least one
object counted by the total remains after removing all collisions. -/
theorem positive_after_collision_removal {T U D : ℝ} (hD : 0 < D)
    (hT : 1 / 2 < T / D) (hU : U / D < 1 / 2) : 0 < T - U := by
  have ht := (lt_div_iff₀ hD).mp hT
  have hu := (div_lt_iff₀ hD).mp hU
  linarith

open scoped BigOperators in
/-- The entropy of a positive probability vector is bounded by the logarithm
of its support size. The proof uses `log x ≤ x - 1` term by term. -/
theorem entropy_le_log_support {ι : Type*} (support : Finset ι) (p : ι → ℝ)
    (hne : support.Nonempty) (hp : ∀ i ∈ support, 0 < p i)
    (hsum : ∑ i ∈ support, p i = 1) :
    ∑ i ∈ support, p i * Real.logb 2 (1 / p i) ≤ Real.logb 2 (support.card : ℝ) := by
  let m := (support.card : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast hne.card_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_div_iff_of_pos_right hlog).2
  have hterm (i : ι) (hi : i ∈ support) :
      p i * Real.log (1 / p i) ≤ p i * Real.log m + (1 / m - p i) := by
    have hpi := hp i hi
    have heq : 1 / p i = m * (1 / (m * p i)) := by field_simp
    have hmul : p i * (1 / (m * p i)) = 1 / m := by field_simp
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (m * p i))) hpi.le
    rw [mul_sub, hmul, mul_one] at h
    rw [heq, Real.log_mul hm.ne' (by positivity)]
    linarith only [h, mul_add (p i) (Real.log m) (Real.log (1 / (m * p i)))]
  calc
    _ ≤ ∑ i ∈ support, (p i * Real.log m + (1 / m - p i)) :=
      Finset.sum_le_sum hterm
    _ = Real.log m := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum,
        one_mul, Finset.sum_const, nsmul_eq_mul]
      change Real.log m + (m * (1 / m) - 1) = Real.log m
      field_simp
      ring

open scoped BigOperators in
/-- The finite entropy chain rule for appending one transition, including
zero probabilities. Here `contribution 0 = 0` under mathlib's totalized log. -/
theorem entropy_append_transition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (P : ι → κ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) :
    let contribution := fun x : ℝ => x * Real.logb 2 (1 / x)
    (∑ i, ∑ j, contribution (p i * P i j)) =
      (∑ i, contribution (p i)) + ∑ i, p i * ∑ j, contribution (P i j) := by
  let c := fun x : ℝ => x * Real.logb 2 (1 / x)
  have hmul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : c (x * y) = y * c x + x * c y := by
    by_cases hx₀ : x = 0
    · simp [hx₀, c]
    by_cases hy₀ : y = 0
    · simp [hy₀, c]
    have hinv : 1 / (x * y) = (1 / x) * (1 / y) := by field_simp
    dsimp [c]
    rw [hinv, Real.logb_mul (one_div_ne_zero hx₀) (one_div_ne_zero hy₀)]
    ring
  change (∑ i, ∑ j, c (p i * P i j)) = (∑ i, c (p i)) + ∑ i, p i * ∑ j, c (P i j)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [hmul (p i) _ (hp i) (hP i _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hrow i, one_mul]

/-- The last comparison in (4.3a). The upper estimate is the matrix-growth
bound and the lower estimate is the entropy bound for the trajectory count. -/
theorem rate_le_of_growth_bounds {rate ρ : ℝ} (hρ : 0 ≤ ρ) (count : ℕ → ℝ)
    (hlower : ∀ k, rate ^ k ≤ count k)
    (hupper : ∀ u > ρ, ∃ C : ℝ, ∀ k, count k ≤ C * u ^ k) : rate ≤ ρ := by
  by_contra! h
  let u := (ρ + rate) / 2
  have hu₀ : 0 < u := by dsimp [u]; linarith
  have huρ : ρ < u := by dsimp [u]; linarith
  have hur : u < rate := by dsimp [u]; linarith
  obtain ⟨C, hC⟩ := hupper u huρ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show 1 < rate / u by
    exact (one_lt_div hu₀).2 hur)
  rw [div_pow, lt_div_iff₀ (pow_pos hu₀ k)] at hk
  exact hk.not_ge ((hlower k).trans (hC k))

/-- Degree counts in the second and third branches of Section 4.3. The
integer equalities are stated as edge and vertex counts before subtraction. -/
theorem split_counts {m w r M b N a : ℤ}
    (hM : M = 2 * m - w - r) (hb : b = m - w + 2 * r)
    (hN : N = 2 * M + b) (ha : a = 2 * M - 2 * b) :
    N = 5 * m - 3 * w ∧ a = 2 * m - 6 * r ∧ 5 * a - 2 * N = 6 * (w - 5 * r) := by
  omega

/-- Converting the first two degree-count margins to the common exponent. -/
theorem degree_margin {m N a : ℝ} (hm : 0 < m) (hN : 0 < N)
    (ha : 0 ≤ a) (hNmax : N ≤ 5 * m) (hamax : a ≤ 2 * m)
    (hgap : 6 * m / 100 ≤ 5 * a - 2 * N) :
    1 / 2 + 1 / 40000 < 3 * a / (2 * N + a) := by
  have hden : 0 < 2 * N + a := by linarith only [hN, ha]
  have hbound : 2 * N + a ≤ 12 * m := by linarith only [hNmax, hamax]
  apply (lt_div_iff₀ hden).2
  linarith only [hbound, hgap, hm]

theorem light_edges_margin {m w N a : ℝ} (hm : 0 < m)
    (hw : w < m / 8) (hN : N ≤ 2 * m) (ha : 2 * m - 6 * w ≤ a) :
    6 * m / 100 ≤ 5 * a - 2 * N := by
  linarith

/-- The numerical inequality in the third branch, with tilt `1/200`. -/
theorem tilted_margin {f avg : ℝ} (hf : 1 / 25 ≤ f) (havg : avg ≤ 2)
    (havg0 : 0 < avg) :
    1 / 2 + 1 / 40000 <
      (1 - (1 / 200) ^ 2) * (1 + (1 / 200) * f) / (avg + (1 / 200) * f) := by
  apply (lt_div_iff₀ (by linarith : 0 < avg + 1 / 200 * f)).2
  norm_num
  linarith

/-- Conservation of the three symmetric transition flows at a degree-three vertex. -/
theorem flow_conservation (x y z : ℝ) :
    (x + y - z) / 2 + (x + z - y) / 2 = x := by ring

theorem tilted_flow_pos {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : z ≤ 1 + 1 / 200) : 0 < (x + y - z) / 2 := by
  linarith

/-- One entry of the integer flow table is positive, and the two off-diagonal
entries of the row sum to the incoming dart's weight. -/
theorem integer_flow_row {i j k : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) :
    0 < 200 + i + j - k ∧
      (200 + i + j - k) + (200 + i + k - j) = 2 * (200 + i) := by
  omega

open scoped BigOperators in
/-- Equal row and column masses give stationarity after normalization.
Entries of zero-mass rows may use an arbitrary stochastic fallback. -/
theorem stationary_of_conserved_flow {ι : Type*} [Fintype ι]
    (flow : ι → ι → ℝ) (mass : ι → ℝ) (fallback : ι → ι → ℝ)
    (hflow : ∀ i j, 0 ≤ flow i j)
    (hrow : ∀ i, ∑ j, flow i j = mass i) (hcol : ∀ j, ∑ i, flow i j = mass j)
    (htotal : 0 < ∑ i, mass i)
    (hfallback₀ : ∀ i j, 0 ≤ fallback i j) (hfallback : ∀ i, ∑ j, fallback i j = 1) :
    let total := ∑ i, mass i
    let π := fun i => mass i / total
    let P := fun i j => if mass i = 0 then fallback i j else flow i j / mass i
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
      (∀ j, ∑ i, π i * P i j = π j) := by
  dsimp
  have hmass (i : ι) : 0 ≤ mass i := by
    rw [← hrow i]
    exact Finset.sum_nonneg (fun j _ => hflow i j)
  refine ⟨fun i => div_nonneg (hmass i) htotal.le, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self htotal.ne']
  · intro i j
    split_ifs
    · exact hfallback₀ i j
    · exact div_nonneg (hflow i j) (hmass i)
  · intro i
    by_cases hi : mass i = 0
    · simpa only [hi, if_true] using hfallback i
    · simp only [hi, if_false, ← Finset.sum_div, hrow, div_self hi]
  · intro j
    rw [← hcol j, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : mass i = 0
    · have hij : flow i j ≤ mass i := by
        rw [← hrow i]
        exact Finset.single_le_sum (fun k _ => hflow i k) (Finset.mem_univ j)
      have hz : flow i j = 0 := le_antisymm (hij.trans_eq hi) (hflow i j)
      simp [hi, hz]
    · simp only [hi, if_false]
      rw [div_mul_div_comm, mul_comm (mass i), mul_div_mul_right _ _ hi]

/-- The scalar eigenvalue estimate in Section 4.4. The real quadratic
equation is the premise supplied by the graph-specific spectral argument. -/
theorem normSq_of_nonreal_quadratic_root {z : ℂ} {a b : ℝ} (hz : z.im ≠ 0)
    (hroot : z ^ (2 : ℕ) - (a : ℂ) * z + (b : ℂ) = 0) :
    Complex.normSq z = b := by
  have hi := congrArg Complex.im hroot
  have hr := congrArg Complex.re hroot
  simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at hi
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hr
  have hmul : (2 * z.re - a) * z.im = 0 := by nlinarith only [hi]
  have ha : 2 * z.re - a = 0 := (mul_eq_zero.mp hmul).resolve_right hz
  change z.re * z.re + z.im * z.im = b
  nlinarith [congrArg (· * z.re) ha]

/-- Arithmetic in the chosen spectral constants of Section 4.4. -/
theorem spectral_ratio :
    let a₀ := (2 : ℝ) ^ ((1 / 2 + 1 / 40000 : ℝ) - 1)
    let s := (2 : ℝ) ^ (-1 / 2 + 1 / 160000 : ℝ)
    s * (2 : ℝ) ^ (1 / 160000 : ℝ) / a₀ = (2 : ℝ) ^ (-1 / 80000 : ℝ) ∧
      s / a₀ = (2 : ℝ) ^ (-3 / 160000 : ℝ) := by
  dsimp
  have hb : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [← Real.rpow_add hb, ← Real.rpow_sub hb]
    congr 1
    norm_num
  · rw [← Real.rpow_sub hb]
    congr 1
    norm_num

/-- Quantifies the term `N (s/a₀)^t` at the stated value of `K`. -/
theorem small_spectral_term {N t : ℝ} (hN : 0 < N)
    (ht : 160000 * Real.logb 2 N ≤ t) :
    N * ((2 : ℝ) ^ (-3 / 160000 : ℝ)) ^ t ≤ N ^ (-2 : ℝ) := by
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  rw [← Real.rpow_mul hb]
  calc
    _ ≤ N * (2 : ℝ) ^ (Real.logb 2 N * (-3)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hN.le
    _ = _ := by
      rw [Real.rpow_mul hb, Real.rpow_logb (by norm_num) (by norm_num) hN]
      conv_lhs => lhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      norm_num

/-- The numerical decay of the repeated-projection bound, once the
spectral argument has produced the factor `t² (2^(-1/80000))^h`. -/
theorem projection_error_decay {N t h : ℝ} (hN : 1 < N) (ht₀ : 0 ≤ t)
    (ht : t ≤ 320000 * Real.logb 2 N)
    (hh : 200000 * Real.logb 2 (Real.logb 2 N) - 2 ≤ h) :
    t ^ (2 : ℕ) * ((2 : ℝ) ^ (-1 / 80000 : ℝ)) ^ h ≤
      (320000 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (1 / 40000 : ℝ) *
        (Real.logb 2 N) ^ (-1 / 2 : ℝ) := by
  let L := Real.logb 2 N
  have hL : 0 < L := Real.logb_pos (by norm_num) hN
  have hb : (0 : ℝ) < 2 := by norm_num
  have hpow : ((2 : ℝ) ^ (-1 / 80000 : ℝ)) ^ h ≤
      (2 : ℝ) ^ (1 / 40000 : ℝ) * L ^ (-5 / 2 : ℝ) := by
    rw [← Real.rpow_mul hb.le,
      ← Real.rpow_logb hb (by norm_num) hL, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (-1 / 80000 : ℝ) * h ≤ 1 / 40000 + Real.logb 2 L * (-5 / 2)
    change 200000 * Real.logb 2 L - 2 ≤ h at hh
    linarith
  calc
    _ ≤ (320000 * L) ^ (2 : ℕ) * ((2 : ℝ) ^ (1 / 40000 : ℝ) * L ^ (-5 / 2 : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ ht₀ ht 2) hpow (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow]
      conv_lhs => lhs; rhs; rw [← Real.rpow_natCast]
      calc
        _ = (320000 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (1 / 40000 : ℝ) *
            (L ^ ((2 : ℕ) : ℝ) * L ^ (-5 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hL]; congr 2; norm_num

/-- The chosen (L) fits under the claimed even-cycle threshold once
`log₂ (log₂ n) ≥ 5` and `n ≥ 15`. -/
theorem cutoff_bound {n : ℝ} (hn : 15 ≤ n) (hlog : 5 ≤ Real.logb 2 (Real.logb 2 n)) :
    let L := ⌈200000 * Real.logb 2 (Real.logb 2 (15 * n))⌉₊
    4 * (L : ℝ) + 4 ≤ 1000000 * Real.logb 2 (Real.logb 2 n) := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hnlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by linarith)
  have h₁ : Real.logb 2 (15 * n) ≤ 2 * Real.logb 2 n := by
    calc
      Real.logb 2 (15 * n) ≤ Real.logb 2 (n ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
      _ = _ := by rw [Real.logb_pow]; norm_num
  have h₂ : Real.logb 2 (Real.logb 2 (15 * n)) ≤ 1 + Real.logb 2 (Real.logb 2 n) := by
    calc
      Real.logb 2 (Real.logb 2 (15 * n)) ≤ Real.logb 2 (2 * Real.logb 2 n) :=
        Real.logb_le_logb_of_le (by norm_num)
          (Real.logb_pos (by norm_num) (by linarith)) h₁
      _ = _ := by rw [Real.logb_mul (by norm_num) hnlog.ne', Real.logb_self_eq_one (by norm_num)]
  have hx : 0 ≤ 200000 * Real.logb 2 (Real.logb 2 (15 * n)) := by
    have ht : 1 ≤ Real.logb 2 (15 * n) := by
      rw [← Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ht)
  have hceil := Nat.ceil_lt_add_one hx
  linarith

/-- A double-exponential lower bound, converted to the iterated logarithm
without evaluating the double exponential. -/
theorem iterated_logb_ge_of_pow_pow {k n : ℕ} (hn : 2 ^ (2 ^ k) ≤ n) :
    (k : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hcast : (2 : ℝ) ^ ((2 : ℕ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (pow_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℕ) ^ k)) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h₁
  have hcast₂ : (2 : ℝ) ^ k ≤ Real.logb 2 (n : ℝ) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h₁
  have h₂ := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (pow_pos (by norm_num : (0 : ℝ) < 2) k) hcast₂
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h₂

set_option exponentiation.threshold 512 in
/-- The integer chosen for the contraction argument meets both bounds in
the standalone proof for every graph order above the explicit cutoff. -/
theorem explicit_cutoff_bound {n : ℕ} (hn : 2 ^ (2 ^ (400 : ℕ)) ≤ n) :
    let L := ⌈200000 * Real.logb 2 (Real.logb 2 (15 * (n : ℝ)))⌉₊
    5 ≤ L ∧ 4 * (L : ℝ) + 4 ≤ 1000000 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have h4 : (4 : ℕ) ≤ 2 ^ (400 : ℕ) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 2 ≤ 400)
  have h15 : 15 ≤ n := calc
    _ ≤ 2 ^ (4 : ℕ) := by decide
    _ ≤ 2 ^ (2 ^ (400 : ℕ)) := Nat.pow_le_pow_right (by decide) h4
    _ ≤ _ := hn
  have h15' : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h15
  have hlog : (400 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    simpa only [Nat.cast_ofNat] using iterated_logb_ge_of_pow_pow hn
  have hinner := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by linarith : (0 : ℝ) < n) (by linarith : (n : ℝ) ≤ 15 * n)
  have houter := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Real.logb_pos (by norm_num) (by linarith : (1 : ℝ) < n)) hinner
  dsimp
  refine ⟨?_, cutoff_bound h15' (by linarith)⟩
  have hlo : (5 : ℝ) ≤ 200000 * Real.logb 2 (Real.logb 2 (15 * (n : ℝ))) := by
    linarith
  have hc := hlo.trans (Nat.le_ceil _)
  exact_mod_cast hc

/-- The lower core-size comparison in the standalone proof. -/
theorem core_order_ge_pow_pow {k n N : ℕ} (hn : 2 ^ (2 ^ (k + 1)) ≤ n)
    (hn₀ : 7 ≤ n) (hN : 2 * (n : ℝ) / 5 ≤ (N : ℝ)) :
    2 ^ (2 ^ k) ≤ N := by
  have hn₀' : (7 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hsize : (n : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
    have hbig : (5 : ℝ) / 2 ≤ N := by linarith
    have hmul := mul_le_mul_of_nonneg_right hbig (by positivity : (0 : ℝ) ≤ N)
    nlinarith
  rw [pow_succ, pow_mul] at hn
  have hnn : n ≤ N ^ 2 := by exact_mod_cast hsize
  exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp (hn.trans hnn)

set_option exponentiation.threshold 512 in
/-- The coarse spectral constants and the concrete order bound in the
standalone proof. The bounds on the two geometric-series constants are inputs. -/
theorem spectral_order_threshold {Cs Gs : ℝ} (hc₀ : 0 ≤ Cs) (hg₀ : 0 ≤ Gs)
    (hc : Cs ≤ 2 * 640000 ^ (2 : ℕ)) (hg : Gs ≤ 160000) :
    let M := 8 * Gs + 1 + 2 * Cs
    let A := 8 * Cs ^ (2 : ℕ) * M
    ⌈max 4 ((2 : ℝ) ^ ((4 * A * (320000 : ℝ) ^ (2 : ℕ) *
      (2 : ℝ) ^ (1 / 40000 : ℝ)) ^ (2 : ℕ)))⌉₊ ≤ 2 ^ (2 ^ (332 : ℕ)) := by
  let M := 8 * Gs + 1 + 2 * Cs
  let A := 8 * Cs ^ (2 : ℕ) * M
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hM : M ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num [M] at *; linarith
  have hC : Cs ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num at *; linarith
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hA : A ≤ (2 : ℝ) ^ (125 : ℕ) := calc
    A ≤ (8 * ((2 : ℝ) ^ (40 : ℕ)) ^ (2 : ℕ)) * ((2 : ℝ) ^ (42 : ℕ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hC _) (by norm_num))
        hM hM₀ (by positivity)
    _ = _ := by norm_num
  let q := 4 * A * (320000 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (1 / 40000 : ℝ)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ (2 : ℝ) ^ (166 : ℕ) := calc
    q ≤ 4 * ((2 : ℝ) ^ (125 : ℕ)) * ((2 : ℝ) ^ (19 : ℕ)) ^ (2 : ℕ) * 2 := by
      have hr : (2 : ℝ) ^ (1 / 40000 : ℝ) ≤ 2 := by
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      have hs : (320000 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (19 : ℕ)) ^ (2 : ℕ) := by
        norm_num
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
        hs (by positivity) (by positivity)) hr (by positivity) (by positivity)
    _ = _ := by norm_num
  have hpow : q ^ (2 : ℕ) ≤ (2 : ℝ) ^ (332 : ℕ) := by
    have h := pow_le_pow_left₀ hq₀ hq 2
    rwa [← pow_mul] at h
  let E : ℕ := 2 ^ (332 : ℕ)
  change ⌈max 4 ((2 : ℝ) ^ (q ^ (2 : ℕ)))⌉₊ ≤ 2 ^ E
  apply Nat.ceil_le.mpr
  apply max_le
  · have h : 2 ≤ E := calc
      2 = 2 ^ (1 : ℕ) := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide)
    have hw := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    change ((4 : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ)
    exact Nat.cast_le.mpr hw
  · calc
      _ ≤ (2 : ℝ) ^ (E : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by simpa only [E, Nat.cast_pow, Nat.cast_ofNat] using hpow)
      _ = _ := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- The power-of-two selection and lifting at the end of Section 4.4.
The interval comes from the spectral argument. The lift may double the length. -/
theorem hasPowerCycle_of_projected_even_interval {x : ℝ} (hx : 3 ≤ x) {scale : ℕ}
    (hscale : scale = 1 ∨ scale = 2)
    (hinterval : ∀ t : ℕ, x ≤ (t : ℝ) → (t : ℝ) ≤ 2 * x →
      Even t → HasCycleLength J t)
    (hlift : ∀ t, HasCycleLength J t → HasCycleLength G (scale * t)) :
    HasPowerCycle G := by
  let L := ⌈x⌉₊
  have hL : 3 ≤ L := by
    have h := hx.trans (Nat.le_ceil x)
    exact_mod_cast h
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow_two_in_interval hL (U := 2 * L - 2) le_rfl
  have hlocast : (L : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhicast : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (L : ℝ) - 2 := by
    have h' : 2 ^ k + 2 ≤ 2 * L := by omega
    have hc : ((2 ^ k + 2 : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at hc ⊢
    linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hcy := hlift _ (hinterval _ ((Nat.le_ceil x).trans hlocast)
    (by change (⌈x⌉₊ : ℝ) < x + 1 at hceil; dsimp [L] at hhicast; linarith)
    ((Nat.even_pow' (by omega : k ≠ 0)).2 (by decide)))
  rcases hscale with rfl | rfl
  · exact ⟨k, hk, by simpa using hcy⟩
  · exact ⟨k + 1, by omega, by simpa [pow_succ, Nat.mul_comm] using hcy⟩

end Erdos64.HighEvenGirth

import Erdos64.ShortCycleReductions
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos64.ShortCycleReductions

open MvPolynomial

private theorem choose_pow_two_mod (n i : ℕ) :
    n.choose (2 ^ i) ≡ n / 2 ^ i % 2 [MOD 2] := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk : 2 ^ i < (2 : ℕ) ^ (i + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos i
    omega
  have hd : (2 : ℕ) ^ i / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt hk
  apply (Choose.choose_modEq_choose_mul_prod_range_choose (n := n) (k := 2 ^ i)
    (p := 2) (i + 1) |> Int.natCast_modEq_iff.mp).trans
  rw [hd, Nat.choose_zero_right, one_mul, Finset.prod_range_succ, Nat.div_self (Nat.two_pow_pos i)]
  have hprod : ∏ j ∈ Finset.range i, (n / 2 ^ j % 2).choose (2 ^ i / 2 ^ j % 2) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hji := Finset.mem_range.mp hj
    obtain ⟨l, hl⟩ : ∃ l, i = j + (l + 1) := ⟨i - j - 1, by omega⟩
    rw [hl, pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j), pow_succ]
    simp
  simpa [hprod] using (Nat.ModEq.refl (n / 2 ^ i % 2) : _ ≡ _ [MOD 2])

theorem pow_two_dvd_iff_low_digits_zero (n k : ℕ) :
    2 ^ k ∣ n ↔ ∀ i < k, n / 2 ^ i % 2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h i hi
      obtain ⟨m, rfl⟩ := h
      obtain ⟨l, hl⟩ : ∃ l, k + 1 = i + (l + 1) := ⟨k - i, by omega⟩
      rw [hl, pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i), pow_succ]
      rw [Nat.mul_assoc, Nat.mul_mod (2 ^ l) (2 * m), Nat.mul_mod 2 m]
      simp
    · intro h
      obtain ⟨m, hm⟩ := ih.mpr (fun i hi => h i (by omega))
      have hr := h k (Nat.lt_succ_self k)
      rw [hm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at hr
      obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      exact ⟨v, by rw [pow_succ, Nat.mul_assoc] at *; exact hm⟩

/-- A binary digit of a nonnegative weight, expressed in the coefficient
field used for the polynomial detector in §6.13. -/
theorem choose_pow_two_zmod (n i : ℕ) :
    ((n.choose (2 ^ i) : ℕ) : ZMod 2) = (n / 2 ^ i % 2 : ℕ) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact choose_pow_two_mod n i

variable {E Xs : Type*} [Fintype E] [DecidableEq E]

/-- The elementary symmetric polynomial in the edge indicator forms. -/
noncomputable def elementaryWeight (f : E → MvPolynomial Xs (ZMod 2)) (j : ℕ) :
    MvPolynomial Xs (ZMod 2) :=
  ∑ s ∈ (Finset.univ : Finset E).powersetCard j, ∏ e ∈ s, f e

omit [DecidableEq E] in
theorem elementaryWeight_degree (f : E → MvPolynomial Xs (ZMod 2)) (j : ℕ)
    (hf : ∀ e, (f e).totalDegree ≤ 1) : (elementaryWeight f j).totalDegree ≤ j := by
  classical
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [← (Finset.mem_powersetCard.mp hs).2]
  simpa using Finset.sum_le_sum (s := s) (fun e _ => hf e)

noncomputable def selectedWeight (f : E → MvPolynomial Xs (ZMod 2))
    (x : Xs → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => eval x (f e) = 1).card

theorem elementaryWeight_eval (f : E → MvPolynomial Xs (ZMod 2))
    (x : Xs → ZMod 2) (j : ℕ) :
    eval x (elementaryWeight f j) = ((selectedWeight f x).choose j : ℕ) := by
  classical
  let S : Finset E := Finset.univ.filter fun e => eval x (f e) = 1
  have hfilter : ((Finset.univ : Finset E).powersetCard j).filter (· ⊆ S) = S.powersetCard j := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact and_comm
  simp only [elementaryWeight, map_sum, map_prod]
  calc
    _ = ∑ p ∈ (Finset.univ : Finset E).powersetCard j, if p ⊆ S then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ⊆ S
      · rw [if_pos hp]
        exact Finset.prod_eq_one fun e he => (Finset.mem_filter.mp (hp he)).2
      · rw [if_neg hp]
        obtain ⟨e, he, heS⟩ := Finset.not_subset.mp hp
        apply Finset.prod_eq_zero he
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (eval x (f e)) with h | h
        · exact h
        · exact (heS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    _ = _ := by simp only [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_powersetCard, selectedWeight, S]

noncomputable def dyadicWeightDetector (f : E → MvPolynomial Xs (ZMod 2)) (k : ℕ) :
    MvPolynomial Xs (ZMod 2) :=
  ∏ i ∈ Finset.range k, (1 + elementaryWeight f (2 ^ i))

omit [DecidableEq E] in
theorem dyadicWeightDetector_degree (f : E → MvPolynomial Xs (ZMod 2)) (k : ℕ)
    (hf : ∀ e, (f e).totalDegree ≤ 1) : (dyadicWeightDetector f k).totalDegree ≤ 2 ^ k - 1 := by
  have hsum : ∑ i ∈ Finset.range k, (2 : ℕ) ^ i = 2 ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have := Nat.two_pow_pos k
      omega
  rw [← hsum]
  apply (totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_add _ _).trans (max_le (by simp) (elementaryWeight_degree f _ hf))

theorem dyadicWeightDetector_eval_eq_one (f : E → MvPolynomial Xs (ZMod 2))
    (x : Xs → ZMod 2) (k : ℕ) :
    eval x (dyadicWeightDetector f k) = 1 ↔ 2 ^ k ∣ selectedWeight f x := by
  classical
  let n := selectedWeight f x
  have hbit (i : ℕ) :
      1 + eval x (elementaryWeight f (2 ^ i)) = 1 ↔ n / 2 ^ i % 2 = 0 := by
    rw [elementaryWeight_eval, choose_pow_two_zmod]
    change (1 : ZMod 2) + ((n / 2 ^ i % 2 : ℕ) : ZMod 2) = 1 ↔ _
    rw [add_eq_left, ZMod.natCast_eq_zero_iff]
    have h := Nat.mod_lt (n / 2 ^ i) (by decide : 0 < 2)
    omega
  rw [dyadicWeightDetector, map_prod, pow_two_dvd_iff_low_digits_zero]
  simp only [map_add, map_one]
  constructor
  · intro hh i hi
    apply (hbit i).mp
    by_contra h
    have hz : 1 + eval x (elementaryWeight f (2 ^ i)) = 0 :=
      ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_right h
    have hh' := Finset.prod_eq_zero (f := fun i => 1 + eval x (elementaryWeight f (2 ^ i)))
      (Finset.mem_range.mpr hi) hz
    exact (by decide : (1 : ZMod 2) ≠ 0) (hh.symm.trans hh')
  · intro h
    exact Finset.prod_eq_one fun i hi => (hbit i).mpr (h i (Finset.mem_range.mp hi))

/-- The algebraic part of the edge-disjoint packing argument. If evaluations
of the linear forms encode a vector space faithfully, a space of dimension at
least the dyadic modulus has a nonzero word of positive divisible weight. -/
theorem exists_nonzero_dyadic_weight [Fintype Xs] [DecidableEq Xs]
    (f : E → MvPolynomial Xs (ZMod 2)) (k : ℕ)
    (hf : ∀ e, (f e).totalDegree ≤ 1) (hz : ∀ e, eval 0 (f e) = 0)
    (hinj : ∀ x : Xs → ZMod 2, (∀ e, eval x (f e) = 0) → x = 0)
    (hcard : 2 ^ k ≤ Fintype.card Xs) :
    ∃ x : Xs → ZMod 2, 0 < selectedWeight f x ∧ 2 ^ k ∣ selectedWeight f x := by
  classical
  have hw : selectedWeight f 0 = 0 := by simp only [selectedWeight, hz, zero_ne_one,
    Finset.filter_false, Finset.card_empty]
  obtain ⟨x, hx, hdet⟩ := exists_nonzero_indicator_eval (dyadicWeightDetector f k)
    ((dyadicWeightDetector_degree f k hf).trans_lt (by
      have := Nat.two_pow_pos k
      omega)) ((dyadicWeightDetector_eval_eq_one f 0 k).mpr (by simp [hw]))
  refine ⟨x, ?_, (dyadicWeightDetector_eval_eq_one f x k).mp hdet⟩
  by_contra! h
  apply hx
  apply hinj
  intro e
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (eval x (f e)) with h' | h'
  · exact h'
  · have hp : 0 < selectedWeight f x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h'⟩⟩
    omega

/-- The weight conclusion for an actual injective linear encoding. The
upper weight bound is supplied by the graph-theoretic deletion argument. -/
theorem exists_weight_eq_power_or_double_of_linear [Fintype Xs] [DecidableEq Xs]
    (L : (Xs → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2)) (hL : Function.Injective L)
    (k : ℕ) (hcard : 2 ^ k ≤ Fintype.card Xs)
    (hcap : ∀ x : Xs → ZMod 2, (Finset.univ.filter fun e => L x e = 1).card < 3 * 2 ^ k) :
    ∃ x : Xs → ZMod 2, x ≠ 0 ∧
      ((Finset.univ.filter fun e => L x e = 1).card = 2 ^ k ∨
       (Finset.univ.filter fun e => L x e = 1).card = 2 * 2 ^ k) := by
  classical
  let f (e : E) : MvPolynomial Xs (ZMod 2) := ∑ i, C (L (Pi.single i 1) e) * X i
  have hdegree (e : E) : (f e).totalDegree ≤ 1 := by
    apply (totalDegree_finset_sum _ _).trans
    apply Finset.sup_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  have heval (x : Xs → ZMod 2) (e : E) : eval x (f e) = L x e := by
    have hsum : ∑ i, x i • Pi.single i (1 : ZMod 2) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_rhs => rw [← hsum]
    simp only [f, map_sum, map_mul, eval_C, eval_X, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hfaithful (x : Xs → ZMod 2) (hx : ∀ e, eval x (f e) = 0) : x = 0 := by
    apply hL
    ext e
    rw [map_zero, Pi.zero_apply, ← heval]
    exact hx e
  obtain ⟨x, hx, hd⟩ := exists_nonzero_dyadic_weight f k hdegree
    (fun e => by rw [heval, map_zero]; rfl) hfaithful hcard
  have hw : selectedWeight f x = (Finset.univ.filter fun e => L x e = 1).card := by
    simp only [selectedWeight, heval]
  refine ⟨x, ?_, ?_⟩
  · intro h
    subst x
    rw [hw, map_zero] at hx
    simp at hx
  · obtain ⟨a, ha⟩ := hd
    have hp : 0 < 2 ^ k := Nat.two_pow_pos _
    have ha' : 0 < a ∧ a < 3 := by
      constructor
      · by_contra! h
        have ha0 : a = 0 := by omega
        rw [ha0, Nat.mul_zero] at ha
        omega
      · apply (Nat.mul_lt_mul_left hp).mp
        rw [← ha, Nat.mul_comm (2 ^ k) 3]
        exact hw ▸ hcap x
    have hae : a = 1 ∨ a = 2 := by omega
    rcases hae with rfl | rfl
    · exact Or.inl (by simpa [hw] using ha)
    · exact Or.inr (by simpa [hw, Nat.mul_comm] using ha)

end Erdos64.ShortCycleReductions

namespace Erdos64.ShortCycleReductions

open SimpleGraph

/-- Every even spanning subgraph of a graph of minimum degree three has
at most twice the cyclomatic number minus two edges, when the ambient graph
is connected. The displayed inequality also holds without connectivity. -/
theorem even_subgraph_edge_bound {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hmin : ∀ v, 3 ≤ G.degree v) (heven : ∀ v, Even (H.degree v)) :
    H.edgeFinset.card + 2 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  classical
  have hpoint (v : V) : H.degree v + 4 ≤ 2 * G.degree v := by
    have hle : H.degree v ≤ G.degree v := degree_le_of_le hHG
    obtain ⟨j, hj⟩ := heven v
    have hm := hmin v
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_degrees_eq_twice_card_edges,
    G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

/-- The sharper edge bound after deleting a set of edges with at most two
odd-degree vertices. The exceptional set records the possible parity changes. -/
theorem even_subgraph_edge_bound_after_deletion {V : Type*} [Fintype V]
    (G K H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj] [DecidableRel H.Adj]
    (hHK : H ≤ K) (hmin : ∀ v, 3 ≤ G.degree v) (heven : ∀ v, Even (H.degree v))
    (S : Finset V) (hS : S.card ≤ 2)
    (hpar : ∀ v ∉ S, K.degree v % 2 = G.degree v % 2) :
    H.edgeFinset.card + 2 * Fintype.card V ≤ K.edgeFinset.card + G.edgeFinset.card + 1 := by
  classical
  have hpoint (v : V) :
      H.degree v + 4 ≤ K.degree v + G.degree v + if v ∈ S then 1 else 0 := by
    have hle : H.degree v ≤ K.degree v := degree_le_of_le hHK
    obtain ⟨j, hj⟩ := heven v
    have hm := hmin v
    by_cases hv : v ∈ S
    · simp only [if_pos hv]
      omega
    · simp only [if_neg hv, Nat.add_zero]
      have hp := hpar v hv
      omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hpoint v)
  simp only [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges,
    K.sum_degrees_eq_twice_card_edges, G.sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum
  simp only [Nat.cast_id] at hsum
  omega

def edgeWordGraph {V : Type*} (K : SimpleGraph V) (y : K.edgeSet → ZMod 2) :
    SimpleGraph V where
  Adj u v := ∃ h : K.Adj u v, y ⟨s(u, v), h⟩ = 1
  symm := by
    intro u v
    rintro ⟨h, hy⟩
    refine ⟨h.symm, ?_⟩
    exact (congrArg y (Subtype.ext Sym2.eq_swap)).trans hy
  loopless := fun _ h => h.choose.ne rfl

theorem edgeWordGraph_le {V : Type*} (K : SimpleGraph V) (y : K.edgeSet → ZMod 2) :
    edgeWordGraph K y ≤ K := fun _ _ h => h.choose

theorem edgeWordGraph_card {V : Type*} (K : SimpleGraph V) [Fintype K.edgeSet]
    (y : K.edgeSet → ZMod 2) :
    Nat.card (edgeWordGraph K y).edgeSet = (Finset.univ.filter fun e => y e = 1).card := by
  classical
  let F := Finset.univ.filter fun e : K.edgeSet => y e = 1
  let H := edgeWordGraph K y
  have hadj {u v : V} : H.Adj u v ↔ ∃ h : K.Adj u v, y ⟨s(u, v), h⟩ = 1 := Iff.rfl
  let f (e : F) : H.edgeSet := ⟨e.val.val, by
    rcases e with ⟨⟨z, hz⟩, he⟩
    induction z using Sym2.ind with
    | h u v => exact hadj.mpr ⟨hz, (Finset.mem_filter.mp he).2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      have he := congrArg (fun w : H.edgeSet => w.val) h
      exact Subtype.ext (Subtype.ext he)
    · rintro ⟨z, hz⟩
      induction z using Sym2.ind with
      | h u v =>
        obtain ⟨h, hy⟩ := hadj.mp hz
        exact ⟨⟨⟨s(u, v), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The graph and algebra parts of §6.13 after a suitable deletion and a
choice of cycle-space coordinates. Returns an actual even spanning subgraph. -/
theorem exists_dyadic_even_subgraph_of_encoding {V X : Type*} [Fintype V] [Fintype X]
    [DecidableEq X] (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (k r : ℕ) (hmin : ∀ v, 3 ≤ G.degree v)
    (hle : K ≤ G)
    (hr : r + Fintype.card V = G.edgeFinset.card + 1)
    (hrem : K.edgeFinset.card + (r - 2 ^ k) = G.edgeFinset.card)
    (hscale : 2 ^ k < r ∧ r ≤ 2 * 2 ^ k)
    (S : Finset V) (hS : S.card ≤ 2) (hpar : ∀ v ∉ S, K.degree v % 2 = G.degree v % 2)
    (L : (X → ZMod 2) →ₗ[ZMod 2] (K.edgeSet → ZMod 2))
    (hL : Function.Injective L) (hX : 2 ^ k ≤ Fintype.card X)
    (heven : ∀ x v, Even (Nat.card ((edgeWordGraph K (L x)).neighborSet v))) :
    ∃ H : SimpleGraph V, H ≤ K ∧ H ≤ G ∧
      (∀ v, Even (Nat.card (H.neighborSet v))) ∧
      (Nat.card H.edgeSet = 2 ^ k ∨ Nat.card H.edgeSet = 2 * 2 ^ k) := by
  classical
  have hcap (x : X → ZMod 2) :
      (Finset.univ.filter fun e => L x e = 1).card < 3 * 2 ^ k := by
    let H := edgeWordGraph K (L x)
    letI : DecidableRel H.Adj := Classical.decRel _
    have hb := even_subgraph_edge_bound_after_deletion G K H (edgeWordGraph_le K (L x)) hmin
      (fun v => by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using heven x v)
      S hS hpar
    have he : H.edgeFinset.card = (Finset.univ.filter fun e => L x e = 1).card := by
      rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
      exact edgeWordGraph_card K (L x)
    rw [he] at hb
    omega
  obtain ⟨x, _, hweight⟩ := exists_weight_eq_power_or_double_of_linear L hL k hX hcap
  let H := edgeWordGraph K (L x)
  exact ⟨H, edgeWordGraph_le K _, (edgeWordGraph_le K _).trans hle, heven x,
    by rwa [edgeWordGraph_card K (L x)]⟩

end Erdos64.ShortCycleReductions

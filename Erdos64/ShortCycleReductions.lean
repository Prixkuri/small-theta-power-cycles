import Erdos64.Stage
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.Finset.Powerset

namespace Erdos64.ShortCycleReductions

open scoped BigOperators
open MvPolynomial
open SimpleGraph

/-- The nonzero-solution step in §6.8, using mathlib's Chevalley–Warning
theorem over the two-element field. -/
theorem exists_nonzero_indicator_eval {E : Type*} [Fintype E] [DecidableEq E]
    (f : MvPolynomial E (ZMod 2)) (hd : f.totalDegree < Fintype.card E)
    (hzero : eval 0 f = 1) : ∃ x : E → ZMod 2, x ≠ 0 ∧ eval x f = 1 := by
  classical
  let g := f - 1
  have hdeg : g.totalDegree < Fintype.card E :=
    ((totalDegree_sub f 1).trans (by simp)).trans_lt hd
  have hdiv := char_dvd_card_solutions (K := ZMod 2) 2 hdeg
  by_contra! h
  letI : Unique {x : E → ZMod 2 // eval x g = 0} :=
    { default := ⟨0, by simp only [g, map_sub, map_one, hzero, sub_self]⟩
      uniq := fun x => Subtype.ext (by
        by_contra hx
        exact h x.val hx (sub_eq_zero.mp (by simpa only [g, map_sub, map_one] using x.property))) }
  simp at hdiv

/-- The ordinary-vertex factor of §6.8. Its value must be one for an
admissible assignment. -/
noncomputable def ordinaryFactor {E : Type*} [DecidableEq E] (edges : Finset E) :
    MvPolynomial E (ZMod 2) :=
  1 + (∑ e ∈ edges, X e) + ∑ pair ∈ edges.powersetCard 2, ∏ e ∈ pair, X e

theorem ordinaryFactor_degree {E : Type*} [DecidableEq E] (edges : Finset E) :
    (ordinaryFactor edges).totalDegree ≤ 2 := by
  have hlin : (∑ e ∈ edges, (X e : MvPolynomial E (ZMod 2))).totalDegree ≤ 1 :=
    (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e _ => by simp [totalDegree_X])
  have hquad :
      (∑ p ∈ edges.powersetCard 2, ∏ e ∈ p, (X e : MvPolynomial E (ZMod 2))).totalDegree ≤ 2 := by
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun p hp => ?_)
    exact (totalDegree_finset_prod _ _).trans (by simpa [totalDegree_X] using
      (Finset.mem_powersetCard.mp hp).2.le)
  refine (totalDegree_add _ _).trans (max_le ?_ hquad)
  exact (totalDegree_add _ _).trans (max_le (by simp) (hlin.trans (by decide)))

private theorem bit_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private theorem sum_bits_eq_card {E : Type*} (edges : Finset E) (x : E → ZMod 2) :
    ∑ e ∈ edges, x e = ((edges.filter fun e => x e = 1).card : ZMod 2) := by
  calc
    (∑ e ∈ edges, x e) = ∑ e ∈ edges, if x e = 1 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rcases bit_eq_zero_or_one (x e) with h | h <;> simp [h]
    _ = _ := by simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem ordinaryFactor_eval {E : Type*} [DecidableEq E] (edges : Finset E)
    (x : E → ZMod 2) :
    let n := (edges.filter fun e => x e = 1).card
    eval x (ordinaryFactor edges) = 1 + (n : ZMod 2) + (n.choose 2 : ZMod 2) := by
  let S := edges.filter (fun e => x e = 1)
  have hsum : ∑ p ∈ edges.powersetCard 2, ∏ e ∈ p, x e =
      ((S.powersetCard 2).card : ZMod 2) := by
    have hfilter : (edges.powersetCard 2).filter (· ⊆ S) = S.powersetCard 2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      have hs : S ⊆ edges := Finset.filter_subset ..
      exact ⟨fun ⟨⟨_, hc⟩, hp⟩ => ⟨hp, hc⟩, fun ⟨hp, hc⟩ => ⟨⟨hp.trans hs, hc⟩, hp⟩⟩
    calc
      (∑ p ∈ edges.powersetCard 2, ∏ e ∈ p, x e) =
          ∑ p ∈ edges.powersetCard 2, if p ⊆ S then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : p ⊆ S
        · rw [if_pos h]
          exact Finset.prod_eq_one fun e he => (Finset.mem_filter.mp (h he)).2
        · rw [if_neg h]
          obtain ⟨e, he, heS⟩ := Finset.not_subset.mp h
          apply Finset.prod_eq_zero he
          rcases bit_eq_zero_or_one (x e) with h₀ | h₁
          · exact h₀
          · exact (heS (Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hp).1 he, h₁⟩)).elim
      _ = _ := by simp only [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp
  simp only [ordinaryFactor, map_add, map_one, map_sum, map_prod, eval_X]
  rw [sum_bits_eq_card edges x, hsum, Finset.card_powersetCard]

theorem ordinaryFactor_selected_degree {E : Type*} [DecidableEq E] (edges : Finset E)
    (x : E → ZMod 2) (hx : eval x (ordinaryFactor edges) = 1) :
    let n := (edges.filter fun e => x e = 1).card
    n = 0 ∨ 3 ≤ n := by
  let n := (edges.filter fun e => x e = 1).card
  have h := ordinaryFactor_eval edges x
  change eval x (ordinaryFactor edges) = 1 + (n : ZMod 2) + (n.choose 2 : ZMod 2) at h
  rw [hx] at h
  have h₁ : n ≠ 1 := by
    intro hn
    rw [hn] at h
    exact (by decide : ¬ ((1 : ZMod 2) = 1 + ((1 : ℕ) : ZMod 2) +
      (((1 : ℕ).choose 2 : ℕ) : ZMod 2))) h
  have h₂ : n ≠ 2 := by
    intro hn
    rw [hn] at h
    exact (by decide : ¬ ((1 : ZMod 2) = 1 + ((2 : ℕ) : ZMod 2) +
      (((2 : ℕ).choose 2 : ℕ) : ZMod 2))) h
  change n = 0 ∨ 3 ≤ n
  omega

theorem degree_budget_lt {a b m r : ℕ} (hab : a ≤ b) (hr : r ≤ 3)
    (htie : a = b → r ≤ 1) (hb : 2 * b ≤ m + r) (ha : 0 < a) :
    2 * (a - 1) + (m + r - 2 * b) < m := by
  by_cases h : a = b
  · have := htie h
    omega
  · omega

private theorem factor_eq_one {I : Type*} {s : Finset I} {f : I → ZMod 2}
    (hp : ∏ i ∈ s, f i = 1) {i : I} (hi : i ∈ s) : f i = 1 := by
  rcases bit_eq_zero_or_one (f i) with h | h
  · exact ((by decide : (0 : ZMod 2) ≠ 1) ((Finset.prod_eq_zero hi h).symm.trans hp)).elim
  · exact h

/-- Abstract edge-selection step of §6.8. The index type `A` excludes the
free vertex. The candidate sets on the other side contain at most three
edges, and the remaining edges there are in `excluded`. -/
theorem exists_admissible_edge_selection {A B E : Type*} [Fintype A] [Fintype B]
    [Fintype E] [DecidableEq E] (incident : A → Finset E)
    (candidates : B → Finset E) (excluded : Finset E)
    (hsize : ∀ b, (candidates b).card ≤ 3)
    (hbudget : 2 * Fintype.card A + Fintype.card B + excluded.card < Fintype.card E) :
    ∃ x : E → ZMod 2, x ≠ 0 ∧
      (∀ a, let d := ((incident a).filter fun e => x e = 1).card; d = 0 ∨ 3 ≤ d) ∧
      (∀ b, let d := ((candidates b).filter fun e => x e = 1).card; d = 0 ∨ d = 2) ∧
      (∀ e ∈ excluded, x e = 0) := by
  classical
  let fB (b : B) : MvPolynomial E (ZMod 2) := 1 + ∑ e ∈ candidates b, X e
  let fE (e : E) : MvPolynomial E (ZMod 2) := 1 + X e
  let f := (∏ a, ordinaryFactor (incident a)) * (∏ b, fB b) * ∏ e ∈ excluded, fE e
  have hdA : (∏ a, ordinaryFactor (incident a)).totalDegree ≤ 2 * Fintype.card A := by
    refine (totalDegree_finset_prod _ _).trans ?_
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset A))
      (fun a _ => ordinaryFactor_degree (incident a))
  have hdB : (∏ b, fB b).totalDegree ≤ Fintype.card B := by
    refine (totalDegree_finset_prod _ _).trans ?_
    have hb (b : B) : (fB b).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_finset_sum _ _).trans (Finset.sup_le (fun _ _ => by simp [totalDegree_X]))
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => hb b)
  have hdE : (∏ e ∈ excluded, fE e).totalDegree ≤ excluded.card := by
    refine (totalDegree_finset_prod _ _).trans ?_
    have he (e : E) : (fE e).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp [totalDegree_X])
    simpa using Finset.sum_le_sum (s := excluded) (fun e _ => he e)
  have hf : f.totalDegree < Fintype.card E := by
    dsimp [f]
    exact ((totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add hdA hdB)) hdE)).trans_lt hbudget
  have hzA (a : A) : constantCoeff (ordinaryFactor (incident a)) = 1 := by
    rw [← eval_zero, ordinaryFactor_eval]
    simp
  have hz : eval 0 f = 1 := by simp [f, fB, fE, hzA]
  obtain ⟨x, hx, heval⟩ := exists_nonzero_indicator_eval f hf hz
  simp only [f, map_mul, map_prod] at heval
  have hparts : ∀ (u v w : ZMod 2), u * v * w = 1 → u = 1 ∧ v = 1 ∧ w = 1 := by decide
  obtain ⟨hA, hB, hE⟩ := hparts _ _ _ heval
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro a
    exact ordinaryFactor_selected_degree _ _ (factor_eq_one hA (Finset.mem_univ a))
  · intro b
    have hb := factor_eq_one hB (Finset.mem_univ b)
    simp only [fB, map_add, map_one, map_sum, eval_X, add_eq_left, sum_bits_eq_card] at hb
    let d := ((candidates b).filter fun e => x e = 1).card
    change d = 0 ∨ d = 2
    have hle : d ≤ 3 := (Finset.card_filter_le ..).trans (hsize b)
    have hdvd : 2 ∣ d := (CharP.cast_eq_zero_iff (ZMod 2) 2 d).mp hb
    omega
  · intro e he
    have h := factor_eq_one hE he
    simpa only [fE, map_add, map_one, eval_X, add_eq_left] using h

/-- Exact arithmetic bound of §6.6, after the two independent interval
avoidance inequalities have been established for the graph. -/
theorem ear_uncovered_bound {P Q a b h r : ℕ}
    (hr : r ≤ h) (ha : a ≤ P + 1)
    (hshort : a + b + r < Q) (hlong : P + 1 - a + b + (h - r) < P) :
    P + 4 * b + 7 ≤ (P + 1 - 2 * h) + 2 * Q := by
  omega

/-- Section 6.6 once the graph supplies the two intervals of lifted cycles. -/
theorem ear_bound_of_lifted_intervals {V : Type*} {G : SimpleGraph V} {i j a b h r : ℕ}
    (hG : ¬ HasPowerCycle G) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hr : r ≤ h) (ha : a ≤ 2 ^ i + 1)
    (hshort₀ : a + b ≤ 2 ^ j) (hlong₀ : 2 ^ i + 1 - a + b ≤ 2 ^ i)
    (hshort : ∀ d ≤ r, HasCycleLength G (a + b + d))
    (hlong : ∀ d ≤ h - r, HasCycleLength G (2 ^ i + 1 - a + b + d)) :
    2 ^ i + 4 * b + 7 ≤ (2 ^ i + 1 - 2 * h) + 2 * 2 ^ j := by
  apply ear_uncovered_bound hr ha
  · by_contra! h
    have hc := hshort (2 ^ j - (a + b)) (by omega)
    have he : a + b + (2 ^ j - (a + b)) = 2 ^ j := by omega
    exact hG ⟨j, hj, he ▸ hc⟩
  · by_contra! h
    let l := 2 ^ i + 1 - a + b
    have hl : l ≤ 2 ^ i := hlong₀
    have hc := hlong (2 ^ i - l) (by dsimp [l]; omega)
    change HasCycleLength G (l + (2 ^ i - l)) at hc
    have he : l + (2 ^ i - l) = 2 ^ i := by omega
    exact hG ⟨i, hi, he ▸ hc⟩

/-- The two-step version of §6.6 once both cycle progressions are available. -/
theorem two_step_ear_bound_of_lifted_intervals {V : Type*} {G : SimpleGraph V}
    {i j a b s lost r : ℕ} (hG : ¬ HasPowerCycle G) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hlostBound : lost ≤ b + 1)
    (ha : a ≤ 2 ^ i + 2) (hab : b < a) (hpar : a % 2 = b % 2)
    (hshort₀ : a + b ≤ 2 ^ j)
    (hshort : ∀ d ≤ r, HasCycleLength G (a + b + 2 * d))
    (hlong : ∀ d ≤ s - lost - r, HasCycleLength G (2 ^ i + 2 - a + b + 2 * d)) :
    2 * s + 2 * b + 6 - 2 * lost ≤ 2 ^ j ∧ 2 * s + 4 ≤ 2 ^ j := by
  have heven (k : ℕ) (hk : 2 ≤ k) : (2 ^ k : ℕ) % 2 = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    omega
  have hp := heven i hi
  have hq := heven j hj
  let l := 2 ^ i + 2 - a + b
  have hl : l ≤ 2 ^ i := by dsimp [l]; omega
  have hle : l % 2 = 0 := by dsimp [l]; omega
  have h₁ : a + b + 2 * r + 2 ≤ 2 ^ j := by
    by_contra! h
    let d := (2 ^ j - (a + b)) / 2
    have hc := hshort d (by dsimp [d]; omega)
    have he : a + b + 2 * d = 2 ^ j := by dsimp [d]; omega
    exact hG ⟨j, hj, he ▸ hc⟩
  have h₂ : l + 2 * (s - lost - r) + 2 ≤ 2 ^ i := by
    by_contra! h
    let d := (2 ^ i - l) / 2
    have hc := hlong d (by dsimp [d]; omega)
    have he : l + 2 * d = 2 ^ i := by dsimp [d]; omega
    exact hG ⟨i, hi, he ▸ hc⟩
  dsimp [l] at h₂
  omega

/-- The length set in §6.2 has no gaps as soon as a unit increment is available. -/
theorem exists_one_two_increments {b c d : ℕ} (hb : 0 < b) (hd : d ≤ b + 2 * c) :
    ∃ i ≤ b, ∃ j ≤ c, d = i + 2 * j := by
  let j := min c (d / 2)
  have hj : j ≤ c := min_le_left ..
  have hnonneg : 2 * j ≤ d := by
    have h := min_le_right c (d / 2)
    change j ≤ d / 2 at h
    omega
  refine ⟨d - 2 * j, ?_, j, hj, by omega⟩
  rcases le_total c (d / 2) with h | h
  · rw [show j = c from min_eq_left h]
    omega
  · rw [show j = d / 2 from min_eq_right h]
    omega

/-- Adding either endpoint of the next component preserves a consecutive interval in §6.12. -/
theorem interval_add_endpoints {L U a b : ℕ}
    (hgap : L + b ≤ U + a + 1) :
    Set.Icc (L + a) (U + b) ⊆ Set.Icc (L + a) (U + a) ∪ Set.Icc (L + b) (U + b) := by
  intro n hn
  obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hn
  by_cases h : n ≤ U + a
  · exact Or.inl ⟨hl, h⟩
  · exact Or.inr ⟨by omega, hu⟩

/-- The filled interval of §6.12 forces the total excess above twice the shortest lengths to be small. -/
theorem cyclic_blocks_excess_lt {L U C : ℕ} (hC : 0 < C) (hL : 3 ≤ L + C)
    (havoid : ∀ k ≥ 2, 2 ^ k ∉ Set.Icc (L + C) (U - C)) : U - 2 * L < 3 * C := by
  by_contra! hexcess
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow_two_in_interval hL (show 2 * (L + C) - 2 ≤ U - C by omega)
  exact havoid k hk ⟨hlo, hhi⟩

/-- The last step of §6.7: a graph with no induced three-vertex path is a union of cliques. -/
theorem connectedComponent_isClique_of_no_induced_three_path {V : Type*} {G : SimpleGraph V}
    (h : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c)
    (C : G.ConnectedComponent) : G.IsClique C.supp := by
  have reachable_adj_or_eq {a c : V} (p : G.Walk a c) : a = c ∨ G.Adj a c := by
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c hab p ih =>
      rcases ih with rfl | hbc
      · exact Or.inr hab
      by_cases hac : a = c
      · exact Or.inl hac
      · exact Or.inr (h hab hbc hac)
  intro a ha c hc hne
  have ha' := (ConnectedComponent.mem_supp_iff C a).mp ha
  have hc' := (ConnectedComponent.mem_supp_iff C c).mp hc
  have he : G.connectedComponentMk a = G.connectedComponentMk c := ha'.trans hc'.symm
  obtain ⟨p⟩ := ConnectedComponent.exact he
  exact (reachable_adj_or_eq p).resolve_left hne

/-- The fixed dyadic scale in §6.5. Once the uncontracted interval lies
strictly between consecutive powers, the partial-contraction interval
can contain only the lower power. The right-hand side counts how many
of the visited triangles must be contracted. -/
theorem partial_contraction_hits_power_iff {l h j k : ℕ}
    (hk : 2 ≤ k) (hj : j ≤ h) (hhl : h ≤ l)
    (hlo : 2 ^ k < l + h) (hhi : l + 2 * h < 2 * 2 ^ k) :
    (∃ e ≥ 2, l + h - j ≤ 2 ^ e ∧ 2 ^ e ≤ l + 2 * h - 2 * j) ↔
      l + h - 2 ^ k ≤ j ∧ j ≤ (l + 2 * h - 2 ^ k) / 2 := by
  constructor
  · rintro ⟨e, _, h₁, h₂⟩
    have he : e = k := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hsmall | hbig
      · have hpow : 2 ^ (e + 1) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        omega
      · have hpow : 2 ^ (k + 1) ≤ 2 ^ e :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        omega
    subst e
    omega
  · intro hj'
    exact ⟨k, hk, by omega, by omega⟩

/-- For a single contracted triangle in §6.5, the uncontracted interval starts one above the power. -/
theorem lower_length_of_single_contraction {l h k : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hhl : h ≤ l) (hlo : 2 ^ k < l + h) (hhi : l + 2 * h < 2 * 2 ^ k)
    (hit : ∃ e ≥ 2, l + h - 1 ≤ 2 ^ e ∧ 2 ^ e ≤ l + 2 * h - 2) :
    l + h = 2 ^ k + 1 := by
  have h := (partial_contraction_hits_power_iff hk hh hhl hlo hhi).mp (by simpa using hit)
  omega

end Erdos64.ShortCycleReductions

import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Nat.Even

namespace Erdos64

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def HasCycleLength (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = n

def HasPowerCycle (G : SimpleGraph V) : Prop :=
  ∃ k ≥ 2, HasCycleLength G (2 ^ k)

/-- Hypothesis (H) from Section 1. Edge inclusion does not depend on the
orientation or the choice of starting vertex of the covering cycle. -/
def HalfGirthPathCovered (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v⦄ (p : G.Walk u v), p.IsPath → p.length = G.girth / 2 →
    ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ c.length = G.girth ∧ p.edgeSet ⊆ c.edgeSet

/-- Distinct paths with the same endpoints cannot have total length below the
girth. This is the short-arc uniqueness argument of Lemma 1.1. -/
theorem eq_of_isPath_of_length_add_lt_girth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hshort : p.length + q.length < G.girth) : p = q := by
  classical
  let es := p.edges.toFinset ∪ q.edges.toFinset
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (es : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro x y h
    have hmem : s(x, y) ∈ es := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    simp only [es, Finset.mem_union, List.mem_toFinset] at hmem
    exact hmem.elim (fun he => p.edges_subset_edgeSet he) (fun he => q.edges_subset_edgeSet he)
  have hH : H.IsAcyclic := by
    intro x w hw
    have hsub : w.edges.toFinset ⊆ es := by
      intro e he
      have hh := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
      change e ∈ (SimpleGraph.fromEdgeSet (es : Set (Sym2 V))).edgeSet at hh
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hh
      exact hh.1
    have hcard : w.length ≤ p.length + q.length := calc
      w.length = w.edges.toFinset.card := by
        rw [List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges]
      _ ≤ es.card := Finset.card_le_card hsub
      _ ≤ p.edges.toFinset.card + q.edges.toFinset.card := Finset.card_union_le _ _
      _ ≤ p.length + q.length := by
        simpa only [Walk.length_edges] using
          Nat.add_le_add (List.toFinset_card_le p.edges) (List.toFinset_card_le q.edges)
    have hwG := hw.transfer (fun e he => SimpleGraph.edgeSet_mono hHG (w.edges_subset_edgeSet he))
    have hmin := girth_le_length hwG
    rw [Walk.length_transfer] at hmin
    omega
  have hin : ∀ e ∈ G.edgeSet, e ∈ es → e ∈ H.edgeSet := by
    intro e he hes
    change e ∈ (SimpleGraph.fromEdgeSet (es : Set (Sym2 V))).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hes, SimpleGraph.not_isDiag_of_mem_edgeSet _ he⟩
  have hpe : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he =>
    hin e (p.edges_subset_edgeSet he) (by simp [es, he])
  have hqe : ∀ e ∈ q.edges, e ∈ H.edgeSet := fun e he =>
    hin e (q.edges_subset_edgeSet he) (by simp [es, he])
  have heq := hH.path_unique ⟨p.transfer H hpe, hp.transfer hpe⟩
    ⟨q.transfer H hqe, hq.transfer hqe⟩
  have hw := congrArg (fun w : H.Path u v => w.val.transfer G fun e he =>
    SimpleGraph.edgeSet_mono hHG (w.val.edges_subset_edgeSet he)) heq
  change (p.transfer H hpe).transfer G _ = (q.transfer H hqe).transfer G _ at hw
  simpa only [Walk.transfer_transfer, Walk.transfer_self] using hw

/-- A path shorter than half the girth is the unique shortest path. -/
theorem dist_eq_length_of_twice_length_lt_girth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hs : 2 * p.length < G.girth) : G.dist u v = p.length := by
  obtain ⟨q, hq, hdist⟩ := p.reachable.exists_path_of_dist
  have hle := SimpleGraph.dist_le p
  have heq := eq_of_isPath_of_length_add_lt_girth hp hq (by omega)
  simpa [← heq] using hdist.symm

/-- Even at exactly half the girth, such an arc is a shortest path. -/
theorem dist_eq_length_of_twice_length_le_girth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hs : 2 * p.length ≤ G.girth) : G.dist u v = p.length := by
  obtain ⟨q, hq, hdist⟩ := p.reachable.exists_path_of_dist
  refine (SimpleGraph.dist_le p).antisymm ?_
  by_contra! h
  have heq := eq_of_isPath_of_length_add_lt_girth hp hq (by omega)
  rw [← heq] at hdist
  omega

/-- An interval starting at `L ≥ 3` and ending at or above `2 * L - 2`
contains a power of two of exponent at least two. -/
theorem exists_pow_two_in_interval {L U : ℕ} (hL : 3 ≤ L) (hU : 2 * L - 2 ≤ U) :
    ∃ k ≥ 2, L ≤ 2 ^ k ∧ 2 ^ k ≤ U := by
  let k := Nat.clog 2 L
  have hlo : L ≤ 2 ^ k := Nat.le_pow_clog (by decide) L
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by simpa using hL)
  have hp : 2 ^ (k - 1) < L := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have he : k = (k - 1) + 1 := by omega
  have hu : 2 ^ k ≤ U := by
    calc
      2 ^ k = 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [he]
        rw [pow_succ]
      _ ≤ U := by omega
  exact ⟨k, hk, hlo, hu⟩

/-- The final even-girth implication in Theorem 1. -/
theorem hasPowerCycle_of_even_cycle_interval (hG : ¬ G.IsAcyclic)
    (h : ∀ n, G.girth ≤ n → n ≤ 2 * G.girth - 2 → Even n → HasCycleLength G n) :
    HasPowerCycle G := by
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow_two_in_interval (three_le_girth hG) le_rfl
  refine ⟨k, hk, h _ hlo hhi ?_⟩
  exact (Nat.even_pow' (by omega : k ≠ 0)).2 (by decide)

/-- The two-exit argument of Lemma 1.2, for the bipartite incidence relation. -/
theorem exists_independent_pairs {A B : Type*} {R : A → B → Prop}
    {a₀ a₁ : A} {b₀ b₁ : B} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (hleft : ∀ a, ∃ b, R a b) (hright : ∀ b, ∃ a, R a b) :
    ∃ a a' b b', R a b ∧ R a' b' ∧ a ≠ a' ∧ b ≠ b' := by
  classical
  obtain ⟨b, hab⟩ := hleft a₀
  obtain ⟨b', ha'b'⟩ := hleft a₁
  by_cases h : b = b'
  · subst b'
    obtain ⟨d, hd⟩ : ∃ d, d ≠ b := by
      by_cases h₀ : b₀ = b
      · exact ⟨b₁, fun h₁ => hb (h₀.trans h₁.symm)⟩
      · exact ⟨b₀, h₀⟩
    obtain ⟨a, had⟩ := hright d
    by_cases h₀ : a₀ = a
    · exact ⟨a₁, a, b, d, ha'b', had, h₀ ▸ ha.symm, hd.symm⟩
    · exact ⟨a₀, a, b, d, hab, had, h₀, hd.symm⟩
  · exact ⟨a₀, a₁, b, b', hab, ha'b', ha, h⟩

/-- Complementary arcs with no shared edges or internal vertices give
the cycle length in Lemma 1.1. The two tails contain different endpoints. -/
theorem hasCycleLength_append_complements {u v : V} {p : G.Walk u v} {q : G.Walk v u}
    {g t : ℕ} (hp : p.length + t = g) (hq : q.length + t = g)
    (hpos : 0 < p.length) (hpp : p.IsPath) (hqp : q.IsPath)
    (he : p.edges.Disjoint q.edges) (hv : p.support.tail.Disjoint q.support.tail) :
    HasCycleLength G (2 * g - 2 * t) := by
  refine ⟨u, p.append q, ?_, ?_⟩
  · rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append, Walk.tail_support_append,
      List.nodup_append, List.nodup_append]
    refine ⟨⟨hpp.isTrail.edges_nodup, hqp.isTrail.edges_nodup, List.disjoint_iff_ne.mp he⟩, ?_,
      hpp.support_nodup.tail, hqp.support_nodup.tail, List.disjoint_iff_ne.mp hv⟩
    intro h
    have hlen := congrArg Walk.length h
    simp only [Walk.length_append, Walk.length_nil] at hlen
    omega
  · rw [Walk.length_append]
    omega

/-- The interval covered by the five-cycle turn spectrum when there are at
least two B turns. Here `d` is the excess over the shortest expansion. -/
theorem pentagon_turn_interval {a b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 3 * a + b) :
    ∃ i ≤ a, ∃ j ≤ b, d = 3 * i + j := by
  refine ⟨min a (d / 3), min_le_left .., d - 3 * min a (d / 3), ?_, ?_⟩
  · rcases le_total a (d / 3) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  · have h := min_le_right a (d / 3)
    omega

/-- The even interval covered by the six-cycle turn spectrum. -/
theorem hexagon_turn_interval {a b d : ℕ} (hb : 1 ≤ b) (he : Even d)
    (hd : d ≤ 4 * a + 2 * b) : ∃ i ≤ a, ∃ j ≤ b, d = 4 * i + 2 * j := by
  obtain ⟨x, hx⟩ := he
  let i := min a (x / 2)
  have hil : i ≤ x / 2 := min_le_right ..
  refine ⟨i, min_le_left .., x - 2 * i, ?_, by omega⟩
  dsimp [i]
  rcases le_total a (x / 2) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- The long-return arithmetic in Section 3.1. The hypotheses on the turn
counts are the bounds obtained from alternating turns in the quotient. -/
theorem hexagon_long_return {a b c : ℕ} (hb : 2 ≤ b) (hbe : Even b)
    (hk : 12 ≤ a + b + c) (ht : 3 * (b + 2 * c) ≤ 2 * (a + b + c)) :
    ∃ k ≥ 2, ∃ i ≤ a, ∃ j ≤ b, 2 ^ k = 2 * a + 3 * b + 4 * c + 4 * i + 2 * j := by
  let L := 2 * a + 3 * b + 4 * c
  obtain ⟨k, hk', hlo, hhi⟩ :=
    exists_pow_two_in_interval (L := L) (U := L + 4 * a + 2 * b)
      (by dsimp [L]; omega) (by dsimp [L]; omega)
  obtain ⟨b', hb'⟩ := hbe
  obtain ⟨t, ht'⟩ : Even (2 ^ k : ℕ) := (Nat.even_pow' (by omega : k ≠ 0)).2 (by decide)
  have he : Even (2 ^ k - L) := by
    refine ⟨t - (a + 3 * b' + 2 * c), ?_⟩
    dsimp [L] at *
    omega
  obtain ⟨i, hi, j, hj, h⟩ :=
    hexagon_turn_interval (a := a) (b := b) (by omega) he (by omega)
  exact ⟨k, hk', i, hi, j, hj, by dsimp [L] at *; omega⟩

/-- The short-return table in Section 3.1, in rows `(k,b,c,exponent)`. -/
def hexagonShortReturns : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 2, 0, 3), (4, 2, 0, 4), (4, 2, 1, 4), (5, 2, 0, 4), (5, 2, 1, 4),
   (6, 2, 0, 4), (6, 2, 1, 4), (6, 4, 0, 4), (7, 4, 0, 5), (8, 4, 0, 5),
   (8, 4, 1, 5), (9, 4, 0, 5), (9, 4, 1, 5), (10, 4, 0, 5), (10, 4, 1, 5),
   (10, 6, 0, 5), (11, 6, 0, 5)]

private theorem hexagonShortReturns_check :
    hexagonShortReturns.all (fun (k, b, c, e) =>
      (List.range (k - b - c + 1)).any fun i =>
        (List.range (b + 1)).any fun j => 2 * k + b + 2 * c + 4 * i + 2 * j == 2 ^ e) =
      true := by decide +kernel

theorem hexagon_short_return {k b c e : ℕ} (h : (k, b, c, e) ∈ hexagonShortReturns) :
    ∃ i ≤ k - b - c, ∃ j ≤ b, 2 * k + b + 2 * c + 4 * i + 2 * j = 2 ^ e := by
  have ht := List.all_eq_true.mp hexagonShortReturns_check (k, b, c, e) h
  obtain ⟨i, hi, ht⟩ := List.any_eq_true.mp ht
  obtain ⟨j, hj, ht⟩ := List.any_eq_true.mp ht
  exact ⟨i, Nat.lt_succ_iff.mp (List.mem_range.mp hi),
    j, Nat.lt_succ_iff.mp (List.mem_range.mp hj), beq_iff_eq.mp ht⟩

private theorem pow_two_mod_seven (k : ℕ) :
    (2 ^ k : ℕ) % 7 = 1 ∨ (2 ^ k : ℕ) % 7 = 2 ∨ (2 ^ k : ℕ) % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- The AAB long-return interval from Section 2. The three values for
`(u,v)` are the two pentagon turns and the same-port turn. -/
theorem pentagon_long_return_interval {h e d u v : ℕ} (hh : 2 ≤ h)
    (he : e ≤ 2) (hd : d ≤ 1) (hde : e = 0 → d = 0)
    (hclose : (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 4) ∨ (u = 1 ∧ v = 1)) :
    ∃ k ≥ 2, 7 * h + 2 * e + d + u ≤ 2 ^ k ∧
      2 ^ k ≤ 14 * h + 5 * e - d + v := by
  let L := 7 * h + 2 * e + d + u
  let U := 14 * h + 5 * e - d + v
  let k := Nat.clog 2 L
  have hlo : L ≤ 2 ^ k := Nat.le_pow_clog (by decide) L
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by dsimp [L]; omega)
  have hp : 2 ^ (k - 1) < L := Nat.pow_pred_clog_lt_self (by decide) (by dsimp [L]; omega)
  have hsucc : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  refine ⟨k, hk, hlo, ?_⟩
  by_contra! hU
  change U < 2 ^ k at hU
  rw [hsucc] at hU
  have hmod := pow_two_mod_seven (k - 1)
  dsimp [L] at hp
  dsimp [U] at hU
  have offsets : 2 ^ (k - 1) = 7 * h + 5 ∨ 2 ^ (k - 1) = 7 * h + 3 ∨
      2 ^ (k - 1) = 7 * h + 7 := by omega
  rcases offsets with hq | hq | hq <;>
    rw [hq, Nat.add_mod, Nat.mul_mod_right] at hmod <;> simp at hmod

end Erdos64

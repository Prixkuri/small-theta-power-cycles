import Erdos64.ProjectedEvenInterval
import Erdos64.SpectralGrowth
import Erdos64.GraphReduction

namespace Erdos64.HighEvenGirth

open SimpleGraph Erdos64.Nonbacktracking Erdos64.SpectralGrowth

variable {V W X : Type*} [Fintype V] [DecidableEq V] {Z : SimpleGraph V} [DecidableRel Z.Adj]
  [Fintype W] [DecidableEq W] {J : SimpleGraph W} {G : SimpleGraph X}

set_option exponentiation.threshold 512 in
/-- The graph-theoretic interface for all three reductions. The actual dart
transition matrix and every collision estimate are constructed internally. -/
theorem powerCycle_of_reduced_core (φ : Z →g J) (hi : ∀ v, Set.InjOn φ (Z.neighborSet v))
    (hd : ∀ v, Z.degree v = 2 ∨ Z.degree v = 3)
    (hc : 40002 * Fintype.card V ≤ 99999 * (trivalent Z).card ∨
      (2 * Fintype.card V ≤ 5 * (trivalent Z).card ∧
       3 * (trivalent Z).card ≤ 25 * (directDarts Z).card))
    {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hlo : 2*(n:ℝ)/5 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 15*n)
    (hg : ⌈200000 * Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ J.girth)
    {scale : ℕ} (hs : scale = 1 ∨ scale = 2)
    (lift : ∀ t, HasCycleLength J t → HasCycleLength G (scale*t)) : HasPowerCycle G := by
  classical
  have hn₄ := (size_bounds hn hlo).1
  letI : Nonempty V := Fintype.card_pos_iff.mp (by clear hn; omega)
  let x := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨y,hy⟩ := (Z.degree_pos_iff_exists_adj x).mp (by rcases hd x with h|h <;> rw [h] <;> decide)
  letI : Nonempty Z.Dart := ⟨⟨(x,y),hy⟩⟩
  have hρ := theoremFour_growth Z hd hc
  have hl : 1 ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    rw [← Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
      exact_mod_cast (show 2 ≤ Fintype.card V by clear hn; omega))
  apply hasPowerCycle_of_projected_even_interval (x := 160000 * Real.logb 2 (Fintype.card V))
    (by linarith only [hl]) hs _ lift
  intro t ht hu he
  exact projected_even_interval φ hi hd hρ hn hlo hhi hg he ht (by linarith only [hu])

set_option exponentiation.threshold 512 in
/-- First weighted branch. Once the light edges are removed, the remaining
core is obtained by splitting and peeling the given graph. -/
theorem powerCycle_of_few_light_edges (F J : SimpleGraph W) [DecidableRel F.Adj]
    (hmin : ∀ v, 3 ≤ F.degree v) (hj : J ≤ F) (w : ℕ)
    (hremoved : Nat.card J.edgeSet+w = Nat.card F.edgeSet) (hfew : 8*w < Nat.card F.edgeSet)
    {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hlo : n ≤ 2 * Nat.card F.edgeSet) (hhi : Nat.card F.edgeSet ≤ 3*n)
    (hg : ⌈200000 * Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ J.girth)
    (lift : ∀ t, HasCycleLength J t → HasCycleLength G (2*t)) : HasPowerCycle G := by
  classical
  obtain ⟨C,_,⟨φ,hφ⟩,hmax,hN,ha⟩ := exists_heavy_split_core F J hmin hj w hremoved hfew
  letI : Finite C.Vertex := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  have cd (v : C.Vertex) : Nat.card (C.graph.neighborSet v) = C.graph.degree v :=
    Nat.card_eq_fintype_card.trans (C.graph.card_neighborSet_eq_degree v)
  have hd (v : C.Vertex) : C.graph.degree v = 2 ∨ C.graph.degree v = 3 := by
    have lo := C.minDegree v
    have hi := hmax v
    rw [cd] at lo hi
    clear hn
    omega
  have htri : Nat.card {v : C.Vertex // Nat.card (C.graph.neighborSet v) = 3} =
      (trivalent C.graph).card := by
    simp only [cd, Nat.card_eq_fintype_card, Fintype.card_subtype, trivalent]
  rw [htri] at ha
  rw [Nat.card_eq_fintype_card] at hN
  have hc : (trivalent C.graph).card ≤ Fintype.card C.Vertex := Finset.card_le_univ _
  apply powerCycle_of_reduced_core φ hφ hd (Or.inl (by clear hn; omega)) hn _ (by clear hn; omega)
    hg (Or.inr rfl) lift
  have hsize : 2*n ≤ 5*Fintype.card C.Vertex := by clear hn; omega
  apply (div_le_iff₀ (by norm_num)).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm 5] using hsize : 2*n ≤ Fintype.card C.Vertex * 5)

end Erdos64.HighEvenGirth

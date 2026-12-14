import Erdos64.Subdivision
import Erdos64.SpectralGrowth

namespace Erdos64.HighEvenGirth

open SimpleGraph SpectralGrowth

variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
  {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph X} [DecidableRel K.Adj]

private noncomputable def colouredDart (φ : K →g G) (d : K.Dart × Fin 3) : (splitGraph G).Dart :=
  let h := φ.map_adj d.1.adj
  ⟨(⟨φ d.1.fst,splitSlot h d.2⟩,⟨φ d.1.snd,splitSlot h.symm d.2⟩), ⟨h,d.2,rfl,rfl⟩⟩

omit [Fintype X] [DecidableEq V] [DecidableEq X] [DecidableRel K.Adj] in
private theorem colouredDart_injective (φ : K →g G) (hφ : Function.Injective φ) :
    Function.Injective (colouredDart φ) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ he
  obtain rfl : a = b := Dart.ext _ _ (Prod.ext
    (hφ (congrArg (fun z : (splitGraph G).Dart => z.fst.1) he))
    (hφ (congrArg (fun z : (splitGraph G).Dart => z.snd.1) he)))
  have hs := congrArg (fun z : (splitGraph G).Dart => z.fst) he
  have h : splitSlot (φ.map_adj a.adj) k = splitSlot (φ.map_adj a.adj) l :=
    eq_of_heq (Sigma.mk.inj hs).2
  rw [splitSlot_injective _ h]

omit [DecidableEq V] [DecidableEq X] in
/-- Each retained edge with both ends of degree at least three gives six
distinct oriented edges directly joining trivalent vertices in the split. -/
theorem directDarts_ge_six_of_embedding (φ : K →g G) (hφ : Function.Injective φ)
    (hd : ∀ d : K.Dart, 3 ≤ G.degree (φ d.fst)) :
    6 * K.edgeFinset.card ≤ (by classical exact (directDarts (splitGraph G)).card) := by
  classical
  let f : K.Dart × Fin 3 → ↥(directDarts (splitGraph G)) := fun q => ⟨colouredDart φ q, by
    simp only [directDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact split_neighbor_card_of_three_le _ (hd q.1)
    · rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact split_neighbor_card_of_three_le _ (hd q.1.symm)⟩
  have h := Fintype.card_le_of_injective f (fun _ _ he =>
    colouredDart_injective φ hφ (congrArg Subtype.val he))
  rw [Fintype.card_prod, Fintype.card_fin, K.dart_card_eq_twice_card_edges, Fintype.card_coe] at h
  omega

omit [DecidableEq V] in
theorem subdivision_degree_two_count (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G) :
    (by classical exact (Finset.univ.filter (fun v => (subdivision G H).degree v = 2)).card) =
      (Finset.univ.filter (fun v => G.degree v = 2)).card + H.edgeFinset.card := by
  classical
  have h₀ (x : V) : (subdivision G H).degree (.inl x) = G.degree x := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using subdivision_old_degree G H hHG x
  have h₁ (e : H.edgeSet) : (subdivision G H).degree (.inr e) = 2 := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using subdivision_new_degree G H e
  simp only [Finset.card_filter, Fintype.sum_sum_type, h₀, h₁, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id, edgeFinset, Set.toFinset_card]

/-- The vertex and trivalent counts used in both weighted branches, on the
actual split of the marked subdivision. -/
theorem subdivision_split_counts (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hmin : ∀ x, 2 ≤ G.degree x) :
    let Q := subdivision G H
    let b := (Finset.univ.filter (fun v => G.degree v = 2)).card + H.edgeFinset.card
    let m := G.edgeFinset.card + H.edgeFinset.card
    (by classical exact Fintype.card (SplitVertex Q)) = 2*m+b ∧
      (by classical exact (trivalent (splitGraph Q)).card) + 2*b = 2*m := by
  classical
  dsimp only
  let Q := subdivision G H
  have hQ (v) : 2 ≤ Q.degree v := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    rcases v with x|e
    · rw [subdivision_old_degree G H hHG, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      exact hmin x
    · rw [subdivision_new_degree G H]
  have he : Q.edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
    simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using
      subdivision_card_edges G H hHG
  have hb : (Finset.univ.filter fun v => Q.degree v = 2).card =
      (Finset.univ.filter (fun v => G.degree v = 2)).card + H.edgeFinset.card :=
    subdivision_degree_two_count H hHG
  have htr (a : SplitVertex Q) : (splitGraph Q).degree a = min 3 (Q.degree a.1) := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, split_neighbor_card]
  refine ⟨(card_split_vertices hQ).trans (by rw [he,hb]), ?_⟩
  change (trivalent (splitGraph Q)).card + _ = _
  simpa only [trivalent, htr, he, hb] using split_degree_three_count hQ

end Erdos64.HighEvenGirth

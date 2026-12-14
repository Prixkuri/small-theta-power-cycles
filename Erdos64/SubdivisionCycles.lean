import Erdos64.Subdivision
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (H : SimpleGraph V)

noncomputable def subdivisionWeight {x y : V} (p : G.Walk x y) : ℕ := by
  classical
  exact (p.edges.map fun e => if e ∈ H.edgeSet then 2 else 1).sum

private noncomputable def expandMarked {x y : V} (p : G.Walk x y) :
    (subdivision G H).Walk (.inl x) (.inl y) := by
  classical
  match p with
  | .nil => exact .nil
  | @Walk.cons _ _ a b _ hab q =>
    by_cases hm : H.Adj a b
    · let e : H.edgeSet := ⟨s(a,b),hm⟩
      exact .cons (v := .inr e) (Sym2.mem_mk_left _ _)
        (.cons (Sym2.mem_mk_right _ _) (expandMarked q))
    · exact .cons (v := .inl b) (show (subdivision G H).Adj (.inl a) (.inl b) from And.intro hab hm) (expandMarked q)

private theorem expand_length {x y : V} (p : G.Walk x y) :
    (expandMarked H p).length = subdivisionWeight H p := by
  classical
  induction p with
  | nil => simp [expandMarked, subdivisionWeight, Walk.edges]
  | @cons a b _ hab p ih =>
    by_cases h : H.Adj a b <;> simp [expandMarked, h, subdivisionWeight,
      Walk.edges_cons, mem_edgeSet] at * <;> omega

private theorem old_support_sublist {x y : V} (p : G.Walk x y) :
    (p.support.map (.inl : V → V ⊕ H.edgeSet)).Sublist (expandMarked H p).support := by
  classical
  induction p with
  | nil => simp [expandMarked, Walk.support]
  | @cons a b _ hab p ih =>
    by_cases h : H.Adj a b <;> simp only [expandMarked,h,↓reduceDIte,
      Walk.support_cons,List.map_cons]
    · exact (ih.cons _).cons₂ _
    · exact ih.cons₂ _

private theorem expanded_edge_mem {u v x y : V} (p : G.Walk u v)
    (hm : s(x,y) ∈ p.edges) :
    (∀ h : H.Adj x y, s(.inl x, .inr (⟨s(x,y),h⟩ : H.edgeSet)) ∈ (expandMarked H p).edges) ∧
    (¬ H.Adj x y → s(.inl x,.inl y) ∈ (expandMarked H p).edges) := by
  classical
  induction p with
  | nil => simp [Walk.edges] at hm
  | @cons a b _ hab p ih =>
    rw [Walk.edges_cons, List.mem_cons] at hm
    rcases hm with hxy | ht
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · by_cases h : H.Adj x y <;> simp [expandMarked,h, Walk.edges_cons]
      · by_cases h : H.Adj x y
        · simp [expandMarked,h,h.symm, Walk.edges_cons]
        · have h' : ¬H.Adj y x := fun hh => h hh.symm
          simp [expandMarked,h,h', Walk.edges_cons]
    · obtain ⟨hh,hl⟩ := ih ht
      by_cases h : H.Adj a b <;> simp only [expandMarked,h,↓reduceDIte,Walk.edges_cons,
        List.mem_cons] <;> grind

private theorem compress_trail {x y : V}
    (p : (subdivision G H).Walk (.inl x) (.inl y)) (hHG : H ≤ G)
    (hp : p.IsTrail) : ∃ q : G.Walk x y, expandMarked H q = p := by
  classical
  match p with
  | .nil => exact ⟨.nil,rfl⟩
  | @Walk.cons _ _ _ (.inl b) _ hab tail =>
    obtain ⟨q,hq⟩ := compress_trail tail hHG hp.of_cons
    obtain ⟨hg,hn⟩ := hab
    exact ⟨.cons hg q, by simp [expandMarked,hn,hq]⟩
  | @Walk.cons _ _ _ (.inr e) _ ha (@Walk.cons _ _ _ (.inr f) _ hb tail) =>
    exact False.elim hb
  | @Walk.cons _ _ _ (.inr e) _ ha (@Walk.cons _ _ _ (.inl b) _ hb tail) =>
    have hne : x ≠ b := by
      rintro rfl
      have he := (Walk.cons_isTrail_iff _ _).1 hp |>.2
      exact he (List.mem_cons.mpr (Or.inl (Sym2.eq_swap)))
    change x ∈ e.val at ha
    change b ∈ e.val at hb
    have hed : s(x,b) = e.val := by
      have hs := Sym2.other_spec ha
      rw [← hs,Sym2.mem_iff] at hb
      rcases hb with h | h
      · exact False.elim (hne h.symm)
      · subst b; exact hs
    have hh : H.Adj x b := by
      change s(x,b) ∈ H.edgeSet
      rw [hed]; exact e.property
    obtain ⟨q,hq⟩ := compress_trail tail hHG hp.of_cons.of_cons
    refine ⟨.cons (hHG hh) q, ?_⟩
    have heq : (⟨s(x,b),hh⟩ : H.edgeSet) = e := Subtype.ext hed
    subst e
    simp [expandMarked,hh,hq]
termination_by p.length

private theorem path_of_expand {u v : V} {p : G.Walk u v}
    (h : (expandMarked H p).IsPath) : p.IsPath := by
  apply Walk.IsPath.mk'
  exact List.Nodup.of_map _ (h.support_nodup.sublist (old_support_sublist H p))

private theorem cycle_of_expand {u : V} {q : G.Walk u u}
    (h : (expandMarked H q).IsCycle) : q.IsCycle := by
  classical
  cases q with
  | nil => exact False.elim (h.ne_nil rfl)
  | @cons _ v _ huv p =>
    refine (Walk.cons_isCycle_iff _ _).2 ?_
    by_cases hh : H.Adj u v
    · simp only [expandMarked, hh, ↓reduceDIte] at h
      obtain ⟨ht,he⟩ := (Walk.cons_isCycle_iff _ _).1 h
      refine ⟨path_of_expand H (by simpa only [Walk.cons_isPath_iff] using
        ((Walk.cons_isPath_iff _ _).1 ht).1), ?_⟩
      exact fun hm => he (List.mem_cons_of_mem _ ((expanded_edge_mem H p hm).1 hh))
    · simp only [expandMarked, hh, ↓reduceDIte] at h
      obtain ⟨ht,he⟩ := (Walk.cons_isCycle_iff _ _).1 h
      exact ⟨path_of_expand H ht, fun hm => he ((expanded_edge_mem H p hm).2 hh)⟩

/-- Compress an actual simple cycle, rotating to an old vertex when required.
The sum of the marked base edge weights is exactly its original length. -/
theorem subdivision_cycle_compress (hHG : H ≤ G)
    {a : V ⊕ H.edgeSet} (p : (subdivision G H).Walk a a) (hp : p.IsCycle) :
    ∃ (x : V) (q : G.Walk x x), q.IsCycle ∧ subdivisionWeight H q = p.length := by
  classical
  have hold : ∃ x : V, Sum.inl x ∈ p.support := by
    cases a with
    | inl x => exact ⟨x,p.start_mem_support⟩
    | inr e =>
      cases p with
      | nil => exact False.elim (hp.ne_nil rfl)
      | @cons _ b _ h tail =>
        cases b with
        | inl x => exact ⟨x,List.mem_cons_of_mem _ tail.start_mem_support⟩
        | inr f => exact False.elim h
  obtain ⟨x,hx⟩ := hold
  have hr := hp.rotate hx
  obtain ⟨q,hq⟩ := compress_trail H (p.rotate hx) hHG hr.isTrail
  refine ⟨x,q,cycle_of_expand H (hq ▸ hr), ?_⟩
  rw [← expand_length, hq, Walk.rotate, Walk.length_append, Nat.add_comm,
    ← Walk.length_append, Walk.take_spec]

theorem subdivision_le_egirth {L : ℕ} (hHG : H ≤ G)
    (hbound : ∀ (x : V) (q : G.Walk x x), q.IsCycle → L ≤ subdivisionWeight H q) :
    (L : ℕ∞) ≤ (subdivision G H).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro a p hp
  obtain ⟨x,q,hq,hw⟩ := subdivision_cycle_compress H hHG p hp
  exact_mod_cast hw ▸ hbound x q hq

theorem subdivision_le_girth {L : ℕ} (hHG : H ≤ G)
    (hcyc : ¬(subdivision G H).IsAcyclic)
    (hbound : ∀ (x : V) (q : G.Walk x x), q.IsCycle → L ≤ subdivisionWeight H q) :
    L ≤ (subdivision G H).girth := by
  simpa only [ENat.toNat_coe] using ENat.toNat_le_toNat (subdivision_le_egirth H hHG hbound)
    (SimpleGraph.egirth_eq_top.not.mpr hcyc)

end Erdos64.HighEvenGirth

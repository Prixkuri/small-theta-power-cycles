import Erdos64.ShortCyclePacking
import Erdos64.FixedGirthPacking

namespace Erdos64
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Three simple routes between distinct poles. Edge disjointness rules out using
the single edge between the poles twice. -/
structure Theta (G : SimpleGraph V) where
  left : V
  right : V
  distinct : left ≠ right
  route : Fin 3 → G.Walk left right
  simple : ∀ i, (route i).IsPath
  edges : ∀ i j, i ≠ j → (route i).edges.Disjoint (route j).edges
  meet : ∀ i j, i ≠ j → ∀ v ∈ (route i).support, v ∈ (route j).support → v = left ∨ v = right

namespace Theta

def size (T : Theta G) := ∑ i, (T.route i).length
def vertices (T : Theta G) : Set V := {v | ∃ i, v ∈ (T.route i).support}

theorem pair_cycle (T : Theta G) {i j : Fin 3} (hne : i ≠ j) :
    ((T.route i).append (T.route j).reverse).IsCycle := by
  let p := T.route i
  let q := (T.route j).reverse
  have hp : p.IsPath := T.simple i
  have hq : q.IsPath := (T.simple j).reverse
  have ed : p.edges.Disjoint q.edges := by
    simpa [p,q, Walk.edges_reverse] using T.edges i j hne
  have tails : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro v h1 h2
    have h := T.meet i j hne v (List.mem_of_mem_tail h1)
      (by simpa [q, Walk.support_reverse] using List.mem_of_mem_tail h2)
    have notHead {a b : V} {w : G.Walk a b} (hw : w.IsPath) : a ∉ w.support.tail := by
      have h := hw.support_nodup
      rw [w.support_eq_cons, List.nodup_cons] at h
      exact h.1
    rcases h with rfl | rfl
    · exact notHead hp h1
    · exact notHead hq h2
  change (p.append q).IsCycle
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append, Walk.tail_support_append,
    List.nodup_append, List.nodup_append]
  refine ⟨⟨hp.isTrail.edges_nodup, hq.isTrail.edges_nodup, List.disjoint_iff_ne.mp ed⟩,
    ?_, hp.support_nodup.tail, hq.support_nodup.tail, List.disjoint_iff_ne.mp tails⟩
  intro h
  have hl := congrArg Walk.length h
  rw [Walk.length_append, Walk.length_nil] at hl
  exact T.distinct (Walk.eq_of_length_eq_zero (p := p) (by omega))

/-- The witness lies wholly in the theta, so selecting one per disjoint theta
preserves vertex disjointness. -/
theorem exists_even_cycle (T : Theta G) :
    ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ Even C.length ∧ C.length ≤ T.size ∧
      ∀ w ∈ C.support, w ∈ T.vertices := by
  have choose (i j : Fin 3) (ne : i ≠ j) (even : Even ((T.route i).length + (T.route j).length))
      (bound : (T.route i).length + (T.route j).length ≤ T.size) :
      ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ Even C.length ∧ C.length ≤ T.size ∧
        ∀ w ∈ C.support, w ∈ T.vertices := by
    refine ⟨_, _, T.pair_cycle ne, by simpa using even, by simpa using bound, ?_⟩
    intro w hw
    rcases (Walk.mem_support_append_iff ..).mp hw with h | h
    · exact ⟨i,h⟩
    · exact ⟨j,by simpa [Walk.support_reverse] using h⟩
  have total : T.size = (T.route 0).length + (T.route 1).length + (T.route 2).length := by
    simp [size, Fin.sum_univ_three, Nat.add_assoc]
  by_cases e : Even ((T.route 0).length + (T.route 1).length)
  · exact choose 0 1 (by decide) e (by omega)
  by_cases f : Even ((T.route 0).length + (T.route 2).length)
  · exact choose 0 2 (by decide) f (by omega)
  exact choose 1 2 (by decide) (by simp only [Nat.even_iff] at *; omega) (by omega)

/-- Transport the three actual routes through an injective graph homomorphism. -/
def map {W : Type*} {H : SimpleGraph W} (T : Theta G) (f : G →g H)
    (inj : Function.Injective f) : Theta H where
  left := f T.left
  right := f T.right
  distinct := fun eq => T.distinct (inj eq)
  route i := (T.route i).map f
  simple i := (Walk.map_isPath_iff_of_injective inj).mpr (T.simple i)
  edges i j ne := by
    rw [Walk.edges_map, Walk.edges_map, List.disjoint_left]
    intro e h1 h2
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h1
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h2
    exact List.disjoint_left.mp (T.edges i j ne) ha ((Sym2.map.injective inj eq) ▸ hb)
  meet i j ne v h1 h2 := by
    rw [Walk.support_map] at h1 h2
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h1
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h2
    exact (T.meet i j ne a ha ((inj eq) ▸ hb)).imp (congrArg f) (congrArg f)

@[simp] theorem size_map {W : Type*} {H : SimpleGraph W} (T : Theta G)
    (f : G →g H) (inj : Function.Injective f) : (T.map f inj).size = T.size := by
  simp [size,map]

theorem vertices_map {W : Type*} {H : SimpleGraph W} (T : Theta G) (f : G →g H)
    (inj : Function.Injective f) : (T.map f inj).vertices = f '' T.vertices := by
  ext v
  change (∃ i, v ∈ ((T.route i).map f).support) ↔ ∃ w, (∃ i, w ∈ (T.route i).support) ∧ f w = v
  simp only [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨i,w,hw,rfl⟩
    exact ⟨w,⟨i,hw⟩,rfl⟩
  · rintro ⟨w,⟨i,hw⟩,rfl⟩
    exact ⟨i,w,hw,rfl⟩

section
variable [DecidableEq V]

def support (T : Theta G) := Finset.univ.biUnion fun i => (T.route i).support.toFinset

@[simp] theorem mem_support (T : Theta G) (v : V) : v ∈ T.support ↔ v ∈ T.vertices := by
  simp [support,vertices]

theorem card_support (T : Theta G) : T.support.card + 1 = T.size := by
  classical
  let interior (i : Fin 3) := (T.route i).support.tail.toFinset.erase T.right
  have leftOff (i : Fin 3) : T.left ∉ (T.route i).support.tail := by
    have h := (T.simple i).support_nodup
    rw [(T.route i).support_eq_cons, List.nodup_cons] at h
    exact h.1
  have mem (i : Fin 3) {v : V} (hv : v ∈ interior i) :
      v ∈ (T.route i).support ∧ v ≠ T.left ∧ v ≠ T.right := by
    obtain ⟨hr,ht⟩ := Finset.mem_erase.mp hv
    have ht' := List.mem_toFinset.mp ht
    exact ⟨List.mem_of_mem_tail ht',fun eq => leftOff i (eq ▸ ht'),hr⟩
  have dis : (Finset.univ : Finset (Fin 3)).toSet.PairwiseDisjoint interior := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (T.meet i j ne v (mem i hv).1 (mem j hw).1).elim (mem i hv).2.1 (mem i hv).2.2
  let U := Finset.univ.biUnion interior
  have split : T.support = insert T.left (insert T.right U) := by
    ext v
    rw [T.mem_support,Finset.mem_insert,Finset.mem_insert]
    constructor
    · rintro ⟨i,h⟩
      by_cases hl : v = T.left
      · exact Or.inl hl
      by_cases hr : v = T.right
      · exact Or.inr (Or.inl hr)
      rw [(T.route i).support_eq_cons, List.mem_cons] at h
      exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_erase.mpr
        ⟨hr,List.mem_toFinset.mpr (h.resolve_left hl)⟩⟩))
    · rintro (rfl|rfl|hv)
      · exact ⟨0,(T.route 0).start_mem_support⟩
      · exact ⟨0,(T.route 0).end_mem_support⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      exact ⟨i,(mem i hi).1⟩
  have ends {v : V} (hv : v ∈ U) : v ≠ T.left ∧ v ≠ T.right := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact (mem i hi).2
  have count (i : Fin 3) : (interior i).card + 1 = (T.route i).length := by
    have h := Finset.card_erase_add_one (List.mem_toFinset.mpr ((T.route i).end_mem_tail_support_of_ne T.distinct))
    rw [List.toFinset_card_of_nodup (T.simple i).support_nodup.tail, List.length_tail,
      Walk.length_support] at h
    exact h
  have hl : T.left ∉ insert T.right U := fun h =>
    (Finset.mem_insert.mp h).elim T.distinct (fun hv => (ends hv).1 rfl)
  have hr : T.right ∉ U := fun hv => (ends hv).2 rfl
  rw [split, Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hr]
  change (Finset.univ.biUnion interior).card + 1 + 1 + 1 = _
  rw [Finset.card_biUnion dis, Fin.sum_univ_three]
  simp only [size, Fin.sum_univ_three, ← count]
  omega

end
end Theta

open scoped Classical in
def ShortThetaSupport (G : SimpleGraph V) (M : ℕ) (s : Finset V) : Prop :=
  ∃ T : Theta G, T.size ≤ M ∧ T.support = s

theorem pack_short_thetas_of_transversal_bound [Fintype V] (M k : ℕ)
    (bound : ∀ X : Finset V, (∀ s, ShortThetaSupport G M s → ∃ v ∈ s, v ∈ X) → k < X.card) :
    ∃ P : Finset (Finset V), (∀ s ∈ P, ShortThetaSupport G M s) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ k < (M - 1) * P.card := by
  classical
  apply FixedOrdinaryGirth.pack_sets_of_transversal_bound _ _ _ _ bound
  rintro s ⟨T,hM,rfl⟩
  exact ⟨⟨T.left,(T.mem_support _).mpr ⟨0,(T.route 0).start_mem_support⟩⟩,
    Nat.le_sub_one_of_lt (Nat.lt_of_succ_le (T.card_support.le.trans hM))⟩

open scoped Classical in
/-- Selecting one even cycle in each member preserves the cardinality of a
vertex-disjoint theta packing. -/
theorem even_cycle_packing_of_thetas {M : ℕ} (P : Finset (Finset V))
    (good : ∀ s ∈ P, ShortThetaSupport G M s)
    (apart : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) :
    ∃ Q : Finset (Finset V), Q.card = P.card ∧
      (∀ s ∈ Q, ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ Even C.length ∧ C.length ≤ M ∧
        C.support.toFinset = s) ∧
      ∀ s ∈ Q, ∀ t ∈ Q, s ≠ t → Disjoint s t := by
  classical
  have pick (s : ↥P) : ∃ t : Finset V, t.Nonempty ∧ t ⊆ s.val ∧
      ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ Even C.length ∧ C.length ≤ M ∧
        C.support.toFinset = t := by
    obtain ⟨T,small,hs⟩ := good s.val s.property
    obtain ⟨v,C,cyc,ev,len,inside⟩ := T.exists_even_cycle
    refine ⟨_,⟨v,List.mem_toFinset.mpr C.start_mem_support⟩,?_,v,C,cyc,ev,len.trans small,rfl⟩
    intro w hw
    rw [← hs, Theta.mem_support]
    exact inside w (List.mem_toFinset.mp hw)
  choose f non sub cycle using pick
  have dis {s t : ↥P} (ne : s ≠ t) : Disjoint (f s) (f t) :=
    (apart _ s.property _ t.property (fun h => ne (Subtype.ext h))).mono (sub s) (sub t)
  have inj : Function.Injective f := by
    intro s t eq
    by_contra ne
    obtain ⟨v,hv⟩ := non s
    exact Finset.disjoint_left.mp (dis ne) hv (eq ▸ hv)
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ inj], ?_, ?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact cycle i
  · intro s hs t ht ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact dis (fun h => ne (congrArg f h))

end Erdos64

import Erdos64.HighEvenGirth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem append_paths {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ z ∈ p.support, z ∈ q.support → z=v) : (p.append q).IsPath := by
  cases q with
  | nil => simpa using hp
  | @cons _ x _ h r =>
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hp.support_nodup, hq.of_cons.support_nodup, ?_⟩
    intro z hz z' hz' he
    have hv := hmeet z hz (by simp [he, hz'])
    exact (Walk.cons_isPath_iff _ _ |>.mp hq).2 ((he.symm.trans hv) ▸ hz')

private theorem rotated_length [DecidableEq V] {u v : V} (p : G.Walk u u) (h : v ∈ p.support) :
    (p.rotate h).length = p.length := by
  simpa only [Walk.length_edges] using (p.rotate_edges h).perm.length_eq

private theorem rotated_support [DecidableEq V] {u v : V} (p : G.Walk u u) (h : v ∈ p.support)
    (z : V) : z ∈ (p.rotate h).support ↔ z ∈ p.support := by
  rw [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]

theorem path_exiting_cycle {u a b : V} (C : G.Walk u u) (p : G.Walk a b) (hp : p.IsPath)
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hout : ¬ p.edges ⊆ C.edges) :
    ∃ x v y, ∃ _hv : G.Adj x v, ∃ q : G.Walk v y, x ∈ C.support ∧ y ∈ C.support ∧ x ≠ y ∧
      s(x,v) ∉ C.edges ∧ q.IsPath ∧ x ∉ q.support ∧
      (∀ z ∈ q.support, z ∈ C.support → z=y) ∧ q.length+1 ≤ p.length := by
  classical
  induction p with
  | nil => exact (hout (by simp)).elim
  | @cons x v z huv q ih =>
    by_cases he : s(x,v) ∈ C.edges
    · have hmiss : ¬q.edges ⊆ C.edges := fun h => hout (by simpa [he] using And.intro he h)
      obtain ⟨a,b,c,hb',w,hw⟩ := ih hp.of_cons (C.snd_mem_support_of_mem_edges he) hb hmiss
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
      exact ⟨a,b,c,hb',w,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈.trans (Nat.le_succ _)⟩
    · have non : {y ∈ C.support.toFinset | y ∈ q.support}.Nonempty := by
        exact ⟨z, by simp [hb]⟩
      obtain ⟨y,hy,hyq,hfirst⟩ := q.exists_mem_support_forall_mem_support_imp_eq C.support.toFinset non
      have hx : x ∉ q.support := (Walk.cons_isPath_iff _ _ |>.mp hp).2
      refine ⟨x,v,y,huv,q.takeUntil y hyq,ha,List.mem_toFinset.mp hy,fun e => hx (e ▸ hyq),
        he,hp.of_cons.takeUntil hyq,fun hh => hx (q.support_takeUntil_subset hyq hh),?_,
        Nat.succ_le_succ (q.length_takeUntil_le hyq)⟩
      exact fun z hz hC => hfirst z (List.mem_toFinset.mpr hC) hz

/-- An ear of a simple cycle supplies two further cycles. Their lengths
have opposite parity when the first cycle is odd. -/
private theorem even_cycle_of_path_exiting {u a b : V} (C : G.Walk u u) (hC : C.IsCycle)
    (p : G.Walk a b) (hp : p.IsPath) (ha : a ∈ C.support) (hb : b ∈ C.support)
    (hout : ¬ p.edges ⊆ C.edges) :
    ∃ l, Even l ∧ l ≤ C.length+p.length ∧ HasCycleLength G l := by
  classical
  by_cases heven : Even C.length
  · exact ⟨C.length,heven,Nat.le_add_right ..,u,C,hC,rfl⟩
  obtain ⟨x,v,y,hv,q,hx,hy,hxy,he,hq,hxq,hmeet,hqLen⟩ := path_exiting_cycle C p hp ha hb hout
  let K := C.rotate hx
  have hc : K.IsCycle := hC.rotate hx
  have hy' : y ∈ K.support := (rotated_support C hx y).mpr hy
  let P := K.takeUntil y hy'
  let Q := K.dropUntil y hy'
  have hPQ : P.append Q = K := K.take_spec hy'
  have hP : P.IsPath := hc.isPath_takeUntil hy'
  have hQ : Q.IsPath := (hPQ ▸ hc : (P.append Q).IsCycle).isPath_of_append_right
    (Walk.not_nil_of_ne hxy)
  have lengths : P.length+Q.length=C.length := by
    rw [← Walk.length_append, hPQ]; exact rotated_length _ _
  have mk (w : G.Walk y x) (hw : w.IsPath) (hs : w.support ⊆ C.support)
      (hes : w.edges ⊆ C.edges) : HasCycleLength G (q.length+1+w.length) := by
    let z := Walk.cons hv (q.append w)
    refine ⟨x,z,(Walk.cons_isCycle_iff _ _).mpr ⟨append_paths _ _ hq hw
      (fun a h₁ h₂ => hmeet a h₁ (hs h₂)), ?_⟩, ?_⟩
    · rw [Walk.edges_append, List.mem_append]
      rintro (h|h)
      · exact hxq (q.fst_mem_support_of_mem_edges h)
      · exact he (hes h)
    · simp [z, Walk.length_append]; omega
  have hsK : K.support ⊆ C.support := fun z hz => (rotated_support _ _ _).mp hz
  have heK : K.edges ⊆ C.edges := fun _ hz => (C.rotate_edges hx).perm.mem_iff.mp hz
  have hcy₁ := mk P.reverse (hP.reverse) (by
    simpa only [Walk.support_reverse, List.reverse_subset] using
      (K.support_takeUntil_subset hy' |>.trans hsK))
    (by simpa only [Walk.edges_reverse, List.reverse_subset] using (K.edges_takeUntil_subset hy' |>.trans heK))
  have hcy₂ := mk Q hQ ((K.support_dropUntil_subset hy').trans hsK)
    ((K.edges_dropUntil_subset hy').trans heK)
  rw [Walk.length_reverse] at hcy₁
  by_cases h : Even (q.length+1+P.length)
  · exact ⟨_,h,by omega,hcy₁⟩
  · refine ⟨_,?_,by omega,hcy₂⟩
    rw [Nat.even_iff] at *
    omega

theorem cut_edge_of_cycle {z u v : V} (D : G.Walk z z) (hd : D.IsCycle)
    (he : s(u,v) ∈ D.edges) :
    ∃ q : G.Walk v u, q.IsPath ∧ q.length+1 = D.length ∧
      ∀ f ∈ D.edges, f = s(u,v) ∨ f ∈ q.edges := by
  classical
  let hu := D.fst_mem_support_of_mem_edges he
  let T := D.rotate hu
  have hT : T.IsCycle := hd.rotate hu
  have hadj : T.toSubgraph.Adj u v := by
    have hh := D.mem_edges_toSubgraph.mpr he
    simpa [T] using (show D.toSubgraph.Adj u v from hh)
  have hn : v ∈ T.toSubgraph.neighborSet u := hadj
  rw [hT.neighborSet_toSubgraph_endpoint] at hn
  have orient : ∃ C : G.Walk u u, C.IsCycle ∧ C.snd=v ∧ C.length=D.length ∧ D.edges ⊆ C.edges := by
    rcases Set.mem_insert_iff.mp hn with h|h
    · exact ⟨T,hT,h.symm,rotated_length _ _,fun _ hf => (D.rotate_edges hu).perm.mem_iff.mpr hf⟩
    · have hy : v=T.penultimate := h
      refine ⟨T.reverse,hT.reverse,?_,by rw [Walk.length_reverse]; exact rotated_length _ _,?_⟩
      · simpa only [Walk.snd, Walk.getVert_reverse, Walk.penultimate] using hy.symm
      · intro f hf
        rw [Walk.edges_reverse, List.mem_reverse]
        exact (D.rotate_edges hu).perm.mem_iff.mpr hf
  obtain ⟨C,hc,hv,hl,hm⟩ := orient
  cases C with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ v' _ h q =>
    have hv' : v'=v := by simpa only [Walk.snd_cons] using hv
    subst v'
    refine ⟨q,(Walk.cons_isCycle_iff _ _ |>.mp hc).1,hl,?_⟩
    intro f hf
    exact List.mem_cons.mp (hm hf)

/-- Distinct simple cycles sharing an unoriented edge contain an even
simple cycle of length at most the sum of their lengths. The inequivalence
condition compares their edge sets, so changes of root or direction do
not produce a fictitious second cycle. -/
theorem even_cycle_of_shared_edge [DecidableEq V] {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hne : C.edges.toFinset ≠ D.edges.toFinset) {e : Sym2 V}
    (hC : e ∈ C.edges) (hD : e ∈ D.edges) :
    ∃ l, Even l ∧ l ≤ C.length+D.length ∧ HasCycleLength G l := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have directed {u v : V} (A : G.Walk u u) (B : G.Walk v v)
        (ha : A.IsCycle) (hb : B.IsCycle) (hA : s(a,b) ∈ A.edges) (hB : s(a,b) ∈ B.edges)
        (hsub : ¬ B.edges ⊆ A.edges) :
        ∃ l, Even l ∧ l ≤ A.length+B.length ∧ HasCycleLength G l := by
      obtain ⟨q,hq,hql,ht⟩ := cut_edge_of_cycle B hb hB
      have hmiss : ¬q.edges ⊆ A.edges := by
        intro inc
        exact hsub fun f hf => (ht f hf).elim (fun e => e ▸ hA) (fun he => inc he)
      obtain ⟨l,hh,hl,hcy⟩ := even_cycle_of_path_exiting A ha q hq
        (A.snd_mem_support_of_mem_edges hA) (A.fst_mem_support_of_mem_edges hA) hmiss
      exact ⟨l,hh,by omega,hcy⟩
    by_cases h : D.edges ⊆ C.edges
    · have h' : ¬ C.edges ⊆ D.edges := by
        intro h'; exact hne (Finset.Subset.antisymm
          (fun _ he => List.mem_toFinset.mpr (h' (List.mem_toFinset.mp he)))
          (fun _ he => List.mem_toFinset.mpr (h (List.mem_toFinset.mp he))))
      simpa only [Nat.add_comm C.length D.length] using directed D C hd hc hD hC h'
    · exact directed C D hc hd hC hD h

/-- In a graph excluding even cycles through length 2L, distinct short
cycle edge sets are disjoint. -/
theorem short_cycle_edgeSets_disjoint [DecidableEq V] {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    {L : ℕ} (hcl : C.length ≤ L) (hdl : D.length ≤ L)
    (hne : C.edges.toFinset ≠ D.edges.toFinset)
    (hno : ∀ l ≤ 2*L, Even l → ¬ HasCycleLength G l) :
    Disjoint C.edges.toFinset D.edges.toFinset := by
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨l,hl,hl',hcy⟩ := even_cycle_of_shared_edge C D hc hd hne
    (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)
  exact hno l (by omega) hl hcy

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Every cycle through a vertex uses two distinct neighbors. At a
degree-three vertex this forces any two such cycles to share an edge. -/
theorem short_cycle_eq_at_degree_three {x y v : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hdis : C.edges.toFinset ≠ D.edges.toFinset → Disjoint C.edges.toFinset D.edges.toFinset)
    (hv : G.degree v = 3) (ha : v ∈ C.support) (hb : v ∈ D.support) :
    C.edges.toFinset = D.edges.toFinset := by
  classical
  let A := (C.toSubgraph.neighborSet v).toFinset
  let B := (D.toSubgraph.neighborSet v).toFinset
  have hA : A.card=2 := (Set.ncard_eq_toFinset_card' _).symm.trans
    (hc.ncard_neighborSet_toSubgraph_eq_two ha)
  have hB : B.card=2 := (Set.ncard_eq_toFinset_card' _).symm.trans
    (hd.ncard_neighborSet_toSubgraph_eq_two hb)
  have sub {u : V} (p : G.Walk u u) :
      (p.toSubgraph.neighborSet v).toFinset ⊆ G.neighborFinset v :=
    fun w hw => (mem_neighborFinset ..).mpr (p.toSubgraph.adj_sub
      (show w ∈ p.toSubgraph.neighborSet v by simpa only [Set.mem_toFinset] using hw))
  obtain ⟨w,hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card (sub C) (sub D) (by
    change G.degree v < A.card+B.card; omega)
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hw
  by_contra hne
  apply (Finset.disjoint_left.mp (hdis hne))
    (a := s(v,w))
  · exact List.mem_toFinset.mpr (C.mem_edges_toSubgraph.mp (show C.toSubgraph.Adj v w from
      by simpa only [A, Set.mem_toFinset] using h₁))
  · exact List.mem_toFinset.mpr (D.mem_edges_toSubgraph.mp (show D.toSubgraph.Adj v w from
      by simpa only [B, Set.mem_toFinset] using h₂))

/-- The rooted or reversed representations of one cycle determine one
member of this finite family. -/
noncomputable def shortCycleSets (G : SimpleGraph V) (L : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter (fun S => ∃ x, ∃ C : G.Walk x x,
    C.IsCycle ∧ C.length ≤ L ∧ C.edges.toFinset=S)

omit [DecidableRel G.Adj] in
theorem mem_shortCycleSets {S : Finset (Sym2 V)} {L : ℕ} :
    S ∈ shortCycleSets G L ↔ ∃ x, ∃ C : G.Walk x x,
      C.IsCycle ∧ C.length ≤ L ∧ C.edges.toFinset=S := by classical simp [shortCycleSets]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem mem_support_of_endpoint {a b : V} (p : G.Walk a b) {e : Sym2 V} {v : V}
    (he : e ∈ p.edges) (hv : v ∈ e) : v ∈ p.support := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases Sym2.mem_iff.mp hv with h|h
    · exact h ▸ p.fst_mem_support_of_mem_edges he
    · exact h ▸ p.snd_mem_support_of_mem_edges he

omit [DecidableRel G.Adj] in
private theorem clean_cycle_edges {x : V} (C : G.Walk x x) (hc : C.IsCycle) {f : Sym2 V}
    (hf : f ∈ C.edges.toFinset) (hfive : 5 ≤ C.edges.toFinset.card) :
    2 ≤ (C.edges.toFinset.filter (fun e => ∀ v ∈ e, v ∉ f)).card := by
  classical
  induction f using Sym2.inductionOn with
  | _ a b =>
    let H := C.toSubgraph.spanningCoe
    let star (v : V) := H.incidenceFinset v
    have star_count (v : V) (hv : v ∈ C.support) : (star v).card=2 := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree, Subgraph.degree_spanningCoe,
        ← Subgraph.finset_card_neighborSet_eq_degree, ← Set.ncard_eq_toFinset_card']
      exact hc.ncard_neighborSet_toSubgraph_eq_two hv
    have memstar (v : V) (e : Sym2 V) : e ∈ star v ↔ e ∈ C.edges.toFinset ∧ v ∈ e := by
      rw [SimpleGraph.mem_incidenceFinset, List.mem_toFinset]
      exact and_congr_left fun _ => C.mem_edges_toSubgraph
    have hca := star_count a (C.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hf))
    have hcb := star_count b (C.snd_mem_support_of_mem_edges (List.mem_toFinset.mp hf))
    have overlap : 0 < (star a ∩ star b).card := Finset.card_pos.mpr ⟨s(a,b),
      Finset.mem_inter.mpr ⟨(memstar ..).mpr ⟨hf,Sym2.mem_mk_left ..⟩,
        (memstar ..).mpr ⟨hf,Sym2.mem_mk_right ..⟩⟩⟩
    have hun := Finset.card_union_add_card_inter (star a) (star b)
    have hc' := Finset.card_le_card_sdiff_add_card (s := C.edges.toFinset) (t := star a ∪ star b)
    have eq : C.edges.toFinset.filter (fun e => ∀ v ∈ e, v ∉ s(a,b)) =
        C.edges.toFinset \ (star a ∪ star b) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, memstar, Sym2.mem_iff]
      grind
    rw [eq]
    omega

/-- Select one designated light edge per short cycle. The selected edges
form a matching on degree-three vertices, and deleting them destroys all
short cycles. The factor five charges only edges in the light set. -/
theorem exists_short_cycle_matching (L : ℕ) (light : Finset (Sym2 V))
    (hdis : ∀ S ∈ shortCycleSets G L, ∀ T ∈ shortCycleSets G L, S ≠ T → Disjoint S T)
    (data : ∀ S ∈ shortCycleSets G L, 5 ≤ S.card ∧ S ⊆ light ∧
      ∃ e ∈ S, ∀ v ∈ e, G.degree v=3) :
    ∃ R : Finset (Sym2 V), R ⊆ light ∧ R.card = (shortCycleSets G L).card ∧
      5*R.card ≤ light.card ∧ (∀ e ∈ R, ∀ v ∈ e, G.degree v=3) ∧
      (∀ e ∈ R, ∀ f ∈ R, e ≠ f → ∀ v ∈ e, v ∉ f) ∧
      (∀ S ∈ shortCycleSets G L, (R ∩ S).card=1) ∧
      (∃ U : Finset (Sym2 V), U ⊆ light ∧ 2*R.card ≤ U.card ∧
        ∀ e ∈ U, ∀ v ∈ e, ∀ f ∈ R, v ∉ f) ∧
      ∀ l ≤ L, ¬ HasCycleLength (G.deleteEdges (R : Set (Sym2 V))) l := by
  classical
  let I := ↥(shortCycleSets G L)
  let pick (i : I) := (data i i.2).2.2.choose
  have mem (i : I) : pick i ∈ i.val := (data i i.2).2.2.choose_spec.1
  have deg (i : I) : ∀ v ∈ pick i, G.degree v=3 := (data i i.2).2.2.choose_spec.2
  have dis (i j : I) (hn : i ≠ j) : Disjoint i.val j.val :=
    hdis i.val i.2 j.val j.2 fun h => hn (Subtype.ext h)
  have only (i j : I) {e : Sym2 V} (hem : e ∈ i.val)
      {v : V} (hv : v ∈ e) (hf : v ∈ pick j) : i = j := by
    obtain ⟨x,C,hc,_,he⟩ := mem_shortCycleSets.mp i.2
    obtain ⟨y,D,hd,_,he'⟩ := mem_shortCycleSets.mp j.2
    have hCE : e ∈ C.edges := List.mem_toFinset.mp (he ▸ hem)
    have hDE : pick j ∈ D.edges := List.mem_toFinset.mp (he' ▸ mem j)
    have eq := short_cycle_eq_at_degree_three C D hc hd
      (by rw [he,he']; exact fun h => hdis i.val i.2 j.val j.2 h) (deg j v hf)
      (mem_support_of_endpoint C hCE hv) (mem_support_of_endpoint D hDE hf)
    exact Subtype.ext (he.symm.trans (eq.trans he'))
  have inject : Function.Injective pick := by
    intro i j eq
    by_contra hn
    exact (Finset.disjoint_left.mp (dis i j hn)) (mem i) (eq ▸ mem j)
  let R := Finset.univ.image pick
  have hr : R.card = (shortCycleSets G L).card := by
    simp [R, Finset.card_image_of_injective _ inject, I]
  have hsum : 5*R.card ≤ light.card := by
    let F := (Finset.univ : Finset I).biUnion Subtype.val
    have hf : F ⊆ light := by
      intro e he; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he; exact (data i i.2).2.1 hi
    apply le_trans _ (Finset.card_le_card hf)
    rw [Finset.card_biUnion (fun i _ j _ hn => dis i j hn)]
    simpa [hr, I, Nat.mul_comm] using Finset.sum_le_sum
      (s := (Finset.univ : Finset I)) (fun i _ => (data i i.2).1)
  have one (i : I) : R ∩ i.val = {pick i} := by
    ext e
    constructor
    · intro he
      obtain ⟨hr',hi⟩ := Finset.mem_inter.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr'
      by_cases h : j=i
      · simp [h]
      · exact ((Finset.disjoint_left.mp (dis j i h)) (mem j) hi).elim
    · rintro he; obtain rfl := Finset.mem_singleton.mp he
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩, mem i⟩
  refine ⟨R,?_,hr,hsum,?_,?_,?_,?_,?_⟩
  · intro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact (data i i.2).2.1 (mem i)
  · intro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact deg i
  · intro e he f hf hne v hv hv'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact hne (congrArg pick (only i j (mem i) hv hv'))
  · intro s hs; rw [one ⟨s,hs⟩, Finset.card_singleton]
  · let clean (i : I) := i.val.filter (fun e => ∀ v ∈ e, v ∉ pick i)
    let U := (Finset.univ : Finset I).biUnion clean
    have sub (i : I) : clean i ⊆ i.val := Finset.filter_subset ..
    refine ⟨U,?_,?_,?_⟩
    · intro e he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      exact (data i i.2).2.1 (sub i hi)
    · have localCount (i : I) : 2 ≤ (clean i).card := by
        obtain ⟨x,C,hc,_,he⟩ := mem_shortCycleSets.mp i.2
        have h := clean_cycle_edges C hc (he ▸ mem i) (he ▸ (data i i.2).1)
        simpa only [clean,he] using h
      change 2*R.card ≤ ((Finset.univ : Finset I).biUnion clean).card
      rw [Finset.card_biUnion (fun i _ j _ hn => (dis i j hn).mono (sub i) (sub j))]
      simpa [hr, I, Nat.mul_comm] using Finset.sum_le_sum
        (s := (Finset.univ : Finset I)) (fun i _ => localCount i)
    · intro e he v hv f hf hvf
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      obtain rfl := only i j (sub i hi) hv hvf
      exact (Finset.mem_filter.mp hi).2 v hv hvf
  · intro l hl ⟨x,C,hc,hlen⟩
    let C' := C.mapLe (G.deleteEdges_le (R : Set (Sym2 V)))
    let i : I := ⟨C'.edges.toFinset, mem_shortCycleSets.mpr ⟨x,C',hc.mapLe _,by simpa [C',hlen],rfl⟩⟩
    have he : pick i ∈ C.edges := by simpa [i,C'] using mem i
    have hm := C.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at hm
    exact hm.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end Erdos64.HighEvenGirth

import Erdos64.ContractedLifts

namespace Erdos64.HighEvenGirth
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem primaryOrientation (e : ContractedEdge G) :
    ∃ d : ContractedDart G, d.edge = e ∧
      contractedEnds e = s(d.startPort.block,d.stopPort.block) := by
  classical
  cases e with
  | real r =>
    obtain ⟨edge,he⟩ := r
    induction edge using Sym2.ind with
    | h x y => exact ⟨.leg (.real x y he) trivial,rfl,rfl⟩
  | ordinary s v hs hv hd hk =>
    let d : ContractedDart G := .leg (.petal s v hs hv hd) hk
    refine ⟨d,?_,rfl⟩
    change (if h : Suppressed G v then .double v h else ContractedEdge.ordinary s v hs hv hd h) = _
    rw [dif_neg hk]
  | double v hv =>
    have hpair := (doublePetals_spec hv).2
    exact ⟨.double v hv (doublePetals hv).1 (doublePetals hv).2
      (by simp [hpair]) (by simp [hpair]) (doublePetals_spec hv).1,rfl,rfl⟩

def ContractedDart.reverse : ContractedDart G → ContractedDart G
  | .leg p hk => .leg p.flip (by cases p <;> exact hk)
  | .double v hv s t hs ht hn => .double v hv t s ht hs hn.symm

private theorem reverse_ends (d : ContractedDart G) : d.reverse.startPort.block = d.stopPort.block ∧
    d.reverse.stopPort.block = d.startPort.block ∧ d.reverse.edge = d.edge := by
  classical
  cases d with
  | double v hv s t hs ht hn => exact ⟨rfl,rfl,rfl⟩
  | leg p hk =>
    cases p with
    | real x y h => exact ⟨rfl,rfl,congrArg ContractedEdge.real (Subtype.ext Sym2.eq_swap)⟩
    | anchor s v hs hv hd => exact ⟨rfl,rfl,rfl⟩
    | petal s v hs hv hd => exact ⟨rfl,rfl,rfl⟩

private theorem orient (e : ContractedEdge G) (a b : BlockLabel V)
    (h : contractedEnds e = s(a,b)) : ∃ d : ContractedDart G, d.edge = e ∧
      d.startPort.block = a ∧ d.stopPort.block = b := by
  obtain ⟨d,hd,hp⟩ := primaryOrientation e
  rcases Sym2.eq_iff.mp (hp.symm.trans h) with hh|hh
  · exact ⟨d,hd,hh⟩
  · obtain ⟨h₁,h₂,h₃⟩ := reverse_ends d
    exact ⟨d.reverse,h₃.trans hd,h₁.trans hh.2,h₂.trans hh.1⟩

/-- On the genuine surviving vertices, join exactly the pairs that have a
contracted edge. The edge identities remain available for cycle lifting. -/
noncomputable def simpleBottom (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (contractedVertices G) where
  Adj a b := a ≠ b ∧ ∃ e : ContractedEdge G, contractedEnds e = s(a.1,b.1)
  symm := fun _ _ ⟨hne,e,he⟩ => ⟨hne.symm,e,he.trans Sym2.eq_swap⟩
  loopless := fun _ h => h.1 rfl

noncomputable def bottomWeight (hf : ¬ HasCycleLength G 4) (ab : Sym2 (BlockLabel V)) : ℕ := by
  classical
  exact if h : ∃ e : ContractedEdge G, contractedEnds e = ab then contractedWeight hf h.choose else 1

theorem bottomWeight_spec (hf : ¬ HasCycleLength G 4) (ab : Sym2 (BlockLabel V)) :
    bottomWeight hf ab = 1 ∨ bottomWeight hf ab = 2 := by
  classical
  unfold bottomWeight
  split
  · exact contractedWeight_spec hf _
  · exact Or.inl rfl

private theorem selectedDart (hf : ¬ HasCycleLength G 4) {a b : contractedVertices G}
    (h : (simpleBottom G).Adj a b) :
    ∃ d : ContractedDart G, d.startPort.block = a.1 ∧ d.stopPort.block = b.1 ∧
      contractedEnds d.edge = s(a.1,b.1) ∧ contractedWeight hf d.edge = bottomWeight hf s(a.1,b.1) := by
  classical
  obtain ⟨d,hd,ha,hb⟩ := orient h.2.choose a.1 b.1 h.2.choose_spec
  exact ⟨d,ha,hb,hd ▸ h.2.choose_spec,by simp [bottomWeight,h.2,hd]⟩

private theorem pair_index_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) {X : Type*}
    (v : Fin n → X) (hv : Function.Injective v) : Function.Injective (fun i => s(v i,v (i+1))) := by
  intro i j he
  rcases Sym2.eq_iff.1 he with hh|hh
  · exact hv hh.1
  · have hi := hv hh.1
    have hj := hv hh.2
    have hz : (1 : Fin n)+1 = 0 := by
      apply add_left_cancel (a := j)
      calc
        j + (1+1) = (j+1)+1 := (add_assoc ..).symm
        _ = j + 0 := by rw [←hi,hj,add_zero]
    have he := congrArg Fin.val hz
    have h₁ := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (show 1 < n by omega))
    change ((1 : Fin n).val + (1 : Fin n).val) % n = 0 at he
    rw [h₁, Nat.mod_eq_of_lt (by omega)] at he
    omega

private theorem next_index {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i : ℕ} (hi : i+1 < n) :
    (⟨i,by omega⟩ : Fin n) + 1 = ⟨i+1,hi⟩ := by
  apply Fin.ext
  change (i + (1 : Fin n).val) % n = _
  rw [Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hi]

private theorem last_index {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (⟨n-1,by omega⟩ : Fin n) + 1 = 0 := by
  apply Fin.ext
  change ((n-1) + (1 : Fin n).val) % n = 0
  rw [Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.sub_add_cancel (by omega),Nat.mod_self]

/-- Associate the actual indexed edges of the contraction with a cyclic
sequence in the ordinary simple bottom graph, retaining each block label. -/
theorem indexed_bottom_tour (hf : ¬ HasCycleLength G 4)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → contractedVertices G)
    (hinj : Function.Injective v) (hstep : ∀ i, (simpleBottom G).Adj (v i) (v (i+1))) :
    ∃ C : ContractedTour G, C.turns.length = n ∧
      (∀ i, ∃ t ∈ C.turns, t.outgoing.startPort.block = (v i).1) ∧
      (C.turns.map fun t => contractedWeight hf t.outgoing.edge).sum =
        (List.ofFn (fun i => bottomWeight hf s((v i).1,(v (i+1)).1))).sum := by
  classical
  let d (i : Fin n) := (selectedDart hf (hstep i)).choose
  have hp (i : Fin n) := (selectedDart hf (hstep i)).choose_spec
  have hdi : Function.Injective (fun i => (d i).edge) := by
    intro i j he
    apply pair_index_injective hn (fun i => (v i).1) (Subtype.val_injective.comp hinj)
    exact (hp i).2.2.1.symm.trans ((congrArg contractedEnds he).trans (hp j).2.2.1)
  let turn (i : Fin n) : ContractedTurn G :=
    { incoming := d (i-1), outgoing := d i
      same := by simpa [d,sub_add_cancel] using ((hp (i-1)).2.1.trans
        (show (v ((i-1)+1)).1 = (d i).startPort.block by rw [sub_add_cancel]; exact (hp i).1.symm))
      distinct := by
        intro he
        have h := hdi he
        have heq : i + 1 = i := (congrArg (fun a : Fin n => a + 1) h.symm).trans (sub_add_cancel i 1)
        have hzero : (1 : Fin n) = 0 := by apply add_left_cancel (a := i); simpa using heq
        have hv := congrArg Fin.val hzero
        have h₁ := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (show 1 < n by omega))
        change (1 : Fin n).val = 0 at hv
        omega }
  let C : ContractedTour G :=
    { turns := List.ofFn turn
      vertices := by
        rw [List.map_ofFn,List.nodup_ofFn]
        intro i j he
        exact hinj (Subtype.ext (((hp i).1.symm.trans he).trans (hp j).1))
      edges := by rw [List.map_ofFn,List.nodup_ofFn]; exact hdi
      joined := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hlt : i+1 < n := by simpa using hi
        simp only [List.getElem_ofFn]
        change d ⟨i,_⟩ = d (⟨i+1,hlt⟩-1)
        rw [←next_index hn hlt,add_sub_cancel_right]
      wrap := by
        intro a ha b hb
        have hne : List.ofFn turn ≠ [] := by simp [NeZero.ne n]
        rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn] at ha
        rw [List.head?_eq_some_head hne,List.head_ofFn] at hb
        obtain rfl := Option.mem_some_iff.mp ha
        obtain rfl := Option.mem_some_iff.mp hb
        change d ⟨n-1,_⟩ = d (0-1)
        rw [←last_index hn,add_sub_cancel_right] }
  let weight (i : Fin n) := bottomWeight hf s((v i).1,(v (i+1)).1)
  have htotal : (C.turns.map fun t => contractedWeight hf t.outgoing.edge).sum =
      (List.ofFn weight).sum := by
    apply congrArg List.sum
    rw [show C.turns = List.ofFn turn from rfl,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (hp i).2.2.2)
  exact ⟨C, List.length_ofFn, fun i => ⟨turn i, List.mem_ofFn.mpr ⟨i,rfl⟩, (hp i).1⟩, htotal⟩

/-- Uniform lifting directly on cyclic sequences of distinct vertices of
the simple bottom graph. One fixed selector of actual parallel-edge
identities gives one fixed undirected weight per adjacent pair. -/
theorem simpleBottom_lifts_indexed (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → contractedVertices G)
    (hinj : Function.Injective v) (hstep : ∀ i, (simpleBottom G).Adj (v i) (v (i+1))) :
    HasCycleLength G (List.ofFn (fun i => bottomWeight hf s((v i).1,(v (i+1)).1))).sum := by
  classical
  obtain ⟨C,_,_,htotal⟩ := indexed_bottom_tour hf hn v hinj hstep
  let weight (i : Fin n) := bottomWeight hf s((v i).1,(v (i+1)).1)
  have lower : ∀ xs : List ℕ, (∀ w ∈ xs, 1 ≤ w) → xs.length ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hb
      have hx := hb x (by simp)
      have hs := ih (fun z h => hb z (by simp [h]))
      simp only [List.length_cons,List.sum_cons]
      omega
  have hlen := lower (List.ofFn weight) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    have := bottomWeight_spec hf s((v i).1,(v (i+1)).1)
    change 1 ≤ bottomWeight hf _
    omega)
  rw [List.length_ofFn] at hlen
  change _ = (List.ofFn weight).sum at htotal
  exact htotal ▸ every_contractedTour_lifts hf hlo C (by omega)

private theorem walk_edge_at {X : Type*} {H : SimpleGraph X} {u v : X}
    (p : H.Walk u v) (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i,p.getVert (i+1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h q ih =>
    cases i with
    | zero => simp [Walk.edges_cons,Walk.getVert_cons_succ]
    | succ j =>
      exact ih j (by simpa [Walk.edges_cons] using hi)

/-- The ordinary mathlib closed-walk entry point. This one fixed edge weight
works simultaneously for all simple cycles of the actual bottom graph. -/
theorem simpleBottom_lifts_cycle (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    {u : contractedVertices G} (p : (simpleBottom G).Walk u u) (hc : p.IsCycle) :
    HasCycleLength G (p.edges.map fun e => bottomWeight hf (e.map Subtype.val)).sum := by
  have hn := hc.three_le_length
  letI : NeZero p.length := ⟨by omega⟩
  let v (i : Fin p.length) := p.getVert i.val
  have hi : Function.Injective v := by
    intro a b he
    apply Fin.ext
    exact hc.getVert_injOn' (by have := a.isLt; change a.val ≤ p.length - 1; omega)
      (by have := b.isLt; change b.val ≤ p.length - 1; omega) he
  have hv (i : Fin p.length) : v (i+1) = p.getVert (i.val+1) := by
    by_cases hlt : i.val+1 < p.length
    · rw [show i+1 = ⟨i.val+1,hlt⟩ from next_index hn hlt]
    · have he : i.val+1 = p.length := by have := i.isLt; omega
      have hil : i = ⟨p.length-1,by omega⟩ := Fin.ext (show i.val = p.length-1 by omega)
      rw [he,hil,last_index hn,Walk.getVert_length]
      exact p.getVert_zero
  have h := simpleBottom_lifts_indexed hf hlo hn v hi
    (fun i => hv i ▸ p.adj_getVert_succ i.isLt)
  suffices heq : p.edges.map (fun e => bottomWeight hf (e.map Subtype.val)) =
      List.ofFn (fun i => bottomWeight hf s((v i).1,(v (i+1)).1)) by simpa only [heq] using h
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hlt : i < p.length := by simpa using hi₂
    simp only [List.getElem_map,List.getElem_ofFn,walk_edge_at,Sym2.map_pair_eq]
    rw [hv ⟨i,hlt⟩]

end Erdos64.HighEvenGirth

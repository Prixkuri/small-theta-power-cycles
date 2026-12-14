import Erdos64.SmallThetaBranching
import Erdos64.CycleDeletion
import Erdos64.OrdinaryGirth
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace Erdos64.Theta.Logarithmic

open SimpleGraph

namespace WalkProjection
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {H : SimpleGraph I}
variable (f : V → I) (step : ∀ {x y}, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))

/-- Collapse within-component edges, retaining exactly the crossing edges. -/
noncomputable def project {x y : V} (w : G.Walk x y) : H.Walk (f x) (f y) :=
  match w with
  | .nil => .nil
  | @Walk.cons _ _ x y _ e w =>
    if h : f x = f y then (project w).copy h.symm rfl
      else .cons ((step e).resolve_left h) (project w)

private theorem project_edges {x y : V} (w : G.Walk x y) :
    (project f step w).edges =
      (w.edges.filter fun e ↦ decide (¬ (e.map f).IsDiag)).map (Sym2.map f) := by
  classical
  induction w with
  | nil => rfl
  | @cons x y z e w ih =>
    by_cases h : f x = f y
    · simp [project, h, ih, Sym2.map_pair_eq]
    · simp [project, h, ih, Sym2.map_pair_eq]

/-- The projected walk is a trail if no two crossing edges have the same image. -/
theorem project_isTrail
    (unique : ∀ ⦃e d⦄, e ∈ G.edgeSet → d ∈ G.edgeSet → ¬ (e.map f).IsDiag →
      e.map f = d.map f → e = d)
    {x y : V} {w : G.Walk x y} (trail : w.IsTrail) : (project f step w).IsTrail := by
  rw [Walk.isTrail_def, project_edges]
  apply List.Nodup.map_on
  · intro e he d hd eq
    have he' := List.mem_filter.mp he
    exact unique (w.edges_subset_edgeSet he'.1)
      (w.edges_subset_edgeSet (List.mem_filter.mp hd).1) (of_decide_eq_true he'.2) eq
  · exact trail.edges_nodup.filter _

theorem project_length_le {x y : V} (w : G.Walk x y) :
    (project f step w).length ≤ w.length := by
  rw [← Walk.length_edges, project_edges, List.length_map]
  exact (List.length_filter_le ..).trans_eq w.length_edges

theorem stays_of_project_nil {x y : V} (w : G.Walk x y)
    (empty : (project f step w).length = 0) : ∀ v ∈ w.support, f v = f x := by
  classical
  induction w with
  | nil => simp
  | @cons x y z e w ih =>
    by_cases h : f x = f y
    · have zero : (project f step w).length = 0 := by simpa [project, h] using empty
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact (ih zero v hv).trans h.symm
    · simp [project, h] at empty

end WalkProjection

private theorem length_ge_of_closed_trail {I : Type*} {H : SimpleGraph I} {g : ℕ}
    (girth : (g : ℕ∞) ≤ H.egirth) {x : I} (w : H.Walk x x)
    (trail : w.IsTrail) (nonempty : 0 < w.length) : g ≤ w.length := by
  cases w with
  | nil => simp at nonempty
  | @cons _ y _ edge rest =>
    classical
    have avoid := (Walk.cons_isTrail_iff edge rest).mp trail |>.2
    have simple : (Walk.cons edge rest.toPath).IsCycle := by
      apply Path.cons_isCycle
      exact fun h ↦ avoid (Walk.edges_toPath_subset rest h)
    have lower := SimpleGraph.le_egirth.mp girth _ _ simple
    exact (ENat.coe_le_coe.mp lower).trans (by
      simpa using Nat.add_le_add_right (Walk.length_bypass_le rest) 1)

open private step from Erdos64.SmallThetaFactors

private def base124 : SimpleGraph (Fin 6) where
  Adj := step SmallShape.arms124
  symm := by
    have check : ∀ x y : Fin 6, step .arms124 x y → step .arms124 y x := by decide
    exact fun _ _ ↦ check _ _
  loopless := by
    have check : ∀ x : Fin 6, ¬ step .arms124 x x := by decide
    exact check

private instance : DecidableRel base124.Adj := fun x y ↦
  inferInstanceAs (Decidable (step SmallShape.arms124 x y))

private def baseArm (i : Fin 3) : base124.Walk 0 1 :=
  ![Walk.cons (by decide) .nil,
    Walk.cons (v := 2) (by decide) (Walk.cons (by decide) .nil),
    Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
      (Walk.cons (v := 5) (by decide) (Walk.cons (by decide) .nil)))] i

private def baseTheta : Theta base124 where
  left := 0
  right := 1
  distinct := by decide
  route := baseArm
  simple := by
    intro i
    fin_cases i <;> exact (Walk.isPath_def _).mpr (by decide)
  edges := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | rw [List.disjoint_left]; simp [baseArm, Walk.edges_cons]
  meet := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | decide

private theorem base_covers : ∀ p : Fin 6, ∃ i : Fin 3, p ∈ (baseArm i).support := by
  decide

private theorem base_ports (p : Fin 6) : baseTheta.IsPort p ↔ 2 ≤ p.val := by
  change ((∃ i, p ∈ (baseArm i).support) ∧ p ≠ 0 ∧ p ≠ 1) ↔ _
  simp only [base_covers p, true_and]
  revert p
  decide

section Expansion

variable {I : Type*} {H : SimpleGraph I} (number : ∀ i, H.neighborSet i ≃ Fin 4)

private def cross (x y : I × Fin 6) : Prop :=
  ∃ h : H.Adj x.1 y.1, x.2 = ordinaryLabel (number x.1 ⟨y.1, h⟩) ∧
    y.2 = ordinaryLabel (number y.1 ⟨x.1, h.symm⟩)

/-- Replace each vertex of a four-regular graph by a six-vertex theta, and
attach each original edge to its two numbered ports. -/
def thetaExpansion : SimpleGraph (I × Fin 6) where
  Adj x y := (x.1 = y.1 ∧ base124.Adj x.2 y.2) ∨ cross number x y
  symm := by
    rintro x y (⟨eq, e⟩ | ⟨h, hx, hy⟩)
    · exact Or.inl ⟨eq.symm, e.symm⟩
    · exact Or.inr ⟨h.symm, hy, hx⟩
  loopless := by
    rintro x (⟨_, e⟩ | ⟨h, _, _⟩)
    · exact e.ne rfl
    · exact h.ne rfl

private def fiberHom (i : I) : base124 →g thetaExpansion number where
  toFun p := (i, p)
  map_rel' h := Or.inl ⟨rfl, h⟩

/-- The original theta pieces, with the existing `Theta` interface. -/
def expansionTheta (i : I) : Theta (thetaExpansion number) where
  left := (i, 0)
  right := (i, 1)
  distinct := fun eq ↦ (by decide : (0 : Fin 6) ≠ 1) (congrArg Prod.snd eq)
  route j := (baseArm j).map (fiberHom number i)
  simple j := Walk.map_isPath_of_injective (fun _ _ eq ↦ congrArg Prod.snd eq) (baseTheta.simple j)
  edges := by
    intro j k ne e hj hk
    rw [Walk.edges_map] at hj hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hk
    have ab : b = a := Sym2.map.injective (fun _ _ h ↦ congrArg Prod.snd h) eq
    exact baseTheta.edges j k ne ha (ab ▸ hb)
  meet := by
    intro j k ne x hj hk
    rw [Walk.support_map] at hj hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp hk
    have eq' : q = p := congrArg Prod.snd eq
    rcases baseTheta.meet j k ne p hp (eq' ▸ hq) with hp | hp
    · exact Or.inl (congrArg (fun p ↦ (i, p)) hp)
    · exact Or.inr (congrArg (fun p ↦ (i, p)) hp)

private theorem expansion_mem {i : I} {x : I × Fin 6}
    (h : x ∈ (expansionTheta number i).vertices) : x.1 = i := by
  obtain ⟨j, hj⟩ := h
  change x ∈ ((baseArm j).map (fiberHom number i)).support at hj
  rw [Walk.support_map] at hj
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
  rfl

private theorem expansion_port (i : I) (p : Fin 6) :
    (expansionTheta number i).IsPort (i, p) ↔ 2 ≤ p.val := by
  rw [← base_ports p]
  change ((∃ j, (i, p) ∈ ((baseArm j).map (fiberHom number i)).support) ∧
    (i, p) ≠ (i, 0) ∧ (i, p) ≠ (i, 1)) ↔ _
  simp [Walk.support_map, List.mem_map, fiberHom, IsPort, vertices, baseTheta]

/-- The intercomponent edges are a perfect matching of the physical ports. -/
def expansionMatching : (thetaExpansion number).Subgraph where
  verts := {x | 2 ≤ x.2.val}
  Adj := cross number
  adj_sub := Or.inr
  edge_vert := by
    rintro x y ⟨e,hx,_⟩
    change 2 ≤ x.2.val
    rw [hx]
    change 2 ≤ _ + 2
    omega
  symm := by
    rintro x y ⟨e,hx,hy⟩
    exact ⟨e.symm,hy,hx⟩

theorem expansion_matching : IsPortPerfectMatching (expansionTheta number)
    (expansionMatching number) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,p⟩ hp
    change 2 ≤ p.val at hp
    let q : Fin 4 := ⟨p.val - 2, by omega⟩
    have pq : ordinaryLabel q = p := Fin.ext (by change p.val - 2 + 2 = _; omega)
    let v := (number i).symm q
    have vv : H.Adj i v.val := v.property
    have e : number i v = q := (number i).apply_symm_apply q
    refine ⟨(v.val, ordinaryLabel (number v.val ⟨i, vv.symm⟩)),
      ⟨vv, (congrArg ordinaryLabel e).trans pq |>.symm, rfl⟩, ?_⟩
    rintro ⟨j,r⟩ ⟨adj, port, other⟩
    have eq : number i ⟨j, adj⟩ = q := by
      have h := congrArg Fin.val (port.symm.trans pq.symm)
      exact Fin.ext (Nat.add_right_cancel h)
    have jv : j = v.val := congrArg Subtype.val ((number i).injective (eq.trans e.symm))
    subst j
    exact Prod.ext rfl other
  · rintro ⟨i,p⟩
    constructor
    · exact fun h ↦ ⟨i, (expansion_port number i p).mpr h⟩
    · rintro ⟨j,h⟩
      have eq : i = j := expansion_mem number h.1
      subst j
      exact (expansion_port number i p).mp h
  · intro x y edge i j he
    have hx := (expansionTheta number i).route j |>.fst_mem_support_of_mem_edges he
    have hy := (expansionTheta number i).route j |>.snd_mem_support_of_mem_edges he
    obtain ⟨e, _, _⟩ := edge
    exact e.ne ((expansion_mem number ⟨j,hx⟩).trans (expansion_mem number ⟨j,hy⟩).symm)

private theorem expansion_projection {x y : I × Fin 6} (e : (thetaExpansion number).Adj x y) :
    x.1 = y.1 ∨ H.Adj x.1 y.1 :=
  e.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.choose)

private theorem expansion_projection_unique {e d : Sym2 (I × Fin 6)}
    (he : e ∈ (thetaExpansion number).edgeSet) (hd : d ∈ (thetaExpansion number).edgeSet)
    (notDiag : ¬ (e.map Prod.fst).IsDiag) (eq : e.map Prod.fst = d.map Prod.fst) :
    e = d := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    induction d using Sym2.inductionOn with
    | hf a b =>
      rw [Sym2.map_pair_eq, Sym2.mk_isDiag_iff] at notDiag
      rw [Sym2.map_pair_eq, Sym2.map_pair_eq, Sym2.mk_eq_mk_iff] at eq
      have same {a b : I × Fin 6} (ax : x.1 = a.1) (by' : y.1 = b.1)
          (h : (thetaExpansion number).Adj a b) : s(x,y) = s(a,b) := by
        have h₁ := (he : (thetaExpansion number).Adj x y)
        obtain ⟨e, ex, ey⟩ := h₁.resolve_left (fun h ↦ notDiag h.1)
        obtain ⟨f, fa, fb⟩ := h.resolve_left (fun h ↦ notDiag (ax.trans (h.1.trans by'.symm)))
        rcases x with ⟨i,p⟩
        rcases y with ⟨j,q⟩
        rcases a with ⟨i',p'⟩
        rcases b with ⟨j',q'⟩
        change i = i' at ax
        change j = j' at by'
        subst i'
        subst j'
        exact congrArg₂ (fun p q : Fin 6 ↦ s((i,p),(j,q)))
          (ex.trans fa.symm) (ey.trans fb.symm)
      rcases eq with eq | eq
      · exact same (congrArg (fun v : I × I ↦ v.1) eq)
          (congrArg (fun v : I × I ↦ v.2) eq) hd
      · exact (same (congrArg (fun v : I × I ↦ v.1) eq)
          (congrArg (fun v : I × I ↦ v.2) eq)
          ((hd : (thetaExpansion number).Adj a b).symm)).trans Sym2.eq_swap

/-- Every power cycle in the expansion is at least as long as the
extended girth bound for the underlying four-regular graph. -/
theorem expansion_power_cycle_ge {g k : ℕ} (girth : (g : ℕ∞) ≤ H.egirth) (hk : 2 ≤ k)
    (power : HasCycleLength (thetaExpansion number) (2^k)) : g ≤ 2^k := by
  classical
  obtain ⟨x, w, cycle, len⟩ := power
  let projected := WalkProjection.project Prod.fst (expansion_projection number) w
  by_cases empty : projected.length = 0
  · have fiber := WalkProjection.stays_of_project_nil Prod.fst (expansion_projection number) w empty
    have inj : Function.Injective (fun j : Fin w.length ↦ (w.getVert j.val).2) := by
      intro i j eq
      apply Fin.ext
      apply cycle.getVert_injOn'
      · simpa only [Set.mem_setOf_eq] using Nat.le_sub_one_of_lt i.isLt
      · simpa only [Set.mem_setOf_eq] using Nat.le_sub_one_of_lt j.isLt
      · exact Prod.ext ((fiber _ (w.getVert_mem_support _)).trans
          (fiber _ (w.getVert_mem_support _)).symm) eq
    have size : w.length ≤ 6 := by simpa using Fintype.card_le_of_injective _ inj
    have k2 : k = 2 := by
      by_contra! ne
      have large : 3 ≤ k := by omega
      have : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) large
      omega
    have four : w.length = 4 := by simpa [k2] using len
    have imposs : ∀ a b c d : Fin 6, a ≠ c → b ≠ d →
        base124.Adj a b → base124.Adj b c → base124.Adj c d → base124.Adj d a → False := by
      decide
    have adj (i : ℕ) (hi : i < 4) : base124.Adj (w.getVert i).2 (w.getVert (i+1)).2 := by
      have e := w.adj_getVert_succ (four.symm ▸ hi)
      have same := (fiber _ (w.getVert_mem_support i)).trans
        (fiber _ (w.getVert_mem_support (i+1))).symm
      exact (e.resolve_right (fun h ↦ h.choose.ne same)).2
    have distinct {i j : ℕ} (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
        (w.getVert i).2 ≠ (w.getVert j).2 := fun eq ↦
      ne (congrArg Fin.val (inj (a₁ := ⟨i, four.symm ▸ hi⟩) (a₂ := ⟨j, four.symm ▸ hj⟩) eq))
    exfalso
    apply imposs _ _ _ _ (distinct (i := 0) (j := 2) (by decide) (by decide) (by decide))
      (distinct (i := 1) (j := 3) (by decide) (by decide) (by decide))
      (adj 0 (by decide)) (adj 1 (by decide)) (adj 2 (by decide))
    simpa only [show 3 + 1 = 4 by decide, ← four, Walk.getVert_length, Walk.getVert_zero]
      using adj 3 (by decide)
  · have trail : projected.IsTrail :=
      WalkProjection.project_isTrail Prod.fst (expansion_projection number)
        (fun _ _ he hd off eq ↦ expansion_projection_unique number he hd off eq) cycle.isTrail
    exact (length_ge_of_closed_trail girth projected trail (Nat.pos_of_ne_zero empty)).trans
      (len ▸ WalkProjection.project_length_le Prod.fst (expansion_projection number) w)

/-- Given a four-regular graph of girth at least `g`, the expansion is an actual
`124` factor with a new perfect matching, with no power cycle shorter than `g`. -/
theorem exists_124_factor_of_four_regular [Fintype I] (H : SimpleGraph I) [DecidableRel H.Adj]
    {g : ℕ} (regular : H.IsRegularOfDegree 4) (girth : (g : ℕ∞) ≤ H.egirth) :
    ∃ (G : SimpleGraph (I × Fin 6)) (T : I → Theta G) (M : G.Subgraph),
      (∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices) ∧
      (∀ x, ∃ i, x ∈ (T i).vertices) ∧
      (∀ i k, ((T i).route k).length = SmallShape.arms124.armLength k) ∧
      IsPortPerfectMatching T M ∧ (∀ k ≥ 2, HasCycleLength G (2^k) → g ≤ 2^k) := by
  classical
  let number (i : I) : H.neighborSet i ≃ Fin 4 :=
    Fintype.equivFinOfCardEq ((H.card_neighborSet_eq_degree i).trans (regular i))
  refine ⟨thetaExpansion number, expansionTheta number, expansionMatching number,
    ?_, ?_, ?_, expansion_matching number, fun _ ↦ expansion_power_cycle_ge number girth⟩
  · intro i j ne
    exact Set.disjoint_left.mpr (fun _ hi hj ↦
      ne ((expansion_mem number hi).symm.trans (expansion_mem number hj)))
  · rintro ⟨i,p⟩
    obtain ⟨j, hj⟩ := base_covers p
    refine ⟨i,j,?_⟩
    change (i,p) ∈ ((baseArm j).map (fiberHom number i)).support
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨p,hj,rfl⟩
  · intro i k
    change ((baseArm k).map (fiberHom number i)).length = _
    rw [Walk.length_map]
    have h : ∀ k, (baseArm k).length = SmallShape.arms124.armLength k := by decide
    exact h k

end Expansion

section GirthConstruction

open scoped Finset Classical
open private cycle_starting_with_edge from Erdos64.CycleDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def branchBudget : ℕ → ℕ
  | 0 => 1
  | r+1 => 1 + 3 * branchBudget r

private theorem branchBudget_bound (r : ℕ) : 2 * branchBudget r + 1 = 3^(r+1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [branchBudget, pow_succ]
    omega

private def awayBall (prev x : V) : ℕ → Finset V
  | 0 => {x}
  | r+1 => insert x (((G.neighborFinset x).erase prev).biUnion
      fun y ↦ awayBall x y r)

private def rootBall (x : V) (r : ℕ) : Finset V :=
  insert x ((G.neighborFinset x).biUnion fun y ↦ awayBall G x y r)

private theorem awayBall_card (deg : ∀ x, G.degree x ≤ 4) (prev x : V)
    (edge : G.Adj x prev) (r : ℕ) : #(awayBall G prev x r) ≤ branchBudget r := by
  induction r generalizing prev x with
  | zero => simp [awayBall, branchBudget]
  | succ r ih =>
    have count : #((G.neighborFinset x).erase prev) ≤ 3 := by
      rw [Finset.card_erase_of_mem (G.mem_neighborFinset x prev |>.mpr edge)]
      have := deg x
      rw [G.card_neighborFinset_eq_degree]
      omega
    rw [awayBall, branchBudget]
    apply (Finset.card_insert_le _ _).trans
    rw [Nat.add_comm 1]
    apply Nat.add_le_add_right
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _y ∈ (G.neighborFinset x).erase prev, branchBudget r :=
        Finset.sum_le_sum (fun y hy ↦ ih x y
          ((G.mem_neighborFinset x y).mp (Finset.mem_of_mem_erase hy)).symm)
      _ ≤ 3 * branchBudget r := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ count

private theorem rootBall_card (deg : ∀ x, G.degree x ≤ 4) (x : V) (r : ℕ) :
    #(rootBall G x r) ≤ 1 + 4 * branchBudget r := by
  unfold rootBall
  apply (Finset.card_insert_le _ _).trans
  rw [Nat.add_comm 1]
  apply Nat.add_le_add_right
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _y ∈ G.neighborFinset x, branchBudget r :=
      Finset.sum_le_sum (fun y hy ↦ awayBall_card G deg x y
        ((G.mem_neighborFinset x y).mp hy).symm r)
    _ ≤ 4 * branchBudget r := by
      simp only [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (deg x)

private theorem mem_awayBall_of_path {prev x z : V} (p : G.Walk x z) (path : p.IsPath)
    (avoid : prev ∉ p.support) {r : ℕ} (len : p.length ≤ r) :
    z ∈ awayBall G prev x r := by
  induction p generalizing prev r with
  | nil => cases r <;> simp [awayBall]
  | @cons x y z edge p ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      have yne : y ≠ prev := fun eq ↦ avoid (eq ▸ Walk.snd_mem_support_of_mem_edges
        (Walk.cons edge p) (by simp : s(x,y) ∈ (Walk.cons edge p).edges))
      have fresh : x ∉ p.support := by
        have h := path.support_nodup
        exact (List.nodup_cons.mp h).1
      have hy := ih (Walk.IsPath.of_cons path) fresh (by simpa using len)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_erase.mpr ⟨yne, (G.mem_neighborFinset x y).mpr edge⟩, hy⟩)

private theorem mem_rootBall_of_walk {x z : V} (p : G.Walk x z) {r : ℕ}
    (len : p.length ≤ r+1) : z ∈ rootBall G x r := by
  classical
  have path := p.toPath.property
  have short : (p.toPath : G.Walk x z).length ≤ r+1 := (Walk.length_bypass_le p).trans len
  generalize h : (p.toPath : G.Walk x z) = q at path short
  cases q with
  | nil => exact Finset.mem_insert_self _ _
  | @cons x y z edge tail =>
    have fresh := (List.nodup_cons.mp path.support_nodup).1
    have mem := mem_awayBall_of_path G tail (Walk.IsPath.of_cons path) fresh (by simpa using short)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨y, (G.mem_neighborFinset x y).mpr edge, mem⟩)

private theorem far_vertex (deg : ∀ x, G.degree x ≤ 4) (n : ℕ)
    (size : 2 * (1 + 4 * branchBudget n) < Fintype.card V) (x y : V) :
    ∃ a : V, (∀ p : G.Walk x a, n+1 < p.length) ∧
      (∀ p : G.Walk y a, n+1 < p.length) := by
  have small := (Finset.card_union_le (rootBall G x n) (rootBall G y n)).trans
    (Nat.add_le_add (rootBall_card G deg x n) (rootBall_card G deg y n))
  have notAll : rootBall G x n ∪ rootBall G y n ≠ Finset.univ := by
    intro eq
    rw [eq, Finset.card_univ] at small
    omega
  have existsOutside : ∃ a, a ∉ rootBall G x n ∪ rootBall G y n := by
    by_contra! all
    exact notAll (Finset.eq_univ_of_forall all)
  obtain ⟨a, ha⟩ := existsOutside
  refine ⟨a, ?_, ?_⟩
  · intro p
    by_contra! short
    exact ha (Finset.mem_union_left _ (mem_rootBall_of_walk G p short))
  · intro p
    by_contra! short
    exact ha (Finset.mem_union_right _ (mem_rootBall_of_walk G p short))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem split_at_edge {x y : V} (p : G.Walk x y) {d : Sym2 V} (hd : d ∈ p.edges) :
    ∃ (a b : V) (h : G.Adj a b) (pre : G.Walk x a) (post : G.Walk b y),
      s(a,b) = d ∧ p = pre.append (.cons h post) := by
  induction p with
  | nil => simp at hd
  | @cons x z y e p ih =>
    rcases List.mem_cons.mp hd with eq | mem
    · exact ⟨x,z,e,.nil,p,eq.symm,rfl⟩
    · obtain ⟨a,b,h,pre,post,eq,rfl⟩ := ih mem
      exact ⟨a,b,h,.cons e pre,post,eq,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem keep_from_sup_edge {s t u v : V} (w : (G ⊔ edge s t).Walk u v)
    (avoid : s(s,t) ∉ w.edges) : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e he
    have orig := w.edges_subset_edgeSet he
    rw [edgeSet_sup] at orig
    rcases orig with h | h
    · exact h
    · by_cases same : s = t
      · simp [same] at h
      · rw [edge_edgeSet_of_ne same, Set.mem_singleton_iff] at h
        exact (avoid (h ▸ he)).elim

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem closed_after_new_edge {s t : V} {g : ℕ}
    (girth : (g : ℕ∞) ≤ G.egirth)
    (far : ∀ p : G.Walk t s, g ≤ p.length + 1) :
    (g : ℕ∞) ≤ (G ⊔ edge s t).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro w c hc
  by_cases h : s(s,t) ∈ c.edges
  · obtain ⟨d, hd, snd, perm⟩ := cycle_starting_with_edge c hc h
    have len : d.length = c.length := by simpa only [Walk.length_edges] using perm.length_eq
    cases d with
    | nil => exact (hd.not_nil Walk.Nil.nil).elim
    | @cons _ z _ adj rest =>
      rw [Walk.snd_cons] at snd
      subst z
      have avoid := (Walk.cons_isTrail_iff adj rest).mp hd.isTrail |>.2
      have bound := far (rest.transfer G (keep_from_sup_edge G rest avoid))
      rw [Walk.length_transfer] at bound
      exact ENat.coe_le_coe.mpr (len ▸ bound)
  · have keep := keep_from_sup_edge G c h
    simpa only [Walk.length_transfer] using
      SimpleGraph.le_egirth.mp girth _ (c.transfer G keep) (hc.transfer keep)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem deleted_edge_walk_long {a b : V} {g : ℕ}
    (girth : (g : ℕ∞) ≤ G.egirth) (ab : G.Adj a b)
    (w : (G.deleteEdges {s(a,b)}).Walk b a) : g ≤ w.length + 1 := by
  classical
  let p := w.mapLe (G.deleteEdges_le {s(a,b)})
  have absent : s(a,b) ∉ p.edges := by
    intro hm
    have edge := w.edges_subset_edgeSet (by simpa [p, Walk.mapLe, Walk.edges_map] using hm)
    exact ((SimpleGraph.edgeSet_deleteEdges _ ▸ edge).2) (by simp)
  have cycle : (Walk.cons ab p.toPath).IsCycle := by
    apply Path.cons_isCycle
    exact fun h ↦ absent (Walk.edges_toPath_subset p h)
  have low := ENat.coe_le_coe.mp (SimpleGraph.le_egirth.mp girth _ _ cycle)
  have bound := Walk.length_bypass_le p
  simpa [p, Walk.mapLe] using low.trans (Nat.add_le_add_right bound 1)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem switch_girth {x y a b : V} {g : ℕ} (girth : (g : ℕ∞) ≤ G.egirth)
    (ab : G.Adj a b) (farX : ∀ p : G.Walk b x, g ≤ p.length)
    (farY : ∀ p : G.Walk b y, g ≤ p.length)
    (farX' : ∀ p : G.Walk a x, g ≤ p.length) :
    (g : ℕ∞) ≤ ((G.deleteEdges {s(a,b)} ⊔ edge x a) ⊔ edge y b).egirth := by
  let D := G.deleteEdges {s(a,b)}
  have sub : D ≤ G := G.deleteEdges_le _
  have first : (g : ℕ∞) ≤ (D ⊔ edge x a).egirth :=
    closed_after_new_edge D (girth.trans (SimpleGraph.egirth_anti sub)) (fun p ↦ by
      have h := farX' (p.mapLe sub)
      rw [Walk.mapLe, Walk.length_map] at h
      omega)
  -- A short simple cycle through `yb` leaves a path from `b` to `y`.
  apply SimpleGraph.le_egirth.mpr
  intro v c cycle
  by_cases new : s(y,b) ∈ c.edges
  · obtain ⟨d, hd, snd, perm⟩ := cycle_starting_with_edge c cycle new
    have len : d.length = c.length := by simpa only [Walk.length_edges] using perm.length_eq
    cases d with
    | nil => exact (hd.not_nil Walk.Nil.nil).elim
    | @cons _ z _ adj rest =>
      rw [Walk.snd_cons] at snd
      subst z
      have avoid := (Walk.cons_isTrail_iff adj rest).mp hd.isTrail |>.2
      let keep := keep_from_sup_edge (D ⊔ edge x a) rest avoid
      let p := rest.transfer (D ⊔ edge x a) keep
      have path : p.IsTrail := by
        rw [Walk.isTrail_def, show p.edges = rest.edges from Walk.edges_transfer _ _]
        exact hd.isTrail.of_cons.edges_nodup
      suffices g ≤ p.length + 1 by
        have eq : p.length = rest.length := Walk.length_transfer _ _
        apply ENat.coe_le_coe.mpr
        rwa [← len, Walk.length_cons, ← eq]
      revert path
      generalize p = p'
      intro path
      by_cases used : s(x,a) ∈ p'.edges
      · obtain ⟨u,w,h,pre,post,ends,rfl⟩ := split_at_edge _ p' used
        have nodup := path.edges_nodup
        rw [Walk.edges_append, Walk.edges_cons, List.nodup_append'] at nodup
        have noPre : s(x,a) ∉ pre.edges := fun hpre ↦
          nodup.2.2 hpre (List.mem_cons.mpr (Or.inl ends.symm))
        rw [Sym2.mk_eq_mk_iff] at ends
        rcases ends with eq | eq
        · have ux : u = x := congrArg Prod.fst eq
          subst u
          have lower := farX ((pre.transfer D (keep_from_sup_edge D pre noPre)).mapLe sub)
          rw [Walk.mapLe, Walk.length_map, Walk.length_transfer] at lower
          simp only [Walk.length_append, Walk.length_cons]
          omega
        · have ua : u = a := congrArg Prod.fst eq
          subst u
          have lower := deleted_edge_walk_long G girth ab
            (pre.transfer D (keep_from_sup_edge D pre noPre))
          rw [Walk.length_transfer] at lower
          simp only [Walk.length_append, Walk.length_cons]
          omega
      · have lb := farY ((p'.transfer D (keep_from_sup_edge D p' used)).mapLe sub)
        rw [Walk.mapLe, Walk.length_map, Walk.length_transfer] at lb
        omega
  · have keep := keep_from_sup_edge (D ⊔ edge x a) c new
    simpa only [Walk.length_transfer] using
      SimpleGraph.le_egirth.mp first _ (c.transfer _ keep) (cycle.transfer keep)

private theorem degree_add_edge {a b : V} (hne : a ≠ b) (fresh : ¬ G.Adj a b) (v : V) :
    (G ⊔ edge a b).degree v = G.degree v + if v = a ∨ v = b then 1 else 0 := by
  rw [← card_incidenceFinset_eq_degree, ← G.card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter, incidenceFinset_eq_filter, G.edgeFinset_sup_edge fresh hne,
    Finset.cons_eq_insert]
  have absent : s(a,b) ∉ G.edgeFinset := fun h ↦ fresh (SimpleGraph.mem_edgeFinset.mp h)
  by_cases h : v = a ∨ v = b
  · simp [Finset.filter_insert, Sym2.mem_iff, h, Finset.card_insert_of_notMem, absent]
  · simp [Finset.filter_insert, Sym2.mem_iff, h]

omit [Fintype V] [DecidableEq V] in
private theorem edge_count (A : SimpleGraph V) [Fintype A.edgeSet] :
    #A.edgeFinset = A.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card' _).symm

private theorem add_edge_count (A B : SimpleGraph V) {a b : V}
    (eq : B = A ⊔ edge a b) (hne : a ≠ b) (fresh : ¬ A.Adj a b) :
    B.edgeSet.ncard = A.edgeSet.ncard + 1 := by
  rw [← edge_count A, ← edge_count B]
  have es : B.edgeFinset = insert s(a,b) A.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, eq, edgeSet_sup, edge_edgeSet_of_ne hne,
      Finset.mem_insert, Set.mem_union, Set.mem_singleton_iff]
    exact or_comm
  exact es ▸ Finset.card_insert_of_notMem (fun h ↦ fresh (SimpleGraph.mem_edgeFinset.mp h))

private theorem degree_remove_edge {a b : V} (ab : G.Adj a b) (v : V) :
    (G.deleteEdges {s(a,b)}).degree v = G.degree v - if v = a ∨ v = b then 1 else 0 := by
  rw [← card_incidenceFinset_eq_degree, ← G.card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter, incidenceFinset_eq_filter]
  have edges : (G.deleteEdges {s(a,b)}).edgeFinset = G.edgeFinset.erase s(a,b) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_diff, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
    exact and_comm
  rw [edges, Finset.filter_erase]
  have mem : s(a,b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ab
  by_cases h : v = a ∨ v = b
  · have kept : s(a,b) ∈ G.edgeFinset.filter (v ∈ ·) :=
      Finset.mem_filter.mpr ⟨mem, Sym2.mem_iff.mpr h⟩
    simp [h, Finset.card_erase_of_mem kept]
  · have notKept : s(a,b) ∉ G.edgeFinset.filter (v ∈ ·) := by simp [Sym2.mem_iff, h]
    rw [Finset.erase_eq_of_notMem notKept]
    simp [h]

private theorem choose_deficits (cap : ∀ x, G.degree x ≤ 4) (notRegular : ¬ G.IsRegularOfDegree 4) :
    ∃ x y, G.degree x < 4 ∧ G.degree y < 4 ∧ (x = y → G.degree x ≤ 2) := by
  classical
  have existsDeficit : ∃ x, G.degree x < 4 := by
    by_contra! full
    exact notRegular (fun x ↦ (cap x).antisymm (full x))
  obtain ⟨x,hx⟩ := existsDeficit
  by_cases two : G.degree x ≤ 2
  · exact ⟨x,x,hx,hx,fun _ ↦ two⟩
  by_cases another : ∃ y, y ≠ x ∧ G.degree y < 4
  · obtain ⟨y,ne,hy⟩ := another
    exact ⟨x,y,hx,hy,fun eq ↦ (ne eq.symm).elim⟩
  have full : ∀ y ∈ (Finset.univ.erase x), G.degree y = 4 := by
    intro y hy
    have ne := (Finset.mem_erase.mp hy).1
    exact (cap y).antisymm (by by_contra! h; exact another ⟨y,ne,h⟩)
  have degreeSum := Finset.sum_erase_add Finset.univ (fun y ↦ G.degree y) (Finset.mem_univ x)
  have eqSum : ∑ y ∈ Finset.univ.erase x, G.degree y =
      ∑ _y ∈ Finset.univ.erase x, (4 : ℕ) := Finset.sum_congr rfl full
  have degreeX : G.degree x = 3 := by omega
  dsimp only at degreeSum
  rw [eqSum, Finset.sum_const, nsmul_eq_mul,
    degreeX, G.sum_degrees_eq_twice_card_edges] at degreeSum
  have mod := congrArg (· % 2) degreeSum
  simp [Nat.add_mod, Nat.mul_mod] at mod

private theorem extend_extremal {g : ℕ} (positive : 4 ≤ g)
    (size : 2 * (1 + 4 * branchBudget (g-1)) < Fintype.card V)
    (cap : ∀ x, G.degree x ≤ 4) (girth : (g : ℕ∞) ≤ G.egirth)
    (notRegular : ¬ G.IsRegularOfDegree 4) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), (∀ x, K.degree x ≤ 4) ∧
      (g : ℕ∞) ≤ K.egirth ∧ #G.edgeFinset < #K.edgeFinset := by
  classical
  obtain ⟨x,y,hx,hy,room⟩ := choose_deficits G cap notRegular
  obtain ⟨a,hax,hay⟩ := far_vertex G cap (g-1) size x y
  have radius : g-1+1 = g := by omega
  simp only [radius] at hax hay
  have noNear {z : V} (far : ∀ p : G.Walk z a, g < p.length) : z ≠ a ∧ ¬ G.Adj z a := by
    refine ⟨?_, fun adj ↦ by have h := far adj.toWalk; simp at h; omega⟩
    intro eq
    subst z
    have := far Walk.nil
    simp at this
  obtain ⟨xa, noXA⟩ := noNear hax
  obtain ⟨ya, noYA⟩ := noNear hay
  have fromA {z : V} (far : ∀ p : G.Walk z a, g < p.length) (p : G.Walk a z) :
      g ≤ p.length := by
    have := far p.reverse
    simp only [Walk.length_reverse] at this
    omega
  by_cases fullA : G.degree a = 4
  · obtain ⟨b,ab⟩ := (G.degree_pos_iff_exists_adj a).mp (by omega)
    have bx : b ≠ x := fun eq ↦ noXA (eq ▸ ab.symm)
    have by' : b ≠ y := fun eq ↦ noYA (eq ▸ ab.symm)
    have fromB {z : V} (far : ∀ p : G.Walk z a, g < p.length) (p : G.Walk b z) :
        g ≤ p.length := by
      have h := far ((Walk.cons ab p).reverse)
      simp only [Walk.length_reverse, Walk.length_cons] at h
      omega
    let D := G.deleteEdges {s(a,b)}
    let E := D ⊔ edge x a
    let K := E ⊔ edge y b
    have newX : ¬ D.Adj x a := fun h ↦ noXA (G.deleteEdges_le _ h)
    have newY : ¬ E.Adj y b := by
      rintro (h | h)
      · have small := fromB hay (G.deleteEdges_le _ h).symm.toWalk
        simp at small
        omega
      · rw [edge_adj] at h
        rcases h.1 with ⟨_, bA⟩ | ⟨yA, _⟩
        · exact ab.ne bA.symm
        · exact ya yA
    refine ⟨K, inferInstance, ?_, switch_girth G girth ab (fromB hax) (fromB hay) (fromA hax), ?_⟩
    · intro v
      change (E ⊔ edge y b).degree v ≤ 4
      rw [degree_add_edge E by'.symm newY]
      change (D ⊔ edge x a).degree v + _ ≤ _
      rw [degree_add_edge D xa newX]
      change (G.deleteEdges {s(a,b)}).degree v + _ + _ ≤ _
      rw [degree_remove_edge G ab]
      by_cases vx : v = x
      · subst v
        by_cases xy : x = y
        · have space := room xy
          subst y
          simp [xa, bx.symm]
          omega
        · simp [xa, bx.symm, xy]
          omega
      · by_cases vy : v = y
        · subst v
          simp [vx, ya, by'.symm]
          omega
        · by_cases va : v = a
          · subst v
            simp [vx, vy, ab.ne]
            omega
          · by_cases vb : v = b
            · subst v
              have := cap b
              simp [vx, vy, va]
              omega
            · simpa [vx, vy, va, vb] using cap v
    · have countE := add_edge_count D E rfl xa newX
      have countK := add_edge_count E K rfl by'.symm newY
      have mem : s(a,b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ab
      have countD : D.edgeSet.ncard + 1 = G.edgeSet.ncard := by
        rw [← edge_count D, ← edge_count G]
        have edges : D.edgeFinset = G.edgeFinset.erase s(a,b) := by
          ext e
          simp only [D, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_diff, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
          exact and_comm
        rw [edges]
        exact Finset.card_erase_add_one mem
      simp only [edge_count]
      omega
  · refine ⟨G ⊔ edge x a, inferInstance, ?_, ?_, ?_⟩
    · intro v
      rw [degree_add_edge G xa noXA]
      split
      · rename_i h
        rcases h with eq | eq
        · rw [eq]; omega
        · rw [eq]; have := cap a; omega
      · simpa using cap v
    · exact closed_after_new_edge G girth (fun p ↦ by have := fromA hax p; omega)
    · have count := add_edge_count G (G ⊔ edge x a) rfl xa noXA
      simp only [edge_count]
      omega

end GirthConstruction

/-- A four-regular graph of arbitrarily large girth exists on at most
`8 * 3^g` vertices. The proof maximizes edges and uses the two-edge switch. -/
theorem exists_four_regular_high_girth (g : ℕ) (hg : 4 ≤ g) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      g ≤ m ∧ m ≤ 8 * 3^g ∧ H.IsRegularOfDegree 4 ∧ (g : ℕ∞) ≤ H.egirth := by
  classical
  let m := 4 * (1 + 4 * branchBudget (g-1))
  have pos : 0 < m := by dsimp [m]; omega
  have upper : m ≤ 8 * 3^g := by
    have h := branchBudget_bound (g-1)
    rw [show g-1+1 = g by omega] at h
    dsimp [m]
    omega
  let good (H : SimpleGraph (Fin m)) := (∀ x, (H.neighborSet x).ncard ≤ 4) ∧
    (g : ℕ∞) ≤ H.egirth
  obtain ⟨H, inst, hH⟩ := (SimpleGraph.exists_isExtremal_iff_exists good).mpr
    ⟨⊥, by
      change (∀ x : Fin m, ((⊥ : SimpleGraph (Fin m)).neighborSet x).ncard ≤ 4) ∧
        (g : ℕ∞) ≤ (⊥ : SimpleGraph (Fin m)).egirth
      refine ⟨fun x ↦ ?_, by rw [egirth_bot]; exact le_top⟩
      rw [show ((⊥ : SimpleGraph (Fin m)).neighborSet x) = ∅ from by ext; simp]
      simp⟩
  have cap : ∀ x, H.degree x ≤ 4 := by
    intro x
    rw [← H.card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hH.1.1 x
  have regular : H.IsRegularOfDegree 4 := by
    by_contra non
    have size : 2 * (1 + 4 * branchBudget (g-1)) < Fintype.card (Fin m) := by
      simp only [Fintype.card_fin, m]
      omega
    obtain ⟨K, inst, capped, girth, more⟩ :=
      extend_extremal H hg size cap hH.1.2 non
    exact (not_lt_of_ge (hH.2 (G' := K) ⟨fun x ↦ by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, K.card_neighborSet_eq_degree]
      exact capped x, girth⟩)) more
  have : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  have acyclic : ¬ H.IsAcyclic := Erdos64.HighEvenGirth.not_acyclic_of_min_two
    (fun x ↦ (regular x).symm ▸ (by decide : 2 ≤ 4))
  obtain ⟨x,c,hc,_⟩ := H.exists_egirth_eq_length.mpr acyclic
  have hcsize : c.support.tail.toFinset.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ c.support.tail.toFinset
  have len : c.length ≤ m := by
    simpa only [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel] using hcsize
  exact ⟨m,H,inferInstance,(ENat.coe_le_coe.mp (SimpleGraph.le_egirth.mp hH.1.2 _ _ hc)).trans len,
    upper,regular,hH.1.2⟩

/-- Explicit family witnessing the logarithmic lower bound for `124` factors. -/
theorem exists_124_factor_with_power_cycle_lower_bound (g : ℕ) (hg : 4 ≤ g) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m × Fin 6)) (T : Fin m → Theta G) (M : G.Subgraph),
      g ≤ m ∧ m ≤ 8 * 3^g ∧ Nat.log 3 m ≤ g + 1 ∧
      (∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices) ∧
      (∀ x, ∃ i, x ∈ (T i).vertices) ∧
      (∀ i k, ((T i).route k).length = SmallShape.arms124.armLength k) ∧
      IsPortPerfectMatching T M ∧ HasPowerCycle G ∧
      (∀ k ≥ 2, HasCycleLength G (2^k) → g ≤ 2^k) := by
  obtain ⟨m,H,inst,lower,upper,regular,girth⟩ := exists_four_regular_high_girth g hg
  obtain ⟨G,T,M,apart,covers,lengths,matching,long⟩ :=
    exists_124_factor_of_four_regular H regular girth
  have pos : 0 < m := by omega
  have logBound : Nat.log 3 m ≤ g+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log_lt_iff_lt_pow (by decide : 1 < (3 : ℕ)) pos.ne').mpr
    change m < 3^(g+1+1)
    rw [show g+1+1 = 2+g by omega, pow_add]
    exact upper.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) _))
  have : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  obtain ⟨k,hk,cycle,_⟩ := logarithmic_power_cycle_of_124_factor T (fun _ ↦ Equiv.refl _)
    lengths apart matching
  exact ⟨m,G,T,M,lower,upper,logBound,apart,covers,lengths,matching,⟨k,hk,cycle⟩,long⟩

end Erdos64.Theta.Logarithmic

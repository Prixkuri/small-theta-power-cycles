import Erdos64.Stage

namespace Erdos64

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A Boolean marking of a cut induces an orientation-independent
predicate on edges. -/
def crossesCut (side : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => side u != side v, by
    intro u v
    change (side u != side v) = (side v != side u)
    cases hu : side u <;> cases hv : side v <;> rfl⟩

@[simp] theorem crossesCut_mk (side : V → Bool) (u v : V) :
    crossesCut side s(u, v) = (side u != side v) := rfl

/-- The parity of crossings of a walk is determined by its endpoints. -/
theorem walk_cut_parity (side : V → Bool) {u v : V} (p : G.Walk u v) :
    (p.edges.filter (crossesCut side)).length % 2 =
      if side u = side v then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    cases hu : side u <;> cases hw : side w <;> cases hv : side v <;>
      simp [Walk.edges_cons, hu, hw, hv] at ih ⊢ <;> omega

/-- A simple cycle uses zero or two edges of any cut of size at most
three. This is the cut calculation used by the substituted graphs in §5. -/
theorem cycle_crosses_small_cut_zero_or_two [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (side : V → Bool) {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (hsmall : (G.edgeFinset.filter (fun e => crossesCut side e = true)).card ≤ 3) :
    (p.edges.filter (crossesCut side)).length = 0 ∨
      (p.edges.filter (crossesCut side)).length = 2 := by
  have hsub : (p.edges.filter (crossesCut side)).toFinset ⊆
      G.edgeFinset.filter (fun e => crossesCut side e = true) := by
    intro e he
    obtain ⟨hmem, hcross⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hmem), hcross⟩
  have h := (Finset.card_le_card hsub).trans hsmall
  rw [List.toFinset_card_of_nodup (hp.edges_nodup.filter _)] at h
  have hpar := walk_cut_parity side p
  simp at hpar
  omega

end Erdos64

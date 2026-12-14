import Erdos64.HighEvenGirth
import Erdos64.Nonbacktracking

namespace Erdos64.Nonbacktracking

open scoped BigOperators ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Pairing an oriented edge with its reverse makes the adjacency quadratic form real. -/
private theorem dart_form_real (a : V → ℂ) :
    ((∑ d : G.Dart, conj (a d.fst) * a d.snd).re : ℂ) =
      ∑ d : G.Dart, conj (a d.fst) * a d.snd := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  let reverse : G.Dart ≃ G.Dart :=
    ⟨fun d => d.symm, fun d => d.symm, SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩
  apply Fintype.sum_equiv reverse
  intro d
  simp [reverse, mul_comm]

/-- The norm squared of a nonreal nonbacktracking eigenvalue is the
weighted mean of degree minus one, with vertex masses from its eigenvector. -/
theorem normSq_mul_vertex_mass {z : ℂ} (hz : z.im ≠ 0) (f : G.Dart → ℂ)
    (hf₀ : f ≠ 0) (hf : (matrix G).mulVec f = fun d => z * f d) :
    let a := vertexSum f
    0 < ∑ v, Complex.normSq (a v) ∧
      Complex.normSq z * (∑ v, Complex.normSq (a v)) =
        ∑ v, ((G.degree v : ℝ) - 1) * Complex.normSq (a v) := by
  let a := vertexSum f
  let mass := ∑ v, Complex.normSq (a v)
  let degreeMass := ∑ v, ((G.degree v : ℝ) - 1) * Complex.normSq (a v)
  let cross := ∑ d : G.Dart, conj (a d.fst) * a d.snd
  have hsq : z ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h | h <;> subst z <;> simp at hz
  have ha := vertexSum_ne_zero_of_eigenvector f z hsq hf₀ hf
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hm : 0 < mass := Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨v, Finset.mem_univ _, Complex.normSq_pos.mpr hv⟩
  have hc : (cross.re : ℂ) = cross := dart_form_real (G := G) a
  have hcross : (∑ v, conj (a v) * ∑ d ∈ outgoing G v, a d.snd) = cross := by
    calc
      _ = ∑ v, ∑ d ∈ outgoing G v, conj (a d.fst) * a d.snd := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => by rw [mem_outgoing.mp hd]
      _ = _ := Finset.sum_fiberwise Finset.univ _ _
  have hpoint (v : V) :
      z ^ 2 * (Complex.normSq (a v) : ℂ) -
        z * (conj (a v) * ∑ d ∈ outgoing G v, a d.snd) +
        ((((G.degree v : ℝ) - 1) * Complex.normSq (a v) : ℝ) : ℂ) = 0 := by
    have h := eigenvector_vertex f z hf v
    rw [card_outgoing] at h
    change (z ^ 2 - 1) * a v = z * (∑ d ∈ outgoing G v, a d.snd) - _ * a v at h
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination conj (a v) * h
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hpoint v)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, Finset.sum_const_zero, hcross] at hs
  change z ^ 2 * (mass : ℂ) - z * cross + (degreeMass : ℂ) = 0 at hs
  have hmc : (mass : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hroot : z ^ 2 - ((cross.re / mass : ℝ) : ℂ) * z +
      ((degreeMass / mass : ℝ) : ℂ) = 0 := by
    push_cast
    rw [hc]
    field_simp
    linear_combination hs
  exact ⟨hm, (eq_div_iff hm.ne').mp (HighEvenGirth.normSq_of_nonreal_quadratic_root hz hroot)⟩

/-- The nonreal spectrum bound in (F1), directly on the graph's dart matrix. -/
theorem normSq_le_two_of_nonreal_eigenvector (hdeg : ∀ v, G.degree v ≤ 3)
    {z : ℂ} (hz : z.im ≠ 0) (f : G.Dart → ℂ)
    (hf₀ : f ≠ 0) (hf : (matrix G).mulVec f = fun d => z * f d) :
    Complex.normSq z ≤ 2 := by
  obtain ⟨hm, he⟩ := normSq_mul_vertex_mass hz f hf₀ hf
  apply le_of_mul_le_mul_right _ hm
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have hd : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hdeg v
  exact mul_le_mul_of_nonneg_right (by linarith) (Complex.normSq_nonneg _)

end Erdos64.Nonbacktracking

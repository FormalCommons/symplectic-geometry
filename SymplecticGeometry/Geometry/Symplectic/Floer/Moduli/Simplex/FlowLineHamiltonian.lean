/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The Hamiltonian along a flow line on the simplex

On the cylinder of a Floer trajectory that follows a flow line `ℓ` on the simplex, a family `σ`
of Floer data gives the perturbation `K = G dt` with
`G (s, t) y = -σ.H (ℓ.curve s) t y`, in Tau Ceti's sign convention. This file names `G`,
`Floer.JHSimplex.flowLineHamiltonian σ ℓ`; the Floer equation on the cylinders of a trajectory,
the field `SymplecticGeometry.Floer.Trajectory.floerOperator_cylinder`, is stated with it. The
file proves the two properties of `G` that Tau Ceti's energy identity on a cylinder,
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`,
asks of the `dt` component of a perturbation: joint smoothness, and agreement with fixed
Hamiltonians for `s ≤ -c₀` and for `s ≥ c₀`. It also proves the joint smoothness, in `s` and the
point of `M`, of the other datum of the equation along `ℓ`, the structure `σ.J (ℓ.curve s)`.

## Main definitions

* `Floer.JHSimplex.flowLineHamiltonian σ ℓ`, the function `G` above.

## Main results

* `Floer.JHSimplex.contMDiff_flowLineHamiltonian`: `G` is smooth jointly in `(s, t)` and the
  point of `M`, from the joint smoothness of `σ.H` on the simplex and the smoothness of the flow
  line (`Floer.SimplexFlowLine.contDiff`).
* `Floer.JHSimplex.contMDiff_toEndomorphism_J_curve`: the endomorphisms
  `(σ.J (ℓ.curve s)).toEndomorphism y` of `T_y M` form a section of the bundle of endomorphisms
  of `TM` that is smooth jointly in `s` and `y`. It is the counterpart in the time `s` of
  `Floer.ThickenedTrajectory.Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`,
  in which the starting point of the line varies, and is proved the same way: from
  `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp` along `ℓ.curve`, then
  `TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt` and Mathlib's
  `contMDiffAt_hom_bundle`.
* `Floer.JHSimplex.contMDiff_hamiltonianVectorField_flowLineHamiltonian`: at each time, the
  Hamiltonian vector field of `G` is a smooth section of the tangent bundle, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField`.
* `Floer.JHSimplex.eventually_flowLineHamiltonian_eq_of_tendsto`: along any filter on which the
  points `(ℓ a).curve (s a)` of a family of flow lines tend to a vertex, `G` along `ℓ a` at
  `(s a, t)` is eventually minus the Hamiltonian of that vertex. The statements for one line at
  `s = ±∞` are its special cases.
* `Floer.JHSimplex.exists_flowLineHamiltonian_eq_neg_vertexH`: there is `c₀` such that
  `G (s, t)` is `-σ.vertexH ℓ.startVertex t` for `s ≤ -c₀` and `-σ.vertexH ℓ.endVertex t` for
  `c₀ ≤ s`, in the form of the hypotheses `hK₀`, `hK₁` of Tau Ceti's energy identity. It holds
  since the flow line tends to its vertices (`Floer.SimplexFlowLine.tendsto_curve_atBot`,
  `tendsto_curve_atTop`) and `σ.H` is constant near each vertex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

namespace JHSimplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- The **Hamiltonian along a flow line** `ℓ` on the simplex of a family `σ` of Floer data: the
function `G (s, t) y = -σ.H (ℓ.curve s) t y`. It is the `dt` component of the perturbation
`K = G dt` of the Floer equation on a cylinder of a trajectory that follows `ℓ`, in Tau Ceti's
sign convention. -/
noncomputable def flowLineHamiltonian (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ℝ × ℝ → M → ℝ :=
  fun z ↦ -σ.H (ℓ.curve z.1) z.2

theorem flowLineHamiltonian_def (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    σ.flowLineHamiltonian ℓ = fun z ↦ -σ.H (ℓ.curve z.1) z.2 :=
  (rfl)

theorem flowLineHamiltonian_apply (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (z : ℝ × ℝ)
    (y : M) : σ.flowLineHamiltonian ℓ z y = -σ.H (ℓ.curve z.1) z.2 y := by
  simp only [flowLineHamiltonian_def, Pi.neg_apply]

/-- Along the flow line through a point `c` of the simplex, the Hamiltonian at `(s, t)` is minus
that of the family at `Floer.SimplexFlowLine.curveThrough s c`, the point that the flow reaches
from `c` at time `s`. -/
theorem flowLineHamiltonian_through (σ : JHSimplex ω n) (s t : ℝ) {c : Fin n → ℝ}
    (hc : c ∈ orderPolytope (Fin n)) :
    σ.flowLineHamiltonian (SimplexFlowLine.through c hc) (s, t) =
      -σ.H (SimplexFlowLine.curveThrough s c) t := by
  rw [flowLineHamiltonian_def, SimplexFlowLine.curveThrough_of_mem s hc]

/-- The Hamiltonian along a flow line has period `1` in time. -/
theorem flowLineHamiltonian_add_one (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (s t : ℝ) :
    σ.flowLineHamiltonian ℓ (s, t + 1) = σ.flowLineHamiltonian ℓ (s, t) := by
  funext y
  simp only [flowLineHamiltonian_apply, σ.periodic]

/-- The Hamiltonian along the translate `a +ᵥ ℓ` of a flow line is that along `ℓ` shifted in `s`
by `a`. -/
theorem flowLineHamiltonian_vadd (σ : JHSimplex ω n) (a : ℝ) (ℓ : SimplexFlowLine n)
    (z : ℝ × ℝ) : σ.flowLineHamiltonian (a +ᵥ ℓ) z = σ.flowLineHamiltonian ℓ (z.1 + a, z.2) := by
  funext y
  rw [flowLineHamiltonian_apply, flowLineHamiltonian_apply, SimplexFlowLine.curve_vadd]

/-- The Hamiltonian along a flow line is smooth jointly in the time `(s, t)` and the point
of `M`. -/
theorem contMDiff_flowLineHamiltonian (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (σ.flowLineHamiltonian ℓ)) := by
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, Fin n → ℝ) (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × M ↦ (ℓ.curve p.1.1 : Fin n → ℝ) :=
    ((ℓ.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst).congr fun p ↦
      SimplexFlowLine.coe_curve_apply ℓ p.1.1
  refine (σ.contMDiff_H le_rfl hg (contDiff_snd.contMDiff.comp contMDiff_fst)
    contMDiff_snd).neg.congr fun p ↦ ?_
  rw [uncurry_apply_pair, flowLineHamiltonian_apply, comp_apply]

/-- **The structure along a flow line is smooth in the time and the point of `M`.** The
endomorphisms `(σ.J (ℓ.curve s)).toEndomorphism y` of `T_y M` form a section of the bundle of
endomorphisms of `TM` over `ℝ × M` that is smooth jointly in `(s, y)`. -/
theorem contMDiff_toEndomorphism_J_curve (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun q : ℝ × M ↦
      Bundle.TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((σ.J (ℓ.curve q.1)).toEndomorphism q.2) := by
  rintro ⟨s₀, y₀⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  -- Read in the chart at `y₀`, the structures along `ℓ` are smooth in `s` and the chart point.
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ (ℓ.curve s : Fin n → ℝ)) univ := by
    simp only [SimplexFlowLine.coe_curve_apply]
    exact ℓ.contDiff.contDiffOn
  refine (Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt
    (mem_extChartAt_source y₀) (σ.contDiffOn_almostComplexInChartAt_J_comp hg y₀ _
      ⟨mem_univ _, mem_extChartAt_target y₀⟩)).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ ?_)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    LinearMap.toContinuousLinearMap_coe]

/-- At each time `z`, the Hamiltonian vector field of the Hamiltonian along a flow line is smooth,
as a section of the tangent bundle of `M`. -/
theorem contMDiff_hamiltonianVectorField_flowLineHamiltonian (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) (z : ℝ × ℝ) :
    ContMDiff I I.tangent (⊤ : ℕ∞) fun y : M ↦
      (⟨y, ω.hamiltonianVectorField (σ.flowLineHamiltonian ℓ z) y⟩ : TangentBundle I M) :=
  σ.isNondegenerate.contMDiff_hamiltonianVectorField (by exact_mod_cast le_top)
    (((σ.contMDiff_flowLineHamiltonian ℓ).comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by exact_mod_cast le_top))

/-- Along a filter on which the point at time `s a` of the flow line `ℓ a` tends to the vertex
`i`, the Hamiltonian along `ℓ a` at `(s a, t)` is eventually minus the Hamiltonian of the vertex,
at every time `t`. -/
theorem eventually_flowLineHamiltonian_eq_of_tendsto (σ : JHSimplex ω n) {α : Type*}
    {l : Filter α} {ℓ : α → SimplexFlowLine n} {s : α → ℝ} {i : Fin (n + 1)}
    (h : Tendsto (fun a ↦ (ℓ a).curve (s a)) l (𝓝 (simplexVertexPt n i))) :
    ∀ᶠ a in l, ∀ t, σ.flowLineHamiltonian (ℓ a) (s a, t) = -σ.vertexH i t := by
  filter_upwards [σ.eventually_H_eq_vertexH_of_tendsto h] with a ha t
  funext y
  rw [flowLineHamiltonian_apply, ha, Pi.neg_apply]

/-- Near `s = -∞` the Hamiltonian along a flow line is minus the Hamiltonian of its start
vertex. -/
theorem eventually_flowLineHamiltonian_eq_atBot (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s in atBot, ∀ t, σ.flowLineHamiltonian ℓ (s, t) = -σ.vertexH ℓ.startVertex t :=
  σ.eventually_flowLineHamiltonian_eq_of_tendsto (ℓ := fun _ ↦ ℓ) (s := id) ℓ.tendsto_curve_atBot

/-- Near `s = ∞` the Hamiltonian along a flow line is minus the Hamiltonian of its end
vertex. -/
theorem eventually_flowLineHamiltonian_eq_atTop (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s in atTop, ∀ t, σ.flowLineHamiltonian ℓ (s, t) = -σ.vertexH ℓ.endVertex t :=
  σ.eventually_flowLineHamiltonian_eq_of_tendsto (ℓ := fun _ ↦ ℓ) (s := id) ℓ.tendsto_curve_atTop

/-- For some `c₀`, the Hamiltonian along a flow line is minus the Hamiltonian of the start
vertex for `s ≤ -c₀` and minus the Hamiltonian of the end vertex for `c₀ ≤ s`: the hypotheses
`hK₀`, `hK₁` of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` for
the perturbation `K = G dt`. -/
theorem exists_flowLineHamiltonian_eq_neg_vertexH (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) :
    ∃ c₀ : ℝ,
      (∀ z : ℝ × ℝ, z.1 ≤ -c₀ → σ.flowLineHamiltonian ℓ z = -σ.vertexH ℓ.startVertex z.2) ∧
      ∀ z : ℝ × ℝ, c₀ ≤ z.1 → σ.flowLineHamiltonian ℓ z = -σ.vertexH ℓ.endVertex z.2 := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (σ.eventually_flowLineHamiltonian_eq_atBot ℓ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (σ.eventually_flowLineHamiltonian_eq_atTop ℓ)
  refine ⟨max (-a) b, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact ha z.1 (by linarith [le_max_left (-a) b]) z.2
  · exact hb z.1 (le_of_max_le_right hz) z.2

end JHSimplex

end Floer

end SymplecticGeometry

end

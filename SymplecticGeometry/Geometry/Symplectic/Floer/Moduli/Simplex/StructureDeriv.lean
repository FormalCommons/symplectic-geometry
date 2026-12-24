/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import SymplecticGeometry.Analysis.Calculus.FDeriv.Mul
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# The structure along the flow lines of a simplex, as a function of the starting point

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex
`orderPolytope (Fin n)`. For a time `s₀` and a point `q` of `M`, follow the
flow line `Floer.SimplexFlowLine.through c _` of a point `c` of the simplex to its point at time
`s₀`, and take there the structure of `σ` at `q`. This file shows that the resulting endomorphism
of `T_q M` depends smoothly on `c`, and that its derivatives anticommute with it.

## Main definitions

* `Floer.JHSimplex.flowStructure σ s₀ q`: the map
  `c ↦ (σ.J ((SimplexFlowLine.through c _).curve s₀)).toEndomorphism q` on the simplex, set to
  `0` off it, so that it is a function on `Fin n → ℝ` that only reads `c` on the simplex;
* `Floer.JHSimplex.flowStructureDeriv σ s₀ q c₀`: its derivative within the simplex at `c₀`.

## Main results

* `Floer.JHSimplex.contDiffOn_flowStructure`: the map is smooth on the simplex. It reads the
  structures of `σ` along the flow of the simplex, which is smooth
  (`Floer.contDiffOn_simplexFlow_comp`), in the chart at `q`, where they are smooth by
  `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`; at the centre of the chart, the
  reading is the structure itself (`TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_self`).
* `Floer.JHSimplex.hasFDerivWithinAt_flowStructure`: at a point `c₀` of the simplex, the map has
  derivative `σ.flowStructureDeriv s₀ q c₀` within the simplex. The simplex is convex with
  nonempty interior, so this derivative is unique (`uniqueDiffOn_convex`).
* `Floer.JHSimplex.flowStructureDeriv_comp_toEndomorphism`: for every direction `ċ`, the
  derivative `J̇ = σ.flowStructureDeriv s₀ q c₀ ċ` anticommutes with the structure `J` at `c₀`,
  `J̇ ∘L J = -(J ∘L J̇)`, since `J ∘L J = -1` on the whole simplex
  (`HasFDerivWithinAt.mul_apply_add_apply_mul_eq_zero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
-/

public section

open Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

open Classical in
/-- The **structure along the flow lines of the simplex**, as a function of the starting point:
for `c` in the simplex, the endomorphism of `T_q M` given by the structure of `σ` at the point at
time `s₀` of the flow line through `c`; it is `0` for `c` off the simplex. -/
noncomputable def flowStructure (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) (c : Fin n → ℝ) :
    E →L[ℝ] E :=
  if hc : c ∈ orderPolytope (Fin n) then
    (σ.J ((SimplexFlowLine.through c hc).curve s₀)).toEndomorphism q
  else 0

open Classical in
theorem flowStructure_def (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) (c : Fin n → ℝ) :
    σ.flowStructure s₀ q c = if hc : c ∈ orderPolytope (Fin n) then
      (σ.J ((SimplexFlowLine.through c hc).curve s₀)).toEndomorphism q
    else 0 :=
  (rfl)

theorem flowStructure_of_mem (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) {c : Fin n → ℝ}
    (hc : c ∈ orderPolytope (Fin n)) :
    σ.flowStructure s₀ q c = (σ.J ((SimplexFlowLine.through c hc).curve s₀)).toEndomorphism q := by
  rw [flowStructure_def, dite_eq_left_of_eq_true (eq_true hc)]

theorem flowStructure_of_notMem (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) {c : Fin n → ℝ}
    (hc : c ∉ orderPolytope (Fin n)) : σ.flowStructure s₀ q c = 0 := by
  rw [flowStructure_def, dite_eq_right_of_eq_false (eq_false hc)]
  -- The zero of the definition is that of maps of `TangentSpace I q`, a synonym of `E`.
  rfl

/-- On the simplex, the structure along the flow lines squares to `-1`. -/
theorem flowStructure_mul_self (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) {c : Fin n → ℝ}
    (hc : c ∈ orderPolytope (Fin n)) : σ.flowStructure s₀ q c * σ.flowStructure s₀ q c = -1 := by
  rw [flowStructure_of_mem σ s₀ q hc]
  exact SmoothAlmostComplexStructure.toEndomorphism_mul_self _ q

/-- The structure along the flow lines of the simplex is smooth in the starting point, on the
simplex. -/
theorem contDiffOn_flowStructure (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (σ.flowStructure s₀ q) (orderPolytope (Fin n)) := by
  classical
  -- The points that the flow lines reach at time `s₀`, as a map into the simplex.
  let g : (Fin n → ℝ) → orderPolytope (Fin n) := fun c ↦
    if hc : c ∈ orderPolytope (Fin n) then (SimplexFlowLine.through c hc).curve s₀
    else Classical.arbitrary _
  have hg_of_mem (c : Fin n → ℝ) (hc : c ∈ orderPolytope (Fin n)) :
      g c = (SimplexFlowLine.through c hc).curve s₀ :=
    dite_eq_left hc
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun c ↦ (g c : Fin n → ℝ)) (orderPolytope (Fin n)) :=
    (contDiffOn_simplexFlow_comp (τ := fun _ ↦ s₀) contDiffOn_const contDiffOn_id
      (mapsTo_id _)).congr fun c hc ↦ by
        rw [hg_of_mem c hc, SimplexFlowLine.coe_curve_apply, SimplexFlowLine.through_apply, id_eq]
  -- Their structures, read in the chart at `q`, are smooth on the simplex times the chart; take
  -- them at the centre of the chart.
  refine ((σ.contDiffOn_almostComplexInChartAt_J_comp hg q).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun c hc ↦ ⟨hc, mem_extChartAt_target q⟩).congr
    fun c hc ↦ ?_
  rw [flowStructure_of_mem σ s₀ q hc, Function.comp_apply,
    Floer.almostComplexInChartAt_almostComplexStructureAt,
    SmoothAlmostComplexStructure.inChart_extChartAt_self, id_eq, hg_of_mem c hc]

/-- The **derivative of the structure along the flow lines** in the starting point: the
derivative within the simplex, at `c₀`, of `σ.flowStructure s₀ q`. -/
noncomputable def flowStructureDeriv (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) (c₀ : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (E →L[ℝ] E) :=
  fderivWithin ℝ (σ.flowStructure s₀ q) (orderPolytope (Fin n)) c₀

theorem flowStructureDeriv_def (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) (c₀ : Fin n → ℝ) :
    σ.flowStructureDeriv s₀ q c₀ =
      fderivWithin ℝ (σ.flowStructure s₀ q) (orderPolytope (Fin n)) c₀ :=
  (rfl)

/-- At a point `c₀` of the simplex, the structure along the flow lines has derivative
`σ.flowStructureDeriv s₀ q c₀` within the simplex. -/
theorem hasFDerivWithinAt_flowStructure (σ : JHSimplex ω n) (s₀ : ℝ) (q : M) {c₀ : Fin n → ℝ}
    (hc₀ : c₀ ∈ orderPolytope (Fin n)) :
    HasFDerivWithinAt (σ.flowStructure s₀ q) (σ.flowStructureDeriv s₀ q c₀)
      (orderPolytope (Fin n)) c₀ :=
  ((σ.contDiffOn_flowStructure s₀ q).differentiableOn (by simp) c₀ hc₀).hasFDerivWithinAt

/-- **The derivative of the structure along the flow lines anticommutes with it.** At a point
`c₀` of the simplex and for every direction `ċ`, the derivative
`J̇ = σ.flowStructureDeriv s₀ q c₀ ċ` and the structure `J` at `q` of the point at time `s₀` of
the flow line through `c₀` satisfy `J̇ ∘L J = -(J ∘L J̇)`. -/
theorem flowStructureDeriv_comp_toEndomorphism (σ : JHSimplex ω n) (s₀ : ℝ) (q : M)
    {c₀ : Fin n → ℝ} (hc₀ : c₀ ∈ orderPolytope (Fin n)) (ċ : Fin n → ℝ) :
    σ.flowStructureDeriv s₀ q c₀ ċ ∘L
        (σ.J ((SimplexFlowLine.through c₀ hc₀).curve s₀)).toEndomorphism q =
      -((σ.J ((SimplexFlowLine.through c₀ hc₀).curve s₀)).toEndomorphism q ∘L
        σ.flowStructureDeriv s₀ q c₀ ċ) := by
  have h := (σ.hasFDerivWithinAt_flowStructure s₀ q hc₀).mul_apply_add_apply_mul_eq_zero
    (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty c₀ hc₀) hc₀
    (eventually_nhdsWithin_of_forall fun c hc ↦ σ.flowStructure_mul_self s₀ q hc) ċ
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at h
  rw [← flowStructure_of_mem σ s₀ q hc₀]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at h)

end SymplecticGeometry.Floer.JHSimplex

end

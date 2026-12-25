/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import SymplecticGeometry.Analysis.Calculus.FDeriv.Congr
import SymplecticGeometry.Analysis.Calculus.FDeriv.Mul
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Manifold.ContMDiff.PartialFDerivWithin
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# The structure along the flow lines of a simplex, as a function of the starting point

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex
`orderPolytope (Fin n)`. For a time `s₀` and a point `q` of `M`, follow the
flow line `Floer.SimplexFlowLine.through c _` of a point `c` of the simplex to its point at time
`s₀`, and take there the structure of `σ` at `q`. This file shows that the resulting endomorphism
of `T_q M` depends smoothly on `c`, that its derivatives anticommute with it, and that these
derivatives depend smoothly on `s₀` and `q` together.

## Main definitions

* `Floer.JHSimplex.flowStructure σ s₀ q`: the map
  `c ↦ (σ.J ((SimplexFlowLine.through c _).curve s₀)).toEndomorphism q` on the simplex, set to
  `0` off it, so that it is a function on `Fin n → ℝ` that only reads `c` on the simplex;
* `Floer.JHSimplex.flowStructureDeriv σ s₀ q c₀`: its derivative within the simplex at `c₀`.

## Main results

* `Floer.JHSimplex.contDiffOn_flowStructure`: the map is smooth on the simplex. It reads the
  structures of `σ` along the flow of the simplex, which is smooth
  (`Floer.SimplexFlowLine.contDiffOn_coe_curveThrough`), in the chart at `q`, where they are
  smooth by `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`; at the centre of the
  chart, the reading is the structure itself
  (`TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_self`).
* `Floer.JHSimplex.hasFDerivWithinAt_flowStructure`: at a point `c₀` of the simplex, the map has
  derivative `σ.flowStructureDeriv s₀ q c₀` within the simplex. The simplex is convex with
  nonempty interior, so this derivative is unique (`uniqueDiffOn_convex`).
* `Floer.JHSimplex.flowStructureDeriv_comp_toEndomorphism`: for every direction `ċ`, the
  derivative `J̇ = σ.flowStructureDeriv s₀ q c₀ ċ` anticommutes with the structure `J` at `c₀`,
  `J̇ ∘L J = -(J ∘L J̇)`, since `J ∘L J = -1` on the whole simplex
  (`HasFDerivWithinAt.mul_apply_add_apply_mul_eq_zero`).
* `Floer.JHSimplex.eventually_flowStructureDeriv_eq_zero_atTop`,
  `Floer.JHSimplex.eventually_flowStructureDeriv_eq_zero_atBot`: at the starting point of a flow
  line `ℓ`, the derivative is `0` for `s₀` (respectively `-s₀`) large, in every direction and at
  every `q`. The structure of `σ` is constant near each vertex, and for such `s₀` the lines
  through all points of the simplex near `ℓ 0` are at time `s₀` near the end (respectively start)
  vertex of `ℓ` (`Floer.SimplexFlowLine.eventually_eventually_curveThrough_atTop`), so the map is
  constant near `ℓ 0` within the simplex.
* `Floer.JHSimplex.contMDiff_flowStructureDeriv_prod`: for fixed `c₀` and `ċ`, the derivatives
  `σ.flowStructureDeriv s q c₀ ċ` are smooth jointly in the time `s` and the point `q`, as a map
  of `ℝ × M` to the bundle of endomorphisms of `TM`. In the chart at a point of `M`, the
  derivative is the derivative within the simplex, in the starting point, of the structures read
  in the chart, which are jointly smooth in the time, the starting point and the point of the
  chart, since the flow of the simplex is jointly smooth in the time and the starting point
  (`Floer.contDiffOn_simplexFlow`); such a derivative is smooth in the other variables
  (`ContDiffOn.contMDiffOn_fderivWithin_extChartAt`).
* `Floer.JHSimplex.contMDiff_flowStructureDeriv`: its case of a fixed time `s₀`, a smooth section
  of the bundle of endomorphisms of `TM`;
  `Floer.JHSimplex.contMDiff_flowStructureDeriv_tangentBundle` gives the same as a smooth map of
  `TM` to itself.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
-/

public section

open Bundle Set TauCeti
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
  -- The structures at the points that the flow lines reach at time `s₀`, read in the chart at
  -- `q`, are smooth on the simplex times the chart; take them at the centre of the chart.
  refine ((σ.contDiffOn_almostComplexInChartAt_J_comp
    (SimplexFlowLine.contDiffOn_coe_curveThrough s₀) q).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun c hc ↦ ⟨hc, mem_extChartAt_target q⟩).congr
    fun c hc ↦ ?_
  rw [flowStructure_of_mem σ s₀ q hc, Function.comp_apply,
    Floer.almostComplexInChartAt_almostComplexStructureAt,
    SmoothAlmostComplexStructure.inChart_extChartAt_self, id_eq,
    SimplexFlowLine.curveThrough_of_mem s₀ hc]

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

/-- **The derivative of the structure along the flow lines vanishes near `+∞`.** For a flow line
`ℓ` and `s₀` large, the derivative `σ.flowStructureDeriv s₀ q (ℓ 0)` is `0` in every direction,
for every `q`: the lines through the points of the simplex near `ℓ 0` are at time `s₀` where the
structure of `σ` is that of the end vertex of `ℓ`. -/
theorem eventually_flowStructureDeriv_eq_zero_atTop (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s₀ in Filter.atTop, ∀ q : M, σ.flowStructureDeriv s₀ q (ℓ 0) = 0 := by
  filter_upwards [ℓ.eventually_eventually_curveThrough_atTop (σ.eventually_J_eq ℓ.endVertex)]
    with s₀ hs q
  have h : σ.flowStructure s₀ q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ (σ.vertexJ ℓ.endVertex).toEndomorphism q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowStructure_of_mem σ s₀ q hcP, ← SimplexFlowLine.curveThrough_of_mem s₀ hcP, hc,
      vertexJ_def]
  rw [flowStructureDeriv_def, h.fderivWithin_eq_zero_of_mem (ℓ.apply_mem_orderPolytope 0)]

/-- **The derivative of the structure along the flow lines vanishes near `-∞`.** For a flow line
`ℓ` and `-s₀` large, the derivative `σ.flowStructureDeriv s₀ q (ℓ 0)` is `0` in every direction,
for every `q`. -/
theorem eventually_flowStructureDeriv_eq_zero_atBot (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s₀ in Filter.atBot, ∀ q : M, σ.flowStructureDeriv s₀ q (ℓ 0) = 0 := by
  filter_upwards [ℓ.eventually_eventually_curveThrough_atBot (σ.eventually_J_eq ℓ.startVertex)]
    with s₀ hs q
  have h : σ.flowStructure s₀ q =ᶠ[𝓝[orderPolytope (Fin n)] (ℓ 0)]
      fun _ ↦ (σ.vertexJ ℓ.startVertex).toEndomorphism q := by
    filter_upwards [hs, self_mem_nhdsWithin] with c hc hcP
    rw [flowStructure_of_mem σ s₀ q hcP, ← SimplexFlowLine.curveThrough_of_mem s₀ hcP, hc,
      vertexJ_def]
  rw [flowStructureDeriv_def, h.fderivWithin_eq_zero_of_mem (ℓ.apply_mem_orderPolytope 0)]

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

/-- In the tangent coordinates at `α` of a point `q` of the source of the chart at `α`, the
derivative of the structure along the flow lines is the derivative within the simplex, in the
starting point, of the structures along the flow lines read in the chart at `α`, as one family over
the time and the starting point. -/
private theorem inCoordinates_flowStructureDeriv (σ : JHSimplex ω n) (s₀ : ℝ) {α q : M}
    (hq : q ∈ (extChartAt I α).source) {c₀ : Fin n → ℝ} (hc₀ : c₀ ∈ orderPolytope (Fin n))
    (ċ : Fin n → ℝ) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α q α q
        (σ.flowStructureDeriv s₀ q c₀ ċ) =
      fderivWithin ℝ (fun c ↦ Floer.almostComplexInChartAt I α
        (fun (p : ℝ × (Fin n → ℝ)) x ↦
          (σ.J (SimplexFlowLine.curveThrough p.1 p.2)).almostComplexStructureAt x)
        ((s₀, c), extChartAt I α q)) (orderPolytope (Fin n)) c₀ ċ := by
  -- Reading an endomorphism of `T_q M` in the tangent coordinates at `α` is linear. The tangent
  -- spaces are `E`, the type of the structures along the flow lines.
  set Φ := inTangentCoordinatesL I I α q α q
  have hΦ : ∀ A, Φ A = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      α q α q A :=
    inTangentCoordinatesL_eq_inCoordinates I I α q α q
  -- On the simplex, the reading in the chart at `α` is `Φ` of the structure along the flow lines.
  have hEq : EqOn (fun c ↦ Floer.almostComplexInChartAt I α
      (fun (p : ℝ × (Fin n → ℝ)) x ↦
        (σ.J (SimplexFlowLine.curveThrough p.1 p.2)).almostComplexStructureAt x)
      ((s₀, c), extChartAt I α q)) (Φ ∘ σ.flowStructure s₀ q) (orderPolytope (Fin n)) :=
    fun c hc ↦ by
      dsimp only
      rw [Function.comp_apply, hΦ, Floer.almostComplexInChartAt_extChartAt hq,
        SimplexFlowLine.curveThrough_of_mem s₀ hc,
        SmoothAlmostComplexStructure.toContinuousLinearMap_almostComplexStructureAt,
        flowStructure_of_mem σ s₀ q hc]
  rw [((Φ.hasFDerivAt.comp_hasFDerivWithinAt c₀
    (σ.hasFDerivWithinAt_flowStructure s₀ q hc₀)).congr' hEq hc₀).fderivWithin
      (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty c₀ hc₀),
    ContinuousLinearMap.comp_apply, hΦ]

/-- **The derivative of the structure along the flow lines is smooth jointly in the time and the
point of `M`.** For a starting point `c₀` and a direction `ċ`, the endomorphisms
`σ.flowStructureDeriv s q c₀ ċ` of `T_q M` form a smooth map from `ℝ × M` to the bundle of
endomorphisms of `TM`, lying over the projection to `M`. -/
theorem contMDiff_flowStructureDeriv_prod (σ : JHSimplex ω n) (c₀ ċ : Fin n → ℝ) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun p : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        (σ.flowStructureDeriv p.1 p.2 c₀ ċ) := by
  by_cases hc₀ : c₀ ∈ orderPolytope (Fin n)
  swap
  · -- Off the simplex, which is closed, the derivative within it is `0`.
    refine ((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_snd).congr fun p ↦ ?_
    rw [flowStructureDeriv_def, fderivWithin_zero_of_notMem_closure
      (by rwa [isClosed_orderPolytope.closure_eq])]
    rfl
  rintro ⟨s₀, q₀⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  -- The structures along the flow lines, read in the chart at `q₀`, are smooth on the line times
  -- the simplex times the chart target; so is their derivative within the simplex in the starting
  -- point, as a function of the time and the point of `M` near `q₀`.
  set F := Floer.almostComplexInChartAt I q₀
    (fun (p : ℝ × (Fin n → ℝ)) x ↦
      (σ.J (SimplexFlowLine.curveThrough p.1 p.2)).almostComplexStructureAt x)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin n → ℝ) ↦ (SimplexFlowLine.curveThrough p.1 p.2 : Fin n → ℝ))
      (univ ×ˢ orderPolytope (Fin n)) :=
    (contDiffOn_simplexFlow n ⊤).congr fun p hp ↦
      SimplexFlowLine.coe_curveThrough_of_mem p.1 hp.2
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F
      ((univ ×ˢ orderPolytope (Fin n)) ×ˢ (extChartAt I q₀).target) :=
    σ.contDiffOn_almostComplexInChartAt_J_comp hg q₀
  have hD := ContDiffOn.contMDiffOn_fderivWithin_extChartAt (I := I) (m := (⊤ : ℕ∞))
    (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty c₀ hc₀) hc₀
    (F := fun (x : ℝ × E) c ↦ F ((x.1, c), x.2))
    (hF.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd).contDiffOn
      fun _ (hp : _ ∈ (univ ×ˢ (extChartAt I q₀).target) ×ˢ orderPolytope (Fin n)) ↦
        ⟨⟨mem_univ _, hp.2⟩, hp.1.2⟩) (by simp)
  have hU : univ ×ˢ (extChartAt I q₀).source ∈ 𝓝 (s₀, q₀) :=
    prod_mem_nhds Filter.univ_mem (extChartAt_source_mem_nhds q₀)
  refine (((hD _ (mem_of_mem_nhds hU)).contMDiffAt hU).clm_apply
    (contMDiffAt_const (c := ċ))).congr_of_eventuallyEq ?_
  filter_upwards [hU] with p hp
  exact inCoordinates_flowStructureDeriv σ p.1 hp.2 hc₀ ċ

/-- **The derivative of the structure along the flow lines is smooth in the point of `M`.** For a
time `s₀`, a starting point `c₀` and a direction `ċ`, the endomorphisms
`σ.flowStructureDeriv s₀ q c₀ ċ` of `T_q M` form a smooth section of the bundle of endomorphisms
of `TM`. It is the case of a fixed time of `Floer.JHSimplex.contMDiff_flowStructureDeriv_prod`. -/
theorem contMDiff_flowStructureDeriv (σ : JHSimplex ω n) (s₀ : ℝ) (c₀ ċ : Fin n → ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun q : M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q
        (σ.flowStructureDeriv s₀ q c₀ ċ) :=
  (σ.contMDiff_flowStructureDeriv_prod c₀ ċ).comp (contMDiff_const.prodMk contMDiff_id)

/-- **The derivative of the structure along the flow lines, applied to tangent vectors, is
smooth.** For a time `s₀`, a starting point `c₀` and a direction `ċ`, the map
`w ↦ (w.proj, σ.flowStructureDeriv s₀ w.proj c₀ ċ w.snd)` of `TM` to itself is smooth. -/
theorem contMDiff_flowStructureDeriv_tangentBundle (σ : JHSimplex ω n) (s₀ : ℝ)
    (c₀ ċ : Fin n → ℝ) :
    ContMDiff I.tangent I.tangent (⊤ : ℕ∞) fun w : TangentBundle I M ↦
      (⟨w.proj, σ.flowStructureDeriv s₀ w.proj c₀ ċ w.snd⟩ : TangentBundle I M) :=
  ((σ.contMDiff_flowStructureDeriv s₀ c₀ ċ).comp
    (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id

end SymplecticGeometry.Floer.JHSimplex

end

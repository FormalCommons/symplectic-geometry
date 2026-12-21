/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.AntilinearOneForm
public import SymplecticGeometry.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Inhomogeneous terms read in charts as fields of one-forms

Let `S` be a Riemann surface, `M` a boundaryless manifold with a smooth almost complex structure
`J`, and `ν` an inhomogeneous term over `S × M`: one of Tau Ceti's `TauCeti.InhomogeneousTerm`,
antilinear for the complex structure of `S` and for the constant family of `J`. Read in the
extended charts at `p : S` and `q : M`, `ν` becomes a field of real-linear maps `ℂ → E` on the
product of the chart targets: at `(z, y)`, the map that sends `1` to half of Tau Ceti's
`TauCeti.InhomogeneousTerm.chartTerm` (the value of `ν` on the coordinate vector `∂ₛ`, read in
the charts) and is antilinear for multiplication by `i` and for `J` read in the chart at `q`
(`SymplecticGeometry.antilinearOneForm`). This is the field that the chart formula of the
linearized inhomogeneous Cauchy–Riemann operator differentiates.

## Main definitions

* `SymplecticGeometry.inhomogeneousTermInChart J ν p q`: this field of one-forms on `ℂ`.
* `SymplecticGeometry.SolvesInhomogeneousCauchyRiemannAt J ν f x`: `f` solves
  `∂bar_J f + ν(·, f) = 0` at `x`.

## Main results

* `SymplecticGeometry.solvesInhomogeneousCauchyRiemannAt_zero_iff`: with `ν = 0`, a map
  differentiable at `x` solves the equation at `x` exactly when it is pseudoholomorphic there.
* `SymplecticGeometry.contDiffAt_inhomogeneousTermInChart`: the field is as regular as `ν` on the
  chart target.
* `TauCeti.InhomogeneousTerm.isComplexAntilinear_inCoordinates_tangentHom`: `ν (x, y)` read in
  the tangent coordinates at `p` and at `q` is antilinear for `i` and for `J` read in the chart.
* `SymplecticGeometry.inhomogeneousTermInChart_extChartAt`: at the chart images of
  `(x, y)`, the field is `ν (x, y)` read in the tangent coordinates at `p` and at `q`.
* `SymplecticGeometry.eventually_inhomogeneousTermInChart_comp_extChartAt_symm`: under a change
  `Θ` of chart of `M`, the field is carried by the derivative of `Θ`.
* `SymplecticGeometry.inhomogeneousTermInChart_eq_comp_fderiv`: under a change `Ψ` of chart of
  `S`, the field is composed with the derivative of `Ψ`.
* `SymplecticGeometry.inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart`: in the
  extended charts at any `b : S` and at `f b`, the coordinate form of `∂bar_J f + ν(·, f)` at
  the chart image of `x` is its intrinsic value at `x` read in the tangent coordinates.
* `SymplecticGeometry.inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero`:
  so a solution of `∂bar_J f (x) + ν (x, f x) = 0` (`SolvesInhomogeneousCauchyRiemannAt`)
  solves the coordinate equation in any such charts.

The two changes of chart are the transformation rules that the chain rules
`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv_comp` and
`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv_comp_right` ask of the inhomogeneous terms,
and the last result gives the equation that the first of them asks for.
They follow from Tau Ceti's `TauCeti.InhomogeneousTerm.chartTerm_symm_trans_apply` and
`TauCeti.InhomogeneousTerm.chartTerm_eq_re_smul_sub_im_smul`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 8.1 and Appendix B.
-/

public section

noncomputable section

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap Filter
open scoped Manifold Topology ContDiff TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {n : ℕ∞}

/-- The inhomogeneous terms over `S × M` for the complex structure of `S` and the constant family
of `J`. -/
local notation "Term" => InhomogeneousTerm (I := I) (M := M) (IP := 𝓘(ℝ, ℂ)) (P := S)
    (SmoothAlmostComplexStructure.toContMDiff
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) n)
    (ContMDiffAlmostComplexStructureFamily.const (SmoothAlmostComplexStructure.toContMDiff J n))

/-- **An inhomogeneous term read in charts, as a field of one-forms on `ℂ`.** For the extended
charts at `p : S` and `q : M`, its value at `(z, y)` is the real-linear map `ℂ → E` with value
`½ η(z, y)` at `1` and `-J_q(y) (½ η(z, y))` at `i`, where `η` is Tau Ceti's
`InhomogeneousTerm.chartTerm` of `ν` in these charts and `J_q = J.inChart q` is `J` read in the
chart at `q`. On the chart targets it is `ν` read in the tangent coordinates at `p` and `q`
(`inhomogeneousTermInChart_extChartAt`). -/
def inhomogeneousTermInChart (ν : Term) (p : S) (q : M) (z : ℂ) (y : E) : ℂ →L[ℝ] E :=
  antilinearOneForm (J.inChart q y) ((2⁻¹ : ℝ) •
    ν.chartTerm (chartAt ℂ p) ((chartAt H q).extendTrans I (Homeomorph.refl E)) z y)

/-- The definition of `inhomogeneousTermInChart`. -/
theorem inhomogeneousTermInChart_def (ν : Term) (p : S) (q : M) (z : ℂ) (y : E) :
    inhomogeneousTermInChart J ν p q z y =
      antilinearOneForm (J.inChart q y) ((2⁻¹ : ℝ) •
        ν.chartTerm (chartAt ℂ p) ((chartAt H q).extendTrans I (Homeomorph.refl E)) z y) :=
  (rfl)

/-- The zero inhomogeneous term reads as the zero field. -/
@[simp]
theorem inhomogeneousTermInChart_zero (p : S) (q : M) :
    inhomogeneousTermInChart J (0 : Term) p q = 0 := by
  funext z y
  simp [inhomogeneousTermInChart_def]

/-- Reading in charts is additive in the inhomogeneous term. -/
@[simp]
theorem inhomogeneousTermInChart_add (ν μ : Term) (p : S) (q : M) :
    inhomogeneousTermInChart J (ν + μ) p q =
      inhomogeneousTermInChart J ν p q + inhomogeneousTermInChart J μ p q := by
  funext z y
  simp [inhomogeneousTermInChart_def]

/-- Reading in charts commutes with real scalar multiplication of the inhomogeneous term. -/
@[simp]
theorem inhomogeneousTermInChart_smul (c : ℝ) (ν : Term) (p : S) (q : M) :
    inhomogeneousTermInChart J (c • ν) p q = c • inhomogeneousTermInChart J ν p q := by
  funext z y
  simp [inhomogeneousTermInChart_def, smul_comm c (2⁻¹ : ℝ)]

/-- Reading in charts commutes with negation of the inhomogeneous term. -/
@[simp]
theorem inhomogeneousTermInChart_neg (ν : Term) (p : S) (q : M) :
    inhomogeneousTermInChart J (-ν) p q = -inhomogeneousTermInChart J ν p q := by
  rw [← neg_one_smul ℝ ν, inhomogeneousTermInChart_smul, neg_one_smul]

/-- Reading in charts commutes with subtraction of inhomogeneous terms. -/
@[simp]
theorem inhomogeneousTermInChart_sub (ν μ : Term) (p : S) (q : M) :
    inhomogeneousTermInChart J (ν - μ) p q =
      inhomogeneousTermInChart J ν p q - inhomogeneousTermInChart J μ p q := by
  rw [sub_eq_add_neg, inhomogeneousTermInChart_add, inhomogeneousTermInChart_neg, sub_eq_add_neg]

/-- On the chart target at `q`, the value of the field is complex antilinear for multiplication
by `i` on `ℂ` and for `J` read in the chart at `q`. -/
theorem isComplexAntilinear_inhomogeneousTermInChart (ν : Term) (p : S) (q : M) (z : ℂ) {y : E}
    (hy : y ∈ (extChartAt I q).target) :
    IsComplexAntilinear (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).toLinearMap
      (J.inChart q y).toLinearMap (inhomogeneousTermInChart J ν p q z y).toLinearMap := by
  rw [inhomogeneousTermInChart_def]
  exact isComplexAntilinear_antilinearOneForm
    (by rw [J.inChart_comp_inChart q hy, ContinuousLinearMap.one_def]) _

/-- **Regularity of the field.** If `ν` is `Cⁿ`, then for `z` in the chart target at `p`, the
field `inhomogeneousTermInChart J ν p q z` is `Cⁿ` at each point of the chart target at `q`. -/
theorem contDiffAt_inhomogeneousTermInChart (ν : Term) {p : S} (q : M) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) p).target) {y : E} (hy : y ∈ (extChartAt I q).target) :
    ContDiffAt ℝ n (inhomogeneousTermInChart J ν p q z) y := by
  have hz' : z ∈ (chartAt ℂ p).target := by simpa using hz
  have hη : ContDiffAt ℝ n (fun y ↦ ν.chartTerm (chartAt ℂ p)
      ((chartAt H q).extendTrans I (Homeomorph.refl E)) z y) y :=
    ((ν.contDiffOn_chartTerm_chartAt p q).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy ↦ ⟨hz', hy⟩).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)
  exact (((J.contDiffAt_inChart q hy).of_le (mod_cast le_top)).antilinearOneForm
    (hη.const_smul (2⁻¹ : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ inhomogeneousTermInChart_def J ν p q z y)

omit [I.Boundaryless] in
/-- At a point `x` of the chart source at `p : S` and a point `y` of the chart source at
`q : M`, `ν (x, y)` read in the tangent coordinates at `p` and at `q` is complex antilinear for
multiplication by `i` on `ℂ` and for `J` read in the chart at `q`. -/
theorem _root_.TauCeti.InhomogeneousTerm.isComplexAntilinear_inCoordinates_tangentHom
    (ν : Term) {p x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) p).source) {q y : M}
    (hy : y ∈ (extChartAt I q).source) :
    IsComplexAntilinear (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).toLinearMap
      (J.inChart q (extChartAt I q y)).toLinearMap
      (inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E (TangentSpace I) p x q y
        (ν.val.tangentHom (x, y))).toLinearMap := by
  have hxS : x ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source 𝓘(ℝ, ℂ)]
  have hyM : y ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  refine isComplexAntilinear_of_apply fun w ↦ ?_
  set B := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) p).symmL ℝ x
  have hB := SmoothAlmostComplexStructure.continuousLinearMapAt_trivializationAt_ofComplexManifold
    (E := ℂ) (M := S) (c := p) (x := x) (by rwa [← extChartAt_source 𝓘(ℝ, ℂ)]) (B w)
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hxS] at hB
  have hj : SmoothAlmostComplexStructure.ofComplexManifold ℂ S x (B w) = B (Complex.I • w) := by
    rw [← hB, Bundle.Trivialization.symmL_continuousLinearMapAt _ hxS]
  have hν : ν.val.tangentHom (x, y) (B (Complex.I • w)) =
      -J y (ν.val.tangentHom (x, y) (B w)) := by
    have h := ν.tangentHom_apply_j (x, y) (B w)
    rw [SmoothAlmostComplexStructure.toContMDiff_apply,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply] at h
    simp only [ContMDiffAlmostComplexStructureFamily.const_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
    rw [← hj]
    exact h
  simp only [ContinuousLinearMap.coe_coe, lsmul_apply, inCoordinates, comp_apply,
    SmoothAlmostComplexStructure.inChart_def]
  rw [(extChartAt I q).left_inv hy, Bundle.Trivialization.symmL_continuousLinearMapAt _ hyM, hν,
    map_neg]

/-- **The value of the field.** At the chart images of a point `x` of the chart source at `p`
and a point `y` of the chart source at `q`, the field is `ν (x, y)` read in the tangent
coordinates at `p` and at `q`. -/
theorem inhomogeneousTermInChart_extChartAt (ν : Term) {p x : S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) p).source) {q y : M} (hy : y ∈ (extChartAt I q).source) :
    inhomogeneousTermInChart J ν p q (extChartAt 𝓘(ℝ, ℂ) p x) (extChartAt I q y) =
      inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E (TangentSpace I) p x q y
        (ν.val.tangentHom (x, y)) := by
  have hxs : (chartAt ℂ p).symm (extChartAt 𝓘(ℝ, ℂ) p x) = x := by
    simpa using (extChartAt 𝓘(ℝ, ℂ) p).left_inv hx
  have hz : extChartAt 𝓘(ℝ, ℂ) p x ∈ (chartAt ℂ p).target := by
    simpa using (extChartAt 𝓘(ℝ, ℂ) p).map_source hx
  -- The reading of `ν` in the tangent coordinates is antilinear, so it is determined by its
  -- value on `1`, which is half of `chartTerm`.
  have h1 : inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E (TangentSpace I) p x q y (ν.val (x, y)) 1 =
      inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E (TangentSpace I) p x q y
        (ν.val.tangentHom (x, y)) 1 := by
    simp only [inCoordinates, comp_apply]
    -- `comp_apply` does not fire on the left, where `ν.val (x, y)` acts on the horizontal fibre,
    -- a type synonym of the tangent space; the composite is applied by definition.
    exact congrArg _ (DomainDependentHomSection.tangentHom_apply _ _ _).symm
  rw [inhomogeneousTermInChart_def, ν.chartTerm_chartAt p q hz ((extChartAt I q).map_source hy),
    hxs, (extChartAt I q).left_inv hy, inv_smul_smul₀ two_ne_zero, h1]
  exact (eq_antilinearOneForm
    (ν.isComplexAntilinear_inCoordinates_tangentHom J hx hy)).symm

/-- **Change of chart of the target.** For points `q`, `q'` of `M` and a point `m` of both chart
sources, with `Θ = extChartAt I q' ∘ (extChartAt I q).symm`, near `extChartAt I q m` the field
read in the chart at `q'` at `Θ y` is the derivative of `Θ` at `y` composed with the field read
in the chart at `q` at `y`. -/
theorem eventually_inhomogeneousTermInChart_comp_extChartAt_symm (ν : Term) (p : S) (z : ℂ)
    {q q' m : M} (hm : m ∈ (extChartAt I q).source) (hm' : m ∈ (extChartAt I q').source) :
    ∀ᶠ y in 𝓝 (extChartAt I q m),
      inhomogeneousTermInChart J ν p q' z ((extChartAt I q' ∘ (extChartAt I q).symm) y) =
        fderiv ℝ (extChartAt I q' ∘ (extChartAt I q).symm) y ∘L
          inhomogeneousTermInChart J ν p q z y := by
  have hΘ : ⇑(((chartAt H q).extendTrans I (Homeomorph.refl E)).symm.trans
      ((chartAt H q').extendTrans I (Homeomorph.refl E))) =
      extChartAt I q' ∘ (extChartAt I q).symm := by
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_extendTrans_refl,
      OpenPartialHomeomorph.coe_extendTrans_refl_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, extChartAt_coe, extChartAt_coe_symm]
  filter_upwards [extChartAt_target_mem_nhds' ((extChartAt I q).map_source hm),
    extChartAt_preimage_mem_nhds' hm (extChartAt_source_mem_nhds' hm'),
    J.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart hm hm'] with y hy hyq' hJ
  have hsrc : y ∈ (((chartAt H q).extendTrans I (Homeomorph.refl E)).symm.trans
      ((chartAt H q').extendTrans I (Homeomorph.refl E))).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.extendTrans_target', OpenPartialHomeomorph.extendTrans_source,
      Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.coe_extendTrans_refl_symm]
    exact ⟨hy, by simpa [extChartAt_source] using hyq'⟩
  have hψ : MDifferentiableAt I 𝓘(ℝ, E) ((chartAt H q).extendTrans I (Homeomorph.refl E))
      (((chartAt H q).extendTrans I (Homeomorph.refl E)).symm y) := by
    rw [OpenPartialHomeomorph.coe_extendTrans_refl,
      OpenPartialHomeomorph.coe_extendTrans_refl_symm]
    exact mdifferentiableAt_extChartAt
      (by rw [← extChartAt_source I]; exact (extChartAt I q).map_target hy)
  have hd : DifferentiableAt ℝ (extChartAt I q' ∘ (extChartAt I q).symm) y :=
    (contDiffAt_ext_coord_change (n := 1) q' q ⟨hy, hyq'⟩).differentiableAt one_ne_zero
  have h := ν.chartTerm_symm_trans_apply (chartAt ℂ p) z hsrc hψ (by rwa [hΘ])
  rw [hΘ] at h
  rw [inhomogeneousTermInChart_def, inhomogeneousTermInChart_def, h, ← map_smul,
    comp_antilinearOneForm hJ]

/-- **Change of chart of the source.** For points `p`, `p'` of `S`, with
`Ψ = extChartAt 𝓘(ℝ, ℂ) p' ∘ (extChartAt 𝓘(ℝ, ℂ) p).symm`, and a point `z` of the chart target
at `p` whose preimage lies in the chart source at `p'`, the field read in the chart at `p` at
`(z, y)` is the field read in the chart at `p'` at `(Ψ z, y)` composed with the derivative of
`Ψ` at `z`, for every `y` in the chart target at `q`. -/
theorem inhomogeneousTermInChart_eq_comp_fderiv (ν : Term) {p p' : S} (q : M) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) p).target)
    (hz' : (extChartAt 𝓘(ℝ, ℂ) p).symm z ∈ (extChartAt 𝓘(ℝ, ℂ) p').source) {y : E}
    (hy : y ∈ (extChartAt I q).target) :
    inhomogeneousTermInChart J ν p q z y =
      inhomogeneousTermInChart J ν p' q
          ((extChartAt 𝓘(ℝ, ℂ) p' ∘ (extChartAt 𝓘(ℝ, ℂ) p).symm) z) y ∘L
        fderiv ℝ (extChartAt 𝓘(ℝ, ℂ) p' ∘ (extChartAt 𝓘(ℝ, ℂ) p).symm) z := by
  have hτ : ⇑((chartAt ℂ p).symm.trans (chartAt ℂ p')) =
      extChartAt 𝓘(ℝ, ℂ) p' ∘ (extChartAt 𝓘(ℝ, ℂ) p).symm := by
    ext w
    simp
  have hzτ : z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ p')).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨by simpa using hz, by simpa using hz'⟩
  have hp := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) p
  have hp' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) p'
  -- The change of chart of `S` is holomorphic, so its real derivative is a complex
  -- multiplication.
  have hd := hasDerivAt_symm_trans hp hp' hzτ
  have hF : fderiv ℝ (extChartAt 𝓘(ℝ, ℂ) p' ∘ (extChartAt 𝓘(ℝ, ℂ) p).symm) z =
      (lsmul ℝ ℂ (deriv ((chartAt ℂ p).symm.trans (chartAt ℂ p')) z) : ℂ →L[ℝ] ℂ) := by
    rw [← hτ, OpenPartialHomeomorph.coe_trans, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext w
    simp [mul_comm]
  -- In the chart at `q`, `ψ` and its inverse are differentiable at `y`, and `J` reads as
  -- `J.inChart q`.
  have hv : y ∈ ((chartAt H q).extendTrans I (Homeomorph.refl E)).target := by
    rw [OpenPartialHomeomorph.extendTrans_target']
    exact hy
  have hψ : MDifferentiableAt I 𝓘(ℝ, E) ((chartAt H q).extendTrans I (Homeomorph.refl E))
      (((chartAt H q).extendTrans I (Homeomorph.refl E)).symm y) := by
    rw [OpenPartialHomeomorph.coe_extendTrans_refl,
      OpenPartialHomeomorph.coe_extendTrans_refl_symm]
    exact mdifferentiableAt_extChartAt
      (by rw [← extChartAt_source I]; exact (extChartAt I q).map_target hy)
  have hψs : MDifferentiableAt 𝓘(ℝ, E) I
      ((chartAt H q).extendTrans I (Homeomorph.refl E)).symm y := by
    rw [OpenPartialHomeomorph.coe_extendTrans_refl_symm]
    exact (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt
      (by simp [I.range_eq_univ])
  have hJ := (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ, ℂ)) (P := S)
    (J.toContMDiff n)).chartField_chartAt p' q
      ((chartAt ℂ p).symm.trans (chartAt ℂ p') z) hy
  rw [ContMDiffAlmostComplexStructureFamily.inChart_const,
    SmoothAlmostComplexStructure.toContMDiff_inChart] at hJ
  have h := ν.chartTerm_eq_re_smul_sub_im_smul hp' hp hzτ hv hψ hψs
  rw [hJ] at h
  have hT : J.inChart q y ∘L J.inChart q y = -1 := by
    rw [J.inChart_comp_inChart q hy, ContinuousLinearMap.one_def]
  rw [inhomogeneousTermInChart_def, inhomogeneousTermInChart_def, hF, ← hτ,
    antilinearOneForm_comp_lsmul hT, h, map_smul, smul_sub, smul_comm (2⁻¹ : ℝ),
    smul_comm (2⁻¹ : ℝ)]

/-! ### Solutions of the inhomogeneous Cauchy–Riemann equation at a point -/

section Solution

omit [I.Boundaryless]

/-- **A solution of the inhomogeneous Cauchy–Riemann equation at a point.** A map `f : S → M`
solves `∂bar_J f + ν(·, f) = 0` at `x` when Tau Ceti's Cauchy–Riemann section
`∂bar_J f (x) = ½ (df_x + J df_x ∘ j)`, for the complex structure `j` of `S`, plus
`ν (x, f x)` is the zero map `T_x S → T_{f x} M`. The sign of `ν` is the opposite of that in
Tau Ceti's almost everywhere equation `TauCeti.IsCauchyRiemannEquationAEOn`, which asks that
`du + J du ∘ j = 2 ν`. Where `f` is not differentiable at `x`, `mfderiv` is zero, so the condition
reads `ν (x, f x) = 0`. -/
def SolvesInhomogeneousCauchyRiemannAt (ν : Term) (f : S → M) (x : S) : Prop :=
  cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
    ν.val.tangentHom (x, f x) = 0

/-- The definition of `SolvesInhomogeneousCauchyRiemannAt`. -/
theorem solvesInhomogeneousCauchyRiemannAt_iff (ν : Term) (f : S → M) (x : S) :
    SolvesInhomogeneousCauchyRiemannAt J ν f x ↔
      cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
        ν.val.tangentHom (x, f x) = 0 :=
  Iff.rfl

/-- With the zero inhomogeneous term, a map differentiable at `x` solves the equation at `x`
exactly when it is pseudoholomorphic there. -/
theorem solvesInhomogeneousCauchyRiemannAt_zero_iff {f : S → M} {x : S}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f x) :
    SolvesInhomogeneousCauchyRiemannAt J (0 : Term) f x ↔
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x := by
  rw [solvesInhomogeneousCauchyRiemannAt_iff, ← cauchyRiemannSection_eq_zero_iff hf]
  simp

end Solution

/-! ### The inhomogeneous Cauchy–Riemann equation in charts -/

/-- **The inhomogeneous Cauchy–Riemann expression in charts.** Let `x` lie in the chart source at
`b : S`, with `f x` in the chart source at `f b`, and let `f` be differentiable at `x`. Write
`w = writtenInExtChartAt 𝓘(ℝ, ℂ) I b f` and `c = extChartAt 𝓘(ℝ, ℂ) b x`. Then the coordinate
expression `½ J_{f b}(w c) ∘ CR(w)(c) + ν_{b, f b}(c, w c)`, where `CR` is Tau Ceti's
`cauchyRiemannOperator` for multiplication by `i` and for `J` read in the chart at `f b`, and
`ν_{b, f b}` is `inhomogeneousTermInChart`, is `∂bar_J f (x) + ν (x, f x)` read in the tangent
coordinates at `b` and at `f b`. -/
theorem inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart (ν : Term) {f : S → M}
    {b x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source)
    (hfx : f x ∈ (extChartAt I (f b)).source) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f x) :
    (2⁻¹ : ℝ) •
        (J.inChart (f b) (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (extChartAt 𝓘(ℝ, ℂ) b x))).comp
          (cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) (J.inChart (f b))
            (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (extChartAt 𝓘(ℝ, ℂ) b x)) +
      inhomogeneousTermInChart J ν b (f b) (extChartAt 𝓘(ℝ, ℂ) b x)
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (extChartAt 𝓘(ℝ, ℂ) b x)) =
      inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) E (TangentSpace I) b x (f b) (f x)
        (cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x +
          ν.val.tangentHom (x, f x)) := by
  -- The complex structure of `S` reads as multiplication by `i` in every holomorphic chart.
  have hj : (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ) =
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).inChart b
        (extChartAt 𝓘(ℝ, ℂ) b x) := by
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold
      ((extChartAt 𝓘(ℝ, ℂ) b).map_source hx)]
    ext
    simp
  rw [hj, cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_inCoordinates _ J hx hfx hf,
    writtenInExtChartAt_apply_extChartAt hx, inhomogeneousTermInChart_extChartAt J ν hx hfx,
    J.inChart_extChartAt hfx, comp_smul,
    ← inCoordinates_comp _ _
      (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hfx),
    ← comp_assoc, J.square_neg, neg_comp, id_comp]
  simp only [inCoordinates_neg, inCoordinates_add, smul_neg, neg_smul, neg_neg, smul_smul]
  norm_num

/-- **A solution of the inhomogeneous Cauchy–Riemann equation solves it in any charts.** If
`∂bar_J f (x) + ν (x, f x) = 0`, where `f` is differentiable at `x`, then for every `b : S` with
`x` in the chart source at `b` and `f x` in the chart source at `f b`, the expression `w` of `f`
in the extended charts at `b` and at `f b` solves the coordinate equation
`½ J_{f b}(w c) ∘ CR(w)(c) + ν_{b, f b}(c, w c) = 0` at `c = extChartAt 𝓘(ℝ, ℂ) b x`, as in
`inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart`. This is the form in which the
chain rule `inhomogeneousCauchyRiemannDeriv_comp` asks for the equation. -/
theorem inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart_eq_zero (ν : Term)
    {f : S → M} {b x : S} (hx : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source)
    (hfx : f x ∈ (extChartAt I (f b)).source) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f x)
    (h : SolvesInhomogeneousCauchyRiemannAt J ν f x) :
    (2⁻¹ : ℝ) •
        (J.inChart (f b) (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (extChartAt 𝓘(ℝ, ℂ) b x))).comp
          (cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) (J.inChart (f b))
            (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (extChartAt 𝓘(ℝ, ℂ) b x)) +
      inhomogeneousTermInChart J ν b (f b) (extChartAt 𝓘(ℝ, ℂ) b x)
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f (extChartAt 𝓘(ℝ, ℂ) b x)) = 0 := by
  rw [inChart_comp_cauchyRiemannOperator_add_inhomogeneousTermInChart J ν hx hfx hf,
    (solvesInhomogeneousCauchyRiemannAt_iff J ν f x).1 h, inCoordinates_zero]

end SymplecticGeometry

end

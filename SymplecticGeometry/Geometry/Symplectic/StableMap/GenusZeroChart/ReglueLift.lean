/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueParam
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueDomain
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Holomorphic
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusPlumbing

/-!
# The lift of the regluing of the genus-zero chart to the smooth locus

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, the maps
`StableCurve.genusZeroReglueGlue ζ` and `StableCurve.genusZeroReglueGlueLift ζ` of
`GenusZeroChart/ReglueParam.lean` read the regluing `TreeCurve.reglueMove` of `genusZeroTree b₀`
and its lift `TreeCurve.reglueMoveLift` to the smooth locus as maps of the chart. This file proves
the three statements about the lift that a regluing of a chart (`CurveChart.Regluing`,
`StableMap/GluingChart.lean`) asks for, near the center `(0, 0, x₀)` of the chart parameters, on
the plumbed domain `ζ.plumbedDomain σ τ` off the nodes that stay `ζ.remainingNodes σ τ`:

* there the inclusion of the lift is the map `glue`
  (`StableCurve.eventually_incl_genusZeroReglueGlueLift`);
* there the lift is holomorphic in the point
  (`StableCurve.eventually_holomorphic_genusZeroReglueGlueLift`);
* for fixed `(σ, τ)` the lift is smooth in the auxiliary marks and the point, for parameters in an
  open set around the center (`StableCurve.exists_isOpen_contMDiffOn_genusZeroReglueGlueLift`).

They come from the statements of `Smooth/Reglue/` near `((0, 0), x₀)`:
`TreeCurve.eventually_coe_reglueMoveLift`,
`TreeCurve.eventually_mfderiv_reglueMoveLift_mem_verticalSpace`,
`TreeCurve.eventually_isComplexLinear_mfderiv_reglueMoveLift` and
`TreeCurve.exists_isOpen_contMDiffOn_reglueMoveLift`, for the vectors `genusZeroSpecialVector ζ`
and the matrices `genusZeroMobiusMatrix ζ`, which meet their hypotheses by
`GenusZeroChart/MobiusMatrix.lean`. They pull back to the chart parameters along
`StableCurve.tendsto_genusZeroReglueParam`. A point `z` of the normalization is read in any
homogeneous coordinates `w ≠ 0` of `z.2`: the plumbed domain by
`StableCurve.mk_ofHomogeneous_mem_plumbedDomain_iff` (`GenusZeroChart/ReglueDomain.lean`) and the
nodes that stay by `StableCurve.genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff`
(`GenusZeroChart/MobiusPlumbing.lean`), which give
`StableCurve.mem_plumbedDomain_iff_mem_regluePlumbedDomain` and
`StableCurve.mem_remainingNodes_iff_isAtStayingNode`. The first two results take `w` to be
`toHomogeneous z.2`, as the definition of the lift does. The holomorphy is carried to the models
of the chart as `exists_genusZeroNormalizationLift` (`GenusZeroChart/Fibre.lean`) carries that of
`normalizationLift`. For the smoothness, near a point `⟨v, a⟩` of the normalization `w` is
`OnePoint.chartHomogeneous a z.2`, which is smooth in `z`, as `StableCurve.genusZeroMarkCoords`
does for the marks: there the lift is read by
`StableCurve.genusZeroReglueGlueLift_mk_eq_chartHomogeneous`, from
`StableCurve.genusZeroReglueGlueLift_mk_ofHomogeneous`.

## Main results

* `SymplecticGeometry.StableCurve.mem_plumbedDomain_iff_mem_regluePlumbedDomain`,
  `SymplecticGeometry.StableCurve.mem_remainingNodes_iff_isAtStayingNode`: the plumbed domain and
  the nodes that stay, in homogeneous coordinates.
* `SymplecticGeometry.StableCurve.genusZeroReglueGlueLift_mk_eq_chartHomogeneous`: the lift in the
  coordinates `OnePoint.chartHomogeneous a` near `a`.
* `SymplecticGeometry.StableCurve.eventually_incl_genusZeroReglueGlueLift`,
  `SymplecticGeometry.StableCurve.eventually_holomorphic_genusZeroReglueGlueLift`,
  `SymplecticGeometry.StableCurve.exists_isOpen_contMDiffOn_genusZeroReglueGlueLift`: the fields
  `incl_glueLift`, `holomorphic_glueLift` and `contMDiffOn_glueLift` of a regluing of the
  genus-zero chart, near the center.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing
open OnePoint (ofHomogeneous toHomogeneous chartHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

open scoped Moduli

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **The plumbed domain in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` lies in the plumbed domain `ζ.plumbedDomain σ τ` exactly when
`w` lies in `(genusZeroTree b₀).regluePlumbedDomain Z σ τ z.1`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e`. -/
theorem mem_plumbedDomain_iff_mem_regluePlumbedDomain (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.plumbedDomain σ τ ↔ w ∈ (genusZeroTree b₀).regluePlumbedDomain
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 := by
  obtain ⟨v, b⟩ := z
  subst hwz
  exact mk_ofHomogeneous_mem_plumbedDomain_iff ζ σ τ v hw

/-- **The nodes that stay in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` is one of the nodes that stay `ζ.remainingNodes σ τ` exactly
when `(genusZeroTree b₀).IsAtStayingNode Z σ τ z.1 w`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e`. -/
theorem mem_remainingNodes_iff_isAtStayingNode (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.remainingNodes σ τ ↔ (genusZeroTree b₀).IsAtStayingNode
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 w := by
  obtain ⟨v, b⟩ := z
  subst hwz
  exact genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff ζ σ τ hw

/-- **The lift in the coordinates `chartHomogeneous a`.** At a point `⟨v, b⟩` of the
normalization with `b` in the source of the chart at `a`, the lift
`genusZeroReglueGlueLift ζ (σ, τ, x)` is the image under `genusZeroSmoothLocusHomeomorph r` of
`TreeCurve.reglueMoveLift` of the tree at the coordinates `genusZeroMarkCoords b₀ x` of the marks
and the coordinates `chartHomogeneous a b` of the point. -/
theorem genusZeroReglueGlueLift_mk_eq_chartHomogeneous
    (σ : ((genusZeroChart r).fibre b₀).Flag × Bool → ℂ)
    (τ : ((genusZeroChart r).fibre b₀).Flag → ℂ)
    (x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) (v : (genusZeroTree b₀).V)
    {a b : OnePoint ℂ} (hb : b ∈ (chartAt ℂ a).source) :
    genusZeroReglueGlueLift ζ (σ, τ, x) ⟨v, b⟩ =
      genusZeroSmoothLocusHomeomorph r ((genusZeroTree b₀).reglueMoveLift
        (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueLiftDefault b₀) σ τ (genusZeroMarkCoords b₀ x) v
        (chartHomogeneous a b)) := by
  have h := genusZeroReglueGlueLift_mk_ofHomogeneous ζ (σ, τ, x) v
    (OnePoint.chartHomogeneous_ne_zero a b)
  rwa [OnePoint.ofHomogeneous_chartHomogeneous hb, genusZeroReglueParam_def] at h

/-- **Off the nodes that stay, the lift is `glue`.** Near the center, at every point `z` of the
plumbed domain that is not a node that stays, the inclusion of `genusZeroReglueGlueLift ζ p z` into
the total space of the chart is `genusZeroReglueGlue ζ p z`. -/
theorem eventually_incl_genusZeroReglueGlueLift :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, z ∉ ζ.remainingNodes p.1 p.2.1 →
        (genusZeroChart r).family.incl (genusZeroReglueGlueLift ζ p z) =
          genusZeroReglueGlue ζ p z := by
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
    ((genusZeroTree b₀).eventually_coe_reglueMoveLift (genusZeroSpecialVector ζ)
      (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ)
      (isStable_genusZeroTree b₀) (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
      (ofHomogeneous_genusZeroSpecialVector ζ)
      (radiusTwoDiscs_genusZeroMobiusMatrix ζ).branchCoordsSeparated)] with p hp z hz hn
  have hw := OnePoint.toHomogeneous_ne_zero z.2
  replace hz := (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ _ _ hw
    (OnePoint.ofHomogeneous_toHomogeneous _)).1 hz
  replace hn := (mem_remainingNodes_iff_isAtStayingNode ζ _ _ hw
    (OnePoint.ofHomogeneous_toHomogeneous _)).not.1 hn
  simp only [genusZeroReglueParam_def] at hp
  rw [genusZeroChart_incl_apply, genusZeroReglueGlueLift_def, Homeomorph.symm_apply_apply,
    genusZeroReglueGlue_def, genusZeroReglueParam_def]
  exact hp _ z.1 _ hw hz hn

/-- **The lift is holomorphic off the nodes that stay.** Near the center, at every point `z` of
the plumbed domain that is not a node that stays, `genusZeroReglueGlueLift ζ p` is real
differentiable, and its differential takes values in the vertical space of the family of the chart
and is complex linear from multiplication by `i` to the complex structure of the fibre. -/
theorem eventually_holomorphic_genusZeroReglueGlueLift :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, z ∉ ζ.remainingNodes p.1 p.2.1 →
        MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
            (genusZeroReglueGlueLift ζ p) z ∧
          ∃ hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
              (genusZeroReglueGlueLift ζ p) z v ∈
                (genusZeroChart r).family.verticalSpace (genusZeroReglueGlueLift ζ p z),
            IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
              ((genusZeroChart r).family.verticalStructure
                (genusZeroReglueGlueLift ζ p z)).toLinearMap
              (LinearMap.codRestrict _
                (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
                  (genusZeroReglueGlueLift ζ p) z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) := by
  have hy := eq_of_det_genusZeroSpecialVector_eq_zero ζ
  have hZ := genusZeroSpecialVector_inl ζ
  have hdet : ∀ e, (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero
  have hsep := (radiusTwoDiscs_genusZeroMobiusMatrix ζ).branchCoordsSeparated
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
    (((genusZeroTree b₀).eventually_mfderiv_reglueMoveLift_mem_verticalSpace
      (genusZeroSpecialVector ζ) hy hZ (isStable_genusZeroTree b₀) hdet
      (ofHomogeneous_genusZeroSpecialVector ζ) hsep).and
    ((genusZeroTree b₀).eventually_isComplexLinear_mfderiv_reglueMoveLift
      (genusZeroSpecialVector ζ) hy hZ (isStable_genusZeroTree b₀) hdet
      (ofHomogeneous_genusZeroSpecialVector ζ) hsep))] with p hp z hz hn
  have hw := OnePoint.toHomogeneous_ne_zero z.2
  replace hz := (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ _ _ hw
    (OnePoint.ofHomogeneous_toHomogeneous _)).1 hz
  replace hn := (mem_remainingNodes_iff_isAtStayingNode ζ _ _ hw
    (OnePoint.ofHomogeneous_toHomogeneous _)).not.1 hn
  -- The parameters of `Smooth/Reglue/` of `p` are `((p.1, p.2.1), _)`.
  have hz' : toHomogeneous z.2 ∈ (genusZeroTree b₀).regluePlumbedDomain
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) (genusZeroReglueParam p).1.1
      (genusZeroReglueParam p).1.2 z.1 := by
    rw [genusZeroReglueParam_def]
    exact hz
  have hn' : ¬ (genusZeroTree b₀).IsAtStayingNode
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) (genusZeroReglueParam p).1.1
      (genusZeroReglueParam p).1.2 z.1 (toHomogeneous z.2) := by
    rw [genusZeroReglueParam_def]
    exact hn
  obtain ⟨hd, hl⟩ := hp
  obtain ⟨hd, hv⟩ := hd (genusZeroReglueLiftDefault b₀) z hz' hn'
  obtain ⟨hv', hl⟩ := hl (genusZeroReglueLiftDefault b₀) z hz' hn'
  set F := fun z' : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ ↦
    (genusZeroTree b₀).reglueMoveLift (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroReglueLiftDefault b₀) (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2
      (genusZeroReglueParam p).2 z'.1 (toHomogeneous z'.2)
  have hf : genusZeroReglueGlueLift ζ p = genusZeroSmoothLocusHomeomorph r ∘ F :=
    funext fun z' ↦ genusZeroReglueGlueLift_def ζ p z'
  -- The statement for the normalization `Σ _ : (genusZeroTree b₀).V, OnePoint ℂ` of the tree and
  -- the family `genusZeroNodalCurveFamily r`, which are those of the chart by definition; instance
  -- search finds the charts of the normalization only on the first.
  let z₁ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ := z
  have key : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (genusZeroSmoothLocusHomeomorph r ∘ F) z₁ ∧
      ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
          (genusZeroSmoothLocusHomeomorph r ∘ F) z₁ w ∈
            (genusZeroNodalCurveFamily r).verticalSpace ((genusZeroSmoothLocusHomeomorph r ∘ F) z₁),
        IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          ((genusZeroNodalCurveFamily r).verticalStructure
            ((genusZeroSmoothLocusHomeomorph r ∘ F) z₁)).toLinearMap
          (LinearMap.codRestrict _
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
              (genusZeroSmoothLocusHomeomorph r ∘ F) z₁ : TangentSpace 𝓘(ℝ, ℂ) z₁ →ₗ[ℝ] _) hv) := by
    refine ⟨mdifferentiableAt_genusZeroSmoothLocus_comp_iff.2 hd, ?_⟩
    rw [genusZeroNodalCurveFamily_def, genusZeroSmoothLocusHomeomorph_def]
    exact ⟨fun w ↦
        NodalCurveFamily.mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace
          (nodalCurveFamily (Fin 2 ⊕ Fin r)) (genusZeroBaseModelDiffeomorph r)
          (genusZeroSmoothLocusModelDiffeomorph r) (hv w),
      NodalCurveFamily.isComplexLinear_codRestrict_mfderiv_remodelHomeomorph_comp
        (nodalCurveFamily (Fin 2 ⊕ Fin r)) (genusZeroBaseModelDiffeomorph r)
        (genusZeroSmoothLocusModelDiffeomorph r) (f := F) (z := z₁) hv' hl⟩
  rw [hf]
  exact key

/-- **The lift is smooth in the marks and the point for fixed `(σ, τ)`.** There is an open set `U`
of chart parameters that contains the center such that for all `(σ, τ)` the map
`(x, z) ↦ genusZeroReglueGlueLift ζ (σ, τ, x) z` is smooth on the pairs with `(σ, τ, x) ∈ U` and
`z` in the plumbed domain of `(σ, τ)` and not a node that stays. -/
theorem exists_isOpen_contMDiffOn_genusZeroReglueGlueLift :
    ∃ U : Set ((genusZeroChart r).ReglueParam b₀), IsOpen U ∧
      ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀) ∈ U ∧
      ∀ (σ : ((genusZeroChart r).fibre b₀).Flag × Bool → ℂ)
        (τ : ((genusZeroChart r).fibre b₀).Flag → ℂ),
        ContMDiffOn ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
          (fun q : (Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) ×
              (Σ i, ((genusZeroChart r).fibre b₀).X i) ↦
            genusZeroReglueGlueLift ζ (σ, τ, q.1) q.2)
          {q | (σ, τ, q.1) ∈ U ∧ q.2 ∈ ζ.plumbedDomain σ τ ∧ q.2 ∉ ζ.remainingNodes σ τ} := by
  obtain ⟨V, hVo, hV₀, hV⟩ := (genusZeroTree b₀).exists_isOpen_contMDiffOn_reglueMoveLift
    (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
    (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
    (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero) (ofHomogeneous_genusZeroSpecialVector ζ)
    (radiusTwoDiscs_genusZeroMobiusMatrix ζ).branchCoordsSeparated
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 := continuous_snd.snd
  -- The open set: the interior of the parameters whose parameters of `Smooth/Reglue/` lie in
  -- `V` and at whose marks the coordinates of the marks are smooth.
  set A := {p : (genusZeroChart r).ReglueParam b₀ | genusZeroReglueParam p ∈ V ∧
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin r → Fin 2 → ℂ) ∞
      (genusZeroMarkCoords b₀) p.2.2}
  have hA : A ∈ 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
      (genusZeroChart r).ReglueParam b₀) :=
    ((tendsto_genusZeroReglueParam ζ).eventually (hVo.mem_nhds hV₀)).and
      (hx.continuousAt.eventually eventually_contMDiffAt_genusZeroMarkCoords)
  refine ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.2 hA, fun σ τ ↦ ?_⟩
  rintro ⟨x₀, v, a⟩ ⟨hq₀U, hq₀P, hq₀N⟩
  set S := {q : (Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) ×
      (Σ i, ((genusZeroChart r).fibre b₀).X i) |
    (σ, τ, q.1) ∈ interior A ∧ q.2 ∈ ζ.plumbedDomain σ τ ∧ q.2 ∉ ζ.remainingNodes σ τ}
  set N := Prod.snd ⁻¹' (Sigma.mk v '' (chartAt ℂ a).source :
    Set (Σ i, ((genusZeroChart r).fibre b₀).X i))
  have hN : N ∈ 𝓝 (x₀, (⟨v, a⟩ : Σ i, ((genusZeroChart r).fibre b₀).X i)) :=
    ((isOpenMap_sigmaMk _ (chartAt ℂ a).open_source).preimage continuous_snd).mem_nhds
      ⟨a, mem_chart_source ℂ a, rfl⟩
  -- Near `(x₀, ⟨v, a⟩)` the lift is read in the coordinates `chartHomogeneous a` of the point.
  set g := fun q : (Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) ×
      (Σ i, ((genusZeroChart r).fibre b₀).X i) ↦
    (genusZeroMarkCoords b₀ q.1, chartHomogeneous a q.2.2)
  set F := fun q' : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
    (genusZeroTree b₀).reglueMoveLift (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroReglueLiftDefault b₀) σ τ q'.1 v q'.2
  have hmem : ∀ q ∈ S ∩ N, g q ∈ {q' : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ) |
      ((σ, τ), q'.1) ∈ V ∧ q'.2 ≠ 0 ∧ q'.2 ∈ (genusZeroTree b₀).regluePlumbedDomain
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v ∧
        ¬ (genusZeroTree b₀).IsAtStayingNode
          (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v q'.2} := by
    rintro ⟨x, _⟩ ⟨⟨hU, hP, hR⟩, b, hb, rfl⟩
    have hw := OnePoint.chartHomogeneous_ne_zero a b
    have hwb := OnePoint.ofHomogeneous_chartHomogeneous hb
    have hUV := (interior_subset hU).1
    rw [genusZeroReglueParam_def] at hUV
    exact ⟨hUV, hw, (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ σ τ hw hwb).1 hP,
      (mem_remainingNodes_iff_isAtStayingNode ζ σ τ hw hwb).not.1 hR⟩
  have heq : ∀ q ∈ S ∩ N, genusZeroReglueGlueLift ζ (σ, τ, q.1) q.2 =
      genusZeroSmoothLocusHomeomorph r (F (g q)) := by
    rintro ⟨x, _⟩ ⟨-, b, hb, rfl⟩
    exact genusZeroReglueGlueLift_mk_eq_chartHomogeneous ζ σ τ x v hb
  have hq₀ : (x₀, (⟨v, a⟩ : Σ i, ((genusZeroChart r).fibre b₀).X i)) ∈ S ∩ N :=
    ⟨⟨hq₀U, hq₀P, hq₀N⟩, a, mem_chart_source ℂ a, rfl⟩
  have hg : ContMDiffAt ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)) ∞ g
      (x₀, (⟨v, a⟩ : Σ i, ((genusZeroChart r).fibre b₀).X i)) :=
    ContMDiffAt.prodMk_space
      (ContMDiffAt.comp (g := genusZeroMarkCoords b₀) (f := Prod.fst) _ (interior_subset hq₀U).2
        contMDiffAt_fst)
      (ContMDiffAt.comp
        (g := fun z : Σ i, ((genusZeroChart r).fibre b₀).X i ↦ chartHomogeneous a z.2)
        (f := Prod.snd) _ (OnePoint.contMDiffAt_chartHomogeneous_snd ℝ (mem_chart_source ℂ a))
        contMDiffAt_snd)
  have hF := hV σ τ (genusZeroReglueLiftDefault b₀) v (g (x₀, ⟨v, a⟩)) (hmem _ hq₀)
  have h := (contMDiff_genusZeroSmoothLocusHomeomorph.contMDiffAt.comp_contMDiffWithinAt _
    (hF.comp _ hg.contMDiffWithinAt hmem))
  exact (contMDiffWithinAt_inter hN).1 <|
    h.congr_of_eventuallyEq_of_mem (eventually_mem_nhdsWithin.mono heq) hq₀

end StableCurve

end SymplecticGeometry

end

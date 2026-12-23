/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Relabel
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Prod.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Family
public import SymplecticGeometry.Geometry.Symplectic.StableMap.RemodelFamily

/-!
# The moduli space of genus-zero curves with `2 + r` marks over the model of a curve chart

A chart of stable curves of genus `0` with `2` ordered and `r` auxiliary marks
(`SymplecticGeometry.CurveChart 0 2 r`) has a base charted on
`CurveChartModel 0 2 r = EuclideanSpace ℝ (Fin (curveChartDim 0 2 r))` and a smooth locus charted
on `ModelProd (CurveChartModel 0 2 r) ℂ`. For the labels `L = Fin 2 ⊕ Fin r`, the library charts
`Moduli L` on `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))` (the scoped instances of
`Smooth/Moduli.lean`) and the smooth locus `curveSmoothLocus L` of its universal curve on the
product of that space with `ℂ` (`Smooth/UniversalCurve.lean`). The two dimensions are equal
(`genusZeroChartDim_eq`), but not by definition, and the model of a charted space is an
`outParam`, so the two atlases cannot be instances on one type.

This file re-models both spaces along the linear isometry `genusZeroModelEquiv r` that the
equality of dimensions induces (`LinearIsometryEquiv.piLpCongrLeft` of `finCongr`), as type
synonyms through `SymplecticGeometry.Remodel`, and carries the smoothness of the relabellings, of
the sections of the marks and of the projection over to them, as well as derivatives of maps into
the smooth locus. It then moves the universal curve `nodalCurveFamily (Fin 2 ⊕ Fin r)` to these
models with `NodalCurveFamily.remodel`, which gives a family of nodal curves over
`GenusZeroBase r` with total space `Moduli (Option (Fin 2 ⊕ Fin r))` and smooth locus
`GenusZeroSmoothLocus r`, the family that a curve chart asks for.

## Main definitions

* `SymplecticGeometry.genusZeroModelEquiv r`: the linear isometry
  `EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)) ≃ₗᵢ[ℝ] CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroBase r`: `Moduli (Fin 2 ⊕ Fin r)`, as a smooth manifold modelled
  on `CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroSmoothLocus r`: `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as a smooth
  manifold modelled on `ModelProd (CurveChartModel 0 2 r) ℂ`, for `1 ≤ r`.
* `SymplecticGeometry.genusZeroNodalCurveFamily r`: the universal curve over
  `Moduli (Fin 2 ⊕ Fin r)` as a family of nodal curves over `GenusZeroBase r` with smooth locus
  `GenusZeroSmoothLocus r`, for `1 ≤ r`.

## Main results

* `SymplecticGeometry.contMDiff_genusZeroBase_forgetHomeomorph`,
  `SymplecticGeometry.contMDiff_genusZeroBase_smul`: relabelling by a bijection of
  `Fin 2 ⊕ Fin r`, or by a permutation of `Fin r`, is smooth on the base.
* `SymplecticGeometry.contMDiff_genusZeroSmoothLocus_smul`: relabelling by a permutation of
  `Fin r` is smooth on the smooth locus.
* `SymplecticGeometry.contMDiff_genusZeroSmoothLocus_markSection`: the sections of the marks are
  smooth maps from the base to the smooth locus.
* `SymplecticGeometry.contMDiff_genusZeroSmoothLocus_proj`: the projection of the smooth locus to
  the base is smooth.
* `SymplecticGeometry.mdifferentiableAt_genusZeroSmoothLocus_comp_iff` and
  `SymplecticGeometry.mfderiv_genusZeroSmoothLocus_comp`: a map into `curveSmoothLocus` is
  differentiable at a point exactly when it is so as a map into `GenusZeroSmoothLocus r`, and its
  derivative there is the old one with `genusZeroModelEquiv r` applied to the first component.
* `SymplecticGeometry.genusZeroNodalCurveFamily_proj`,
  `SymplecticGeometry.genusZeroNodalCurveFamily_incl`,
  `SymplecticGeometry.genusZeroNodalCurveFamily_nodes`: the projection of the family is `proj`,
  its smooth locus is included by `Subtype.val`, and its nodes are the points of the node locus.
* `SymplecticGeometry.mem_genusZeroNodalCurveFamily_verticalSpace_iff`,
  `SymplecticGeometry.genusZeroNodalCurveFamily_verticalStructure_apply`: a tangent vector is
  vertical for the family exactly when it is so for `nodalCurveFamily` once
  `(genusZeroModelEquiv r).symm` is applied to its first component, and the complex structures of
  the fibres correspond under this change of coordinates.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open StableCurve

/-- The dimension `2 (2 + r) - 6` of `Moduli (Fin 2 ⊕ Fin r)` is the dimension
`curveChartDim 0 2 r` of the base of a chart of genus-zero curves with `2` ordered and `r`
auxiliary marks. -/
theorem genusZeroChartDim_eq (r : ℕ) :
    2 * Fintype.card (Fin 2 ⊕ Fin r) - 6 = curveChartDim 0 2 r := by
  simp only [Fintype.card_sum, Fintype.card_fin, curveChartDim]
  omega

/-- The linear isometry from the model of `Moduli (Fin 2 ⊕ Fin r)` to the model
`CurveChartModel 0 2 r` of a curve chart, which renumbers the coordinates along the equality of
dimensions `genusZeroChartDim_eq r`. -/
def genusZeroModelEquiv (r : ℕ) :
    EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)) ≃ₗᵢ[ℝ] CurveChartModel 0 2 r :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (genusZeroChartDim_eq r))

theorem genusZeroModelEquiv_def (r : ℕ) :
    genusZeroModelEquiv r = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (genusZeroChartDim_eq r)) :=
  (rfl)

/-- The coordinate `i` of `genusZeroModelEquiv r v` is the coordinate of `v` of the same
number. -/
@[simp]
theorem genusZeroModelEquiv_apply (r : ℕ)
    (v : EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)))
    (i : Fin (curveChartDim 0 2 r)) :
    genusZeroModelEquiv r v i = v (finCongr (genusZeroChartDim_eq r).symm i) := by
  rw [genusZeroModelEquiv_def, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, finCongr_symm]

/-- The diffeomorphism of model spaces along which `Moduli (Fin 2 ⊕ Fin r)` is re-modelled:
`genusZeroModelEquiv r`, as a smooth diffeomorphism. -/
abbrev genusZeroBaseModelDiffeomorph (r : ℕ) :
    EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)) ≃ₘ[ℝ] CurveChartModel 0 2 r :=
  (genusZeroModelEquiv r).toContinuousLinearEquiv.toDiffeomorph

/-- The diffeomorphism of model spaces along which `curveSmoothLocus (Fin 2 ⊕ Fin r)` is
re-modelled: the product of `genusZeroModelEquiv r` with the identity of `ℂ`, as a smooth
diffeomorphism of product models. -/
abbrev genusZeroSmoothLocusModelDiffeomorph (r : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))) ℂ ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ),
      𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)⟯ ModelProd (CurveChartModel 0 2 r) ℂ :=
  ((genusZeroModelEquiv r).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞

/-- **The base of the genus-zero curve chart**: the moduli space `Moduli (Fin 2 ⊕ Fin r)`, with
its charts followed by `genusZeroModelEquiv r`, so that it is a smooth manifold modelled on
`CurveChartModel 0 2 r`. -/
abbrev GenusZeroBase (r : ℕ) : Type :=
  Remodel (genusZeroBaseModelDiffeomorph r) (Moduli (Fin 2 ⊕ Fin r))

open scoped Moduli in
/-- The charts of `GenusZeroBase r` are those of `Moduli (Fin 2 ⊕ Fin r)` followed by
`genusZeroModelEquiv r`. Unlike the atlas of `Moduli`, this instance is not scoped. -/
instance instChartedSpaceGenusZeroBase (r : ℕ) :
    ChartedSpace (CurveChartModel 0 2 r) (GenusZeroBase r) :=
  inferInstance

open scoped Moduli in
/-- `GenusZeroBase r` is a smooth manifold modelled on `CurveChartModel 0 2 r`, since
`Moduli (Fin 2 ⊕ Fin r)` is one on its own model. -/
instance instIsManifoldGenusZeroBase (r : ℕ) :
    IsManifold 𝓘(ℝ, CurveChartModel 0 2 r) ∞ (GenusZeroBase r) :=
  inferInstance

/-- **The smooth locus of the genus-zero curve chart**: the smooth locus
`curveSmoothLocus (Fin 2 ⊕ Fin r)` of the universal curve, with its charts followed by
`genusZeroModelEquiv r` on the first factor, so that it is a smooth manifold modelled on
`ModelProd (CurveChartModel 0 2 r) ℂ` when `3 ≤ Fintype.card (Fin 2 ⊕ Fin r)`, that is
`1 ≤ r`. -/
abbrev GenusZeroSmoothLocus (r : ℕ) : Type :=
  Remodel (genusZeroSmoothLocusModelDiffeomorph r) (curveSmoothLocus (Fin 2 ⊕ Fin r))

open scoped Moduli

variable {r : ℕ}

/-! ### Smooth maps on the base -/

/-- **Relabelling is smooth on the base.** For a bijection `σ` of `Fin 2 ⊕ Fin r`, the
relabelling `forgetHomeomorph σ h`, read on `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroBase_forgetHomeomorph (σ : Fin 2 ⊕ Fin r ≃ Fin 2 ⊕ Fin r)
    (h : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r)) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘ forgetHomeomorph σ h ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) :=
  (contMDiff_remodelHomeomorph_comp_iff le_rfl).2
    ((contMDiff_comp_remodelHomeomorph_symm_iff le_rfl).2 (contMDiff_forgetHomeomorph σ h))

/-- **Relabelling the auxiliary marks is smooth on the base.** For a permutation `γ` of `Fin r`,
the map `w ↦ γ • w` of `Moduli (Fin 2 ⊕ Fin r)`, read on `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroBase_smul (γ : Equiv.Perm (Fin r)) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘
        (γ • · : Moduli (Fin 2 ⊕ Fin r) → Moduli (Fin 2 ⊕ Fin r)) ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) :=
  (contMDiff_remodelHomeomorph_comp_iff le_rfl).2
    ((contMDiff_comp_remodelHomeomorph_symm_iff le_rfl).2 (contMDiff_const_smul γ))

/-! ### Smooth maps on the smooth locus -/

variable [hr : Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-- **Relabelling the auxiliary marks is smooth on the smooth locus.** For a permutation `γ` of
`Fin r`, the map `y ↦ γ • y` of `curveSmoothLocus (Fin 2 ⊕ Fin r)`, read on
`GenusZeroSmoothLocus r`, is smooth. -/
theorem contMDiff_genusZeroSmoothLocus_smul (γ : Equiv.Perm (Fin r)) :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
      (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘
        (γ • · : curveSmoothLocus (Fin 2 ⊕ Fin r) → curveSmoothLocus (Fin 2 ⊕ Fin r)) ∘
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm) :=
  (contMDiff_remodelHomeomorph_comp_iff le_rfl).2
    ((contMDiff_comp_remodelHomeomorph_symm_iff le_rfl).2 (contMDiff_const_smul γ))

/-- **The sections of the marks are smooth.** For a label `i`, the section
`markSectionSmoothLocus i`, read from `GenusZeroBase r` to `GenusZeroSmoothLocus r`, is
smooth. -/
theorem contMDiff_genusZeroSmoothLocus_markSection (i : Fin 2 ⊕ Fin r) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
      (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ markSectionSmoothLocus i ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) :=
  (contMDiff_remodelHomeomorph_comp_iff le_rfl).2
    ((contMDiff_comp_remodelHomeomorph_symm_iff le_rfl).2
      (contMDiff_markSection_curveSmoothLocus i))

/-- **The projection is smooth.** The inclusion of the smooth locus into
`Moduli (Option (Fin 2 ⊕ Fin r))` followed by the projection `proj` to `Moduli (Fin 2 ⊕ Fin r)`,
read from `GenusZeroSmoothLocus r` to `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroSmoothLocus_proj :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘ proj hr.out ∘
        ((↑) : curveSmoothLocus (Fin 2 ⊕ Fin r) → Moduli (Option (Fin 2 ⊕ Fin r))) ∘
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm) :=
  (contMDiff_remodelHomeomorph_comp_iff le_rfl).2
    ((contMDiff_comp_remodelHomeomorph_symm_iff le_rfl).2
      (isSubmersion_proj_curveSmoothLocus _).contMDiff)

/-! ### Derivatives of maps into the smooth locus -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map `f` into `curveSmoothLocus (Fin 2 ⊕ Fin r)` is differentiable at a point as a map into
`GenusZeroSmoothLocus r` exactly when it is differentiable there as a map into
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
theorem mdifferentiableAt_genusZeroSmoothLocus_comp_iff
    {f : N → curveSmoothLocus (Fin 2 ⊕ Fin r)} {x : N} :
    MDifferentiableAt J (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ f) x ↔
      MDifferentiableAt J
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) f x :=
  mdifferentiableAt_remodelHomeomorph_comp_iff (by simp)

/-- The derivative of a map `f` into `curveSmoothLocus (Fin 2 ⊕ Fin r)`, read into
`GenusZeroSmoothLocus r`, sends a tangent vector `v` to the image of `v` under the derivative of
`f`, with `genusZeroModelEquiv r` applied to its first component. -/
theorem mfderiv_genusZeroSmoothLocus_comp (f : N → curveSmoothLocus (Fin 2 ⊕ Fin r)) (x : N)
    (v : TangentSpace J x) :
    mfderiv J (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ f) x v =
      (genusZeroModelEquiv r (mfderiv J
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
          f x v).1,
        (mfderiv J
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
          f x v).2) := by
  rw [mfderiv_remodelHomeomorph_comp (by simp)
    (ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd _ ∞),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
  -- `tangentSpaceCastModel` sends each vector to itself by definition, and Mathlib states no
  -- lemma for its values.
  rfl

/-! ### The universal curve over the model of a curve chart -/

/-- The derivative of the identity `GenusZeroSmoothLocus r → curveSmoothLocus (Fin 2 ⊕ Fin r)`
applies `(genusZeroModelEquiv r).symm` to the first component of a tangent vector. -/
theorem mfderiv_genusZeroSmoothLocus_symm_apply (y : GenusZeroSmoothLocus r)
    (v : TangentSpace (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) y) :
    mfderiv (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
        (remodelDiffeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm y v =
      ((genusZeroModelEquiv r).symm v.1, v.2) := by
  rw [mfderiv_remodelDiffeomorph_symm
    (ContinuousLinearEquiv.modelWithCornersSelf_prod_toDiffeomorphModelProd _ ∞),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_symm,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply]
  -- `tangentSpaceCastModel` sends each vector to itself by definition, and Mathlib states no
  -- lemma for its values.
  rfl

variable (r) in
/-- **The universal curve over the model of a curve chart.** The universal curve
`nodalCurveFamily (Fin 2 ⊕ Fin r)` over `Moduli (Fin 2 ⊕ Fin r)`, moved with
`NodalCurveFamily.remodel` to a family of nodal curves over `GenusZeroBase r`, modelled on
`CurveChartModel 0 2 r`, with total space `Moduli (Option (Fin 2 ⊕ Fin r))` and smooth locus
`GenusZeroSmoothLocus r`. -/
def genusZeroNodalCurveFamily :
    NodalCurveFamily 𝓘(ℝ, CurveChartModel 0 2 r) (GenusZeroBase r)
      (Moduli (Option (Fin 2 ⊕ Fin r))) (GenusZeroSmoothLocus r) :=
  (nodalCurveFamily (Fin 2 ⊕ Fin r)).remodel (genusZeroBaseModelDiffeomorph r)
    (genusZeroSmoothLocusModelDiffeomorph r)

variable (r) in
theorem genusZeroNodalCurveFamily_def :
    genusZeroNodalCurveFamily r = (nodalCurveFamily (Fin 2 ⊕ Fin r)).remodel
      (genusZeroBaseModelDiffeomorph r) (genusZeroSmoothLocusModelDiffeomorph r) :=
  (rfl)

variable (r) in
/-- The projection of `genusZeroNodalCurveFamily r` is `proj`, read in `GenusZeroBase r`. -/
@[simp]
theorem genusZeroNodalCurveFamily_proj :
    (genusZeroNodalCurveFamily r).proj =
      remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘ proj hr.out := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_proj, nodalCurveFamily_proj]

variable (r) in
/-- The smooth locus `GenusZeroSmoothLocus r` of `genusZeroNodalCurveFamily r` is included in
`Moduli (Option (Fin 2 ⊕ Fin r))` by `Subtype.val`. -/
@[simp]
theorem genusZeroNodalCurveFamily_incl :
    (genusZeroNodalCurveFamily r).incl =
      ((↑) : curveSmoothLocus (Fin 2 ⊕ Fin r) → Moduli (Option (Fin 2 ⊕ Fin r))) ∘
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_incl, nodalCurveFamily_incl]

variable (r) in
/-- The smooth locus of `genusZeroNodalCurveFamily r` is the complement of the node locus. -/
@[simp]
theorem genusZeroNodalCurveFamily_smoothLocus :
    (genusZeroNodalCurveFamily r).smoothLocus = (nodeLocus (Fin 2 ⊕ Fin r))ᶜ := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_smoothLocus,
    nodalCurveFamily_smoothLocus]

variable (r) in
/-- The nodes of `genusZeroNodalCurveFamily r` are the points of the node locus. -/
@[simp]
theorem genusZeroNodalCurveFamily_nodes :
    (genusZeroNodalCurveFamily r).nodes = nodeLocus (Fin 2 ⊕ Fin r) := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_nodes, nodalCurveFamily_nodes]

/-- The fibre of `genusZeroNodalCurveFamily r` over a point `b` is the fibre of
`nodalCurveFamily (Fin 2 ⊕ Fin r)` over the same point of `Moduli (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroNodalCurveFamily_fibre (b : GenusZeroBase r) :
    (genusZeroNodalCurveFamily r).fibre b =
      (nodalCurveFamily (Fin 2 ⊕ Fin r)).fibre
        ((remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm b) := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_fibre]

/-- A tangent vector `v` of `GenusZeroSmoothLocus r` at `y` is vertical for
`genusZeroNodalCurveFamily r` exactly when the vector `((genusZeroModelEquiv r).symm v.1, v.2)`
at the same point of `curveSmoothLocus (Fin 2 ⊕ Fin r)` is vertical for `nodalCurveFamily`. -/
theorem mem_genusZeroNodalCurveFamily_verticalSpace_iff {y : GenusZeroSmoothLocus r}
    {v : TangentSpace (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) y} :
    v ∈ (genusZeroNodalCurveFamily r).verticalSpace y ↔
      ((genusZeroModelEquiv r).symm v.1, v.2) ∈ (nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalSpace
        ((remodelDiffeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm y) := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.mem_remodel_verticalSpace_iff,
    mfderiv_genusZeroSmoothLocus_symm_apply]
  exact Iff.rfl

/-- The complex structure of the fibres of `genusZeroNodalCurveFamily r` is that of
`nodalCurveFamily (Fin 2 ⊕ Fin r)` in the new coordinates: on a vertical vector `v`, it is the
structure of `nodalCurveFamily` on `((genusZeroModelEquiv r).symm v.1, v.2)`, with
`genusZeroModelEquiv r` applied to the first component of the result. -/
theorem genusZeroNodalCurveFamily_verticalStructure_apply (y : GenusZeroSmoothLocus r)
    (v : (genusZeroNodalCurveFamily r).verticalSpace y) :
    ((genusZeroNodalCurveFamily r).verticalStructure y v :
        TangentSpace (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) y) =
      (genusZeroModelEquiv r ((nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalStructure _
          ⟨_, mem_genusZeroNodalCurveFamily_verticalSpace_iff.1 v.property⟩ :
          TangentSpace
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
            ((remodelDiffeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm y)).1,
        ((nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalStructure _
          ⟨_, mem_genusZeroNodalCurveFamily_verticalSpace_iff.1 v.property⟩ :
          TangentSpace
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
            ((remodelDiffeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm y)).2) := by
  have h := NodalCurveFamily.mfderiv_remodel_verticalStructure_apply
    (nodalCurveFamily (Fin 2 ⊕ Fin r)) (genusZeroBaseModelDiffeomorph r)
    (genusZeroSmoothLocusModelDiffeomorph r) y v
  rw [mfderiv_genusZeroSmoothLocus_symm_apply] at h
  -- `h` is stated for `remodel`, which `genusZeroNodalCurveFamily r` is by definition; `v` lies in
  -- a vertical space of both, so the family cannot be rewritten in `h`, and `rfl` closes the goal
  -- that `convert` leaves for it. The other goal compares the vectors that the two sides act on.
  refine Prod.ext ?_ ?_
  · rw [← LinearIsometryEquiv.symm_apply_eq]
    convert congrArg Prod.fst h using 4
    all_goals first | rfl | simp only [mfderiv_genusZeroSmoothLocus_symm_apply]
  · convert congrArg Prod.snd h using 4
    all_goals first | rfl | simp only [mfderiv_genusZeroSmoothLocus_symm_apply]

end SymplecticGeometry

end

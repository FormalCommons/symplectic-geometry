/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
product of that space with `ℂ` (`Smooth/UniversalCurve/Basic.lean`). The two dimensions are equal
(`genusZeroChartDim_eq`), but not by definition, and the model of a charted space is an
`outParam`, so the two atlases cannot be instances on one type.

This file re-models both spaces along the linear isometry `genusZeroModelEquiv r` that the
equality of dimensions induces (`LinearIsometryEquiv.piLpCongrLeft` of `finCongr`), as type
synonyms through `SymplecticGeometry.Remodel`, and carries the smoothness of the relabellings, of
the sections of the marks and of the projection over to them, as well as the differentiability of
maps into the smooth locus. It then moves the universal curve `nodalCurveFamily (Fin 2 ⊕ Fin r)`
to these models with `NodalCurveFamily.remodel`, which gives a family of nodal curves over
`GenusZeroBase r` with total space `Moduli (Option (Fin 2 ⊕ Fin r))` and smooth locus
`GenusZeroSmoothLocus r`, the family that a curve chart asks for, and carries the holomorphy of
maps into the smooth locus over to this family.

## Main definitions

* `SymplecticGeometry.genusZeroModelEquiv r`: the linear isometry
  `EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)) ≃ₗᵢ[ℝ] CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroBase r`: `Moduli (Fin 2 ⊕ Fin r)`, as a smooth manifold modelled
  on `CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroSmoothLocus r`: `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as a smooth
  manifold modelled on `ModelProd (CurveChartModel 0 2 r) ℂ`, for `1 ≤ r`.
* `SymplecticGeometry.genusZeroBaseHomeomorph r`,
  `SymplecticGeometry.genusZeroSmoothLocusHomeomorph r`: the identities of
  `Moduli (Fin 2 ⊕ Fin r)` and `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as homeomorphisms onto
  `GenusZeroBase r` and `GenusZeroSmoothLocus r`; both are smooth, with smooth inverses.
* `SymplecticGeometry.genusZeroNodalCurveFamily r`: the universal curve over
  `Moduli (Fin 2 ⊕ Fin r)` as a family of nodal curves over `GenusZeroBase r` with smooth locus
  `GenusZeroSmoothLocus r`, for `1 ≤ r`.

## Main results

* `SymplecticGeometry.contMDiff_genusZeroBase_forgetHomeomorph`: relabelling by a bijection of
  `Fin 2 ⊕ Fin r` is smooth on the base.
* `SymplecticGeometry.contMDiff_genusZeroSmoothLocus_markSection`: the sections of the marks are
  smooth maps from the base to the smooth locus.
* `SymplecticGeometry.contMDiff_genusZeroSmoothLocus_proj`: the projection of the smooth locus to
  the base is smooth.
* `SymplecticGeometry.mdifferentiableAt_genusZeroSmoothLocus_comp_iff`: a map into
  `curveSmoothLocus` is differentiable at a point exactly when it is so as a map into
  `GenusZeroSmoothLocus r`.
* `SymplecticGeometry.genusZeroNodalCurveFamily_proj`,
  `SymplecticGeometry.genusZeroNodalCurveFamily_incl`,
  `SymplecticGeometry.genusZeroNodalCurveFamily_nodes`: the projection of the family is `proj`,
  its smooth locus is included by `Subtype.val`, and its nodes are the points of the node locus;
  `genusZeroNodalCurveFamily_proj_apply` and `genusZeroNodalCurveFamily_incl_apply` are the
  pointwise `simp` forms of the first two.
* `SymplecticGeometry.mdifferentiableAt_and_isComplexLinear_genusZeroSmoothLocusHomeomorph_comp`:
  a map from a Riemann surface into `curveSmoothLocus` that is differentiable at a point with a
  vertical, complex linear differential for the universal curve is so as a map into
  `GenusZeroSmoothLocus r` for `genusZeroNodalCurveFamily r`.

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

variable (r) in
/-- The identity of `Moduli (Fin 2 ⊕ Fin r)`, as a homeomorphism onto its re-modelled copy
`GenusZeroBase r`. -/
def genusZeroBaseHomeomorph : Moduli (Fin 2 ⊕ Fin r) ≃ₜ GenusZeroBase r :=
  remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _

variable (r) in
theorem genusZeroBaseHomeomorph_def :
    genusZeroBaseHomeomorph r = remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ :=
  (rfl)

variable (r) in
/-- The identity of `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as a homeomorphism onto its re-modelled
copy `GenusZeroSmoothLocus r`. -/
def genusZeroSmoothLocusHomeomorph : curveSmoothLocus (Fin 2 ⊕ Fin r) ≃ₜ GenusZeroSmoothLocus r :=
  remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _

variable (r) in
theorem genusZeroSmoothLocusHomeomorph_def :
    genusZeroSmoothLocusHomeomorph r =
      remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ :=
  (rfl)

variable {r : ℕ}

/-- `genusZeroBaseHomeomorph r` commutes with an action on `Moduli (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroBaseHomeomorph_smul {α : Type*} [SMul α (Moduli (Fin 2 ⊕ Fin r))] (a : α)
    (x : Moduli (Fin 2 ⊕ Fin r)) :
    genusZeroBaseHomeomorph r (a • x) = a • genusZeroBaseHomeomorph r x := by
  rw [genusZeroBaseHomeomorph_def, remodelHomeomorph_smul]

/-- The inverse of `genusZeroBaseHomeomorph r` commutes with an action on
`Moduli (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroBaseHomeomorph_symm_smul {α : Type*} [SMul α (Moduli (Fin 2 ⊕ Fin r))] (a : α)
    (x : GenusZeroBase r) :
    (genusZeroBaseHomeomorph r).symm (a • x) = a • (genusZeroBaseHomeomorph r).symm x := by
  rw [genusZeroBaseHomeomorph_def, remodelHomeomorph_symm_smul]

/-- `genusZeroSmoothLocusHomeomorph r` commutes with an action on
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroSmoothLocusHomeomorph_smul {α : Type*}
    [SMul α (curveSmoothLocus (Fin 2 ⊕ Fin r))] (a : α) (y : curveSmoothLocus (Fin 2 ⊕ Fin r)) :
    genusZeroSmoothLocusHomeomorph r (a • y) = a • genusZeroSmoothLocusHomeomorph r y := by
  rw [genusZeroSmoothLocusHomeomorph_def, remodelHomeomorph_smul]

/-- The inverse of `genusZeroSmoothLocusHomeomorph r` commutes with an action on
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroSmoothLocusHomeomorph_symm_smul {α : Type*}
    [SMul α (curveSmoothLocus (Fin 2 ⊕ Fin r))] (a : α) (y : GenusZeroSmoothLocus r) :
    (genusZeroSmoothLocusHomeomorph r).symm (a • y) =
      a • (genusZeroSmoothLocusHomeomorph r).symm y := by
  rw [genusZeroSmoothLocusHomeomorph_def, remodelHomeomorph_symm_smul]

/-- `genusZeroBaseHomeomorph r` is smooth, from the model of `Moduli (Fin 2 ⊕ Fin r)` to
`CurveChartModel 0 2 r`. -/
theorem contMDiff_genusZeroBaseHomeomorph :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)))
      𝓘(ℝ, CurveChartModel 0 2 r) ∞ (genusZeroBaseHomeomorph r) := by
  rw [genusZeroBaseHomeomorph_def]
  exact contMDiff_remodelHomeomorph

/-- The inverse of `genusZeroBaseHomeomorph r` is smooth, from `CurveChartModel 0 2 r` to the
model of `Moduli (Fin 2 ⊕ Fin r)`. -/
theorem contMDiff_genusZeroBaseHomeomorph_symm :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))) ∞
      (genusZeroBaseHomeomorph r).symm := by
  rw [genusZeroBaseHomeomorph_def]
  exact contMDiff_remodelHomeomorph_symm

/-! ### Smooth maps on the base -/

/-- **Relabelling is smooth on the base.** For a bijection `σ` of `Fin 2 ⊕ Fin r`, the
relabelling `forgetHomeomorph σ h`, read on `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroBase_forgetHomeomorph (σ : Fin 2 ⊕ Fin r ≃ Fin 2 ⊕ Fin r)
    (h : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r)) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (genusZeroBaseHomeomorph r ∘ forgetHomeomorph σ h ∘ (genusZeroBaseHomeomorph r).symm) :=
  contMDiff_genusZeroBaseHomeomorph.comp
    ((contMDiff_forgetHomeomorph σ h).comp contMDiff_genusZeroBaseHomeomorph_symm)

/-! ### Smooth maps on the smooth locus -/

variable [hr : Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-- `genusZeroSmoothLocusHomeomorph r` is smooth, from the model of
`curveSmoothLocus (Fin 2 ⊕ Fin r)` to `ModelProd (CurveChartModel 0 2 r) ℂ`. -/
theorem contMDiff_genusZeroSmoothLocusHomeomorph :
    ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞ (genusZeroSmoothLocusHomeomorph r) := by
  rw [genusZeroSmoothLocusHomeomorph_def]
  exact contMDiff_remodelHomeomorph

/-- The inverse of `genusZeroSmoothLocusHomeomorph r` is smooth, from
`ModelProd (CurveChartModel 0 2 r) ℂ` to the model of `curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
theorem contMDiff_genusZeroSmoothLocusHomeomorph_symm :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (genusZeroSmoothLocusHomeomorph r).symm := by
  rw [genusZeroSmoothLocusHomeomorph_def]
  exact contMDiff_remodelHomeomorph_symm

/-- **The sections of the marks are smooth.** For a label `i`, the section
`markSectionSmoothLocus i`, read from `GenusZeroBase r` to `GenusZeroSmoothLocus r`, is
smooth. -/
theorem contMDiff_genusZeroSmoothLocus_markSection (i : Fin 2 ⊕ Fin r) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
      (genusZeroSmoothLocusHomeomorph r ∘ markSectionSmoothLocus i ∘
        (genusZeroBaseHomeomorph r).symm) :=
  contMDiff_genusZeroSmoothLocusHomeomorph.comp
    ((contMDiff_markSection_curveSmoothLocus i).comp contMDiff_genusZeroBaseHomeomorph_symm)

/-- **The projection is smooth.** The inclusion of the smooth locus into
`Moduli (Option (Fin 2 ⊕ Fin r))` followed by the projection `proj` to `Moduli (Fin 2 ⊕ Fin r)`,
read from `GenusZeroSmoothLocus r` to `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroSmoothLocus_proj :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (genusZeroBaseHomeomorph r ∘ proj hr.out ∘
        ((↑) : curveSmoothLocus (Fin 2 ⊕ Fin r) → Moduli (Option (Fin 2 ⊕ Fin r))) ∘
        (genusZeroSmoothLocusHomeomorph r).symm) :=
  contMDiff_genusZeroBaseHomeomorph.comp
    ((isSubmersion_proj_curveSmoothLocus _).contMDiff.comp
      contMDiff_genusZeroSmoothLocusHomeomorph_symm)

/-! ### Differentiability of maps into the smooth locus -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map `f` into `curveSmoothLocus (Fin 2 ⊕ Fin r)` is differentiable at a point as a map into
`GenusZeroSmoothLocus r` exactly when it is differentiable there as a map into
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
theorem mdifferentiableAt_genusZeroSmoothLocus_comp_iff
    {f : N → curveSmoothLocus (Fin 2 ⊕ Fin r)} {x : N} :
    MDifferentiableAt J (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (genusZeroSmoothLocusHomeomorph r ∘ f) x ↔
      MDifferentiableAt J
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) f x := by
  rw [genusZeroSmoothLocusHomeomorph_def]
  exact mdifferentiableAt_remodelHomeomorph_comp_iff (by simp)

/-! ### The universal curve over the model of a curve chart -/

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
theorem genusZeroNodalCurveFamily_proj :
    (genusZeroNodalCurveFamily r).proj = genusZeroBaseHomeomorph r ∘ proj hr.out := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_proj, nodalCurveFamily_proj,
    genusZeroBaseHomeomorph_def]

/-- The projection of `genusZeroNodalCurveFamily r` sends a point `w` to `proj w`, read in
`GenusZeroBase r`. -/
@[simp]
theorem genusZeroNodalCurveFamily_proj_apply (w : Moduli (Option (Fin 2 ⊕ Fin r))) :
    (genusZeroNodalCurveFamily r).proj w = genusZeroBaseHomeomorph r (proj hr.out w) := by
  rw [genusZeroNodalCurveFamily_proj, Function.comp_apply]

variable (r) in
/-- The smooth locus `GenusZeroSmoothLocus r` of `genusZeroNodalCurveFamily r` is included in
`Moduli (Option (Fin 2 ⊕ Fin r))` by `Subtype.val`. -/
theorem genusZeroNodalCurveFamily_incl :
    (genusZeroNodalCurveFamily r).incl =
      ((↑) : curveSmoothLocus (Fin 2 ⊕ Fin r) → Moduli (Option (Fin 2 ⊕ Fin r))) ∘
        (genusZeroSmoothLocusHomeomorph r).symm := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_incl, nodalCurveFamily_incl,
    genusZeroSmoothLocusHomeomorph_def]

/-- The inclusion of the smooth locus of `genusZeroNodalCurveFamily r` sends a point `y` to its
point of `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as a point of `Moduli (Option (Fin 2 ⊕ Fin r))`. -/
@[simp]
theorem genusZeroNodalCurveFamily_incl_apply (y : GenusZeroSmoothLocus r) :
    (genusZeroNodalCurveFamily r).incl y =
      ((genusZeroSmoothLocusHomeomorph r).symm y : Moduli (Option (Fin 2 ⊕ Fin r))) := by
  rw [genusZeroNodalCurveFamily_incl, Function.comp_apply]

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
      (nodalCurveFamily (Fin 2 ⊕ Fin r)).fibre ((genusZeroBaseHomeomorph r).symm b) := by
  rw [genusZeroNodalCurveFamily_def, NodalCurveFamily.remodel_fibre, genusZeroBaseHomeomorph_def]

/-! ### Holomorphy of maps into the smooth locus -/

open TauCeti in
/-- **Holomorphy passes to the smooth locus of the model.** Let `f` map a Riemann surface `N` into
`curveSmoothLocus (Fin 2 ⊕ Fin r)` and be real differentiable at `z`, with a differential that
takes vertical values for `nodalCurveFamily (Fin 2 ⊕ Fin r)` and is complex linear from
multiplication by `i` to the complex structure of its fibre. Then `f` read in
`GenusZeroSmoothLocus r` is real differentiable at `z`, and its differential takes vertical values
for `genusZeroNodalCurveFamily r` and is complex linear from multiplication by `i` to the complex
structure of that fibre. -/
theorem mdifferentiableAt_and_isComplexLinear_genusZeroSmoothLocusHomeomorph_comp
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    {f : N → curveSmoothLocus (Fin 2 ⊕ Fin r)} {z : N}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) f z)
    (hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) f z w ∈
        (nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalSpace (f z))
    (hl : IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalStructure (f z)).toLinearMap
      (LinearMap.codRestrict _
        (mfderiv 𝓘(ℝ, ℂ)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
          f z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (genusZeroSmoothLocusHomeomorph r ∘ f) z ∧
      ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
          (genusZeroSmoothLocusHomeomorph r ∘ f) z w ∈
            (genusZeroNodalCurveFamily r).verticalSpace ((genusZeroSmoothLocusHomeomorph r ∘ f) z),
        IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          ((genusZeroNodalCurveFamily r).verticalStructure
            ((genusZeroSmoothLocusHomeomorph r ∘ f) z)).toLinearMap
          (LinearMap.codRestrict _
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
              (genusZeroSmoothLocusHomeomorph r ∘ f) z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) := by
  refine ⟨mdifferentiableAt_genusZeroSmoothLocus_comp_iff.2 hd, ?_⟩
  rw [genusZeroNodalCurveFamily_def, genusZeroSmoothLocusHomeomorph_def]
  exact ⟨fun w ↦
      NodalCurveFamily.mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace
        (nodalCurveFamily (Fin 2 ⊕ Fin r)) (genusZeroBaseModelDiffeomorph r)
        (genusZeroSmoothLocusModelDiffeomorph r) (hv w),
    NodalCurveFamily.isComplexLinear_codRestrict_mfderiv_remodelHomeomorph_comp
      (nodalCurveFamily (Fin 2 ⊕ Fin r)) (genusZeroBaseModelDiffeomorph r)
      (genusZeroSmoothLocusModelDiffeomorph r) hv hl⟩

end SymplecticGeometry

end

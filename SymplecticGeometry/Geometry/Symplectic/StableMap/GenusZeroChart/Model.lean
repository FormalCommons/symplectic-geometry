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
the smooth locus.

## Main definitions

* `SymplecticGeometry.genusZeroModelEquiv r`: the linear isometry
  `EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6)) ≃ₗᵢ[ℝ] CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroBase r`: `Moduli (Fin 2 ⊕ Fin r)`, as a smooth manifold modelled
  on `CurveChartModel 0 2 r`.
* `SymplecticGeometry.GenusZeroSmoothLocus r`: `curveSmoothLocus (Fin 2 ⊕ Fin r)`, as a smooth
  manifold modelled on `ModelProd (CurveChartModel 0 2 r) ℂ`, for `1 ≤ r`.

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

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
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
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) := by
  rw [← coe_remodelDiffeomorph, ← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph _ _).contMDiff.comp
    ((contMDiff_forgetHomeomorph σ h).comp (remodelDiffeomorph _ _).symm.contMDiff)

/-- **Relabelling the auxiliary marks is smooth on the base.** For a permutation `γ` of `Fin r`,
the map `w ↦ γ • w` of `Moduli (Fin 2 ⊕ Fin r)`, read on `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroBase_smul (γ : Equiv.Perm (Fin r)) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘
        (γ • · : Moduli (Fin 2 ⊕ Fin r) → Moduli (Fin 2 ⊕ Fin r)) ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) := by
  rw [← coe_remodelDiffeomorph, ← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph _ _).contMDiff.comp
    ((contMDiff_const_smul γ).comp (remodelDiffeomorph _ _).symm.contMDiff)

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
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm) := by
  rw [← coe_remodelDiffeomorph, ← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph _ _).contMDiff.comp
    ((contMDiff_const_smul γ).comp (remodelDiffeomorph _ _).symm.contMDiff)

/-- **The sections of the marks are smooth.** For a label `i`, the section
`markSectionSmoothLocus i`, read from `GenusZeroBase r` to `GenusZeroSmoothLocus r`, is
smooth. -/
theorem contMDiff_genusZeroSmoothLocus_markSection (i : Fin 2 ⊕ Fin r) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
      (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ markSectionSmoothLocus i ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm) := by
  rw [← coe_remodelDiffeomorph, ← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph _ _).contMDiff.comp
    ((contMDiff_markSection_curveSmoothLocus i).comp (remodelDiffeomorph _ _).symm.contMDiff)

/-- **The projection is smooth.** The inclusion of the smooth locus into
`Moduli (Option (Fin 2 ⊕ Fin r))` followed by the projection `proj` to `Moduli (Fin 2 ⊕ Fin r)`,
read from `GenusZeroSmoothLocus r` to `GenusZeroBase r`, is smooth. -/
theorem contMDiff_genusZeroSmoothLocus_proj :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _ ∘ proj hr.out ∘
        ((↑) : curveSmoothLocus (Fin 2 ⊕ Fin r) → Moduli (Option (Fin 2 ⊕ Fin r))) ∘
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm) := by
  rw [← coe_remodelDiffeomorph, ← coe_remodelDiffeomorph_symm]
  exact (remodelDiffeomorph _ _).contMDiff.comp
    ((isSubmersion_proj_curveSmoothLocus _).contMDiff.comp
      (remodelDiffeomorph _ _).symm.contMDiff)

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

end SymplecticGeometry

end

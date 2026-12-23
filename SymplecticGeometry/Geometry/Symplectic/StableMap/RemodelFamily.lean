/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalCurveFamily
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Endomorphism
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Submersion.Split
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Prod.Basic

/-!
# Families of nodal curves on a new model

A family of nodal curves `F : NodalCurveFamily I B X Y` can be moved to new models of its base and
of its smooth locus along diffeomorphisms of model spaces `Φ : H ≃ₘ⟮I, I'⟯ H'` and
`Ψ : ModelProd H ℂ ≃ₘ⟮I.prod 𝓘(ℝ, ℂ), I'.prod 𝓘(ℝ, ℂ)⟯ ModelProd H' ℂ`, for a model `I'` without
boundary: its base becomes `Remodel Φ B` and its smooth locus `Remodel Ψ Y`
(`SymplecticGeometry.Remodel`), while the total space `X` stays. The projection and the inclusion
are those of `F`, read through `remodelHomeomorph`, and the complex structure of each fibre is that
of `F`, carried by the derivative of the identity `Y → Remodel Ψ Y`, which maps the old vertical
tangent spaces onto the new ones. The node charts of `F` stay node charts, with their first
coordinate read in `Remodel Φ B`. For a continuous linear equivalence `e : E ≃L[ℝ] E'`, the case
`Φ = e.toDiffeomorph` and `Ψ = (e.prodCongr (.refl ℝ ℂ)).toDiffeomorphModelProd ∞` moves a family
over a base modelled on `E` to one over a base modelled on `E'` (the `example` at the end).

## Main definitions

* `SymplecticGeometry.NodalCurveFamily.remodel F Φ Ψ`: the family `F` on the new models.

## Main results

* `SymplecticGeometry.NodalCurveFamily.remodel_proj`, `remodel_incl`, `remodel_smoothLocus`,
  `remodel_nodes`, `remodel_fibre`: the projection, the inclusion, the smooth locus, the nodes and
  the fibres are those of `F`.
* `SymplecticGeometry.NodalCurveFamily.remodel_verticalSpace`,
  `SymplecticGeometry.NodalCurveFamily.mem_remodel_verticalSpace_iff`: a tangent vector is
  vertical for the new family exactly when its image under the derivative of the identity
  `Remodel Ψ Y → Y` is vertical for `F`.
* `SymplecticGeometry.NodalCurveFamily.mfderiv_remodel_verticalStructure_apply`: that derivative
  carries the fibre structures of the new family to those of `F`.
* `TauCeti.IsComplexLinear.comp_transport_symm`: complex linearity for an almost complex
  structure passes to its transport along a linear equivalence.

## Implementation notes

The smoothness of the new endomorphism fields comes from Tau Ceti's
`Diffeomorph.contMDiffAt_of_mfderiv_apply_eq`, applied as Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.pullback` applies it, and the complex structures on the
new vertical tangent spaces are transported with Tau Ceti's
`TauCeti.AlmostComplexStructure.transport`. The submersion property of the new projection comes
from Tau Ceti's `Manifold.IsSubmersion.comp_diffeomorph` and
`Manifold.IsSubmersion.diffeomorph_comp`; the first needs a model without boundary.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace TauCeti

/-- A map that is complex linear for an almost complex structure `J` on its source stays complex
linear for the transport of `J` along a linear equivalence `e`, once precomposed with `e.symm`. -/
theorem IsComplexLinear.comp_transport_symm {V V' W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W] [Module ℝ W] {J : AlmostComplexStructure V}
    {A : W →ₗ[ℝ] W} {f : V →ₗ[ℝ] W} (hf : IsComplexLinear J.toLinearMap A f) (e : V ≃ₗ[ℝ] V') :
    IsComplexLinear (J.transport e).toLinearMap A (f ∘ₗ e.symm.toLinearMap) :=
  hf.comp ((isComplexLinearMap_iff_isComplexLinear _ _ _).1
    (J.isComplexLinearMap_symm_transport e))

end TauCeti

namespace SymplecticGeometry

namespace NodalCurveFamily

open Bundle Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]
  (F : NodalCurveFamily I B X Y) (Φ : H ≃ₘ⟮I, I'⟯ H')
  (Ψ : ModelProd H ℂ ≃ₘ⟮I.prod 𝓘(ℝ, ℂ), I'.prod 𝓘(ℝ, ℂ)⟯ ModelProd H' ℂ)

/-- The derivative at `y` of the identity `Remodel Ψ Y → Y`, as a linear equivalence of tangent
spaces. -/
private abbrev remodelTangentEquiv (y : Remodel Ψ Y) :
    TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, ℂ)) ((remodelDiffeomorph Ψ Y).symm y) :=
  (remodelDiffeomorph Ψ Y).symm.mfderivToContinuousLinearEquiv (by simp) y

/-- The map `F.proj ∘ F.incl` read on the new models is the old one between the two identities. -/
private theorem comp_remodel_eq :
    (remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm) =
      remodelDiffeomorph Φ B ∘ (F.proj ∘ F.incl) ∘ (remodelDiffeomorph Ψ Y).symm := by
  rw [coe_remodelDiffeomorph, coe_remodelDiffeomorph_symm]
  -- The two sides differ only in how the compositions are bracketed.
  rfl

/-- The fibre of the projection read in `Remodel Φ B` over `b` is the fibre of `F.proj` over the
same point of `B`. -/
private theorem preimage_remodel_proj (b : Remodel Φ B) :
    (remodelHomeomorph Φ B ∘ F.proj) ⁻¹' {b} = F.proj ⁻¹' {(remodelHomeomorph Φ B).symm b} := by
  ext x
  exact (remodelHomeomorph Φ B).toEquiv.eq_symm_apply.symm

/-- The vertical tangent spaces of the family on the new models are the images of the old ones
under the inverse of the derivative of the identity `Remodel Ψ Y → Y`. -/
private theorem ker_mfderiv_comp_remodel (y : Remodel Ψ Y) :
    (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
        ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker =
      (F.verticalSpace ((remodelDiffeomorph Ψ Y).symm y)).map
        ((remodelTangentEquiv Ψ y).symm : _ →ₗ[ℝ] _) := by
  have hf : MDifferentiableAt (I'.prod 𝓘(ℝ, ℂ)) I
      ((F.proj ∘ F.incl) ∘ (remodelDiffeomorph Ψ Y).symm) y :=
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp)).comp y
      ((remodelDiffeomorph Ψ Y).symm.mdifferentiable (by simp) y)
  rw [comp_remodel_eq,
    ((remodelDiffeomorph Φ B).isLocalDiffeomorph _).ker_mfderiv_comp (by simp) hf,
    ((remodelDiffeomorph Ψ Y).symm.isLocalDiffeomorph y).mfderiv_comp (by simp),
    ← Diffeomorph.mfderivToContinuousLinearEquiv_coe (hn := by simp),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp]
  exact Submodule.comap_equiv_eq_map_symm (remodelTangentEquiv Ψ y).toLinearEquiv _

/-- The vertical tangent spaces of `F` and of the family on the new models, as linearly
equivalent spaces. -/
private abbrev verticalSpaceEquiv (y : Remodel Ψ Y) :
    F.verticalSpace ((remodelDiffeomorph Ψ Y).symm y) ≃ₗ[ℝ]
      (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
        ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker :=
  (remodelTangentEquiv Ψ y).symm.toLinearEquiv.ofSubmodules _ _
    (ker_mfderiv_comp_remodel F Φ Ψ y).symm

/-- The inverse of `verticalSpaceEquiv` acts on tangent vectors as the derivative of the identity
`Remodel Ψ Y → Y`. -/
private theorem coe_verticalSpaceEquiv_symm_apply (y : Remodel Ψ Y)
    (v : (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
      ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker) :
    ((verticalSpaceEquiv F Φ Ψ y).symm v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) _) =
      mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y v := by
  rw [← Diffeomorph.mfderivToContinuousLinearEquiv_apply (hn := by simp)]
  simp [verticalSpaceEquiv]

/-- The derivative of the identity `Remodel Ψ Y → Y` carries the transported fibre structure to
that of `F`. -/
private theorem mfderiv_transport_apply (y : Remodel Ψ Y)
    (v : (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
      ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker) :
    mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y
        ((F.verticalStructure ((remodelDiffeomorph Ψ Y).symm y)).transport
          (verticalSpaceEquiv F Φ Ψ y) v) =
      F.verticalStructure ((remodelDiffeomorph Ψ Y).symm y)
        ((verticalSpaceEquiv F Φ Ψ y).symm v) := by
  rw [AlmostComplexStructure.transport_apply, LinearEquiv.ofSubmodules_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv,
    ← Diffeomorph.mfderivToContinuousLinearEquiv_apply (hn := by simp),
    ContinuousLinearEquiv.apply_symm_apply]

/-- The endomorphism field of the tangent bundle of `Remodel Ψ Y` that a field `J` of `Y`
induces: conjugation by the derivatives of the identity. -/
private abbrev remodelEndomorphism
    (J : ∀ y : Y, TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y)
    (y : Remodel Ψ Y) :
    TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y :=
  ((remodelTangentEquiv Ψ y).symm : _ →L[ℝ] _) ∘L J ((remodelDiffeomorph Ψ Y).symm y) ∘L
    (remodelTangentEquiv Ψ y : _ →L[ℝ] _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The induced endomorphism field is smooth at each point where `J` is smooth. -/
private theorem contMDiffAt_remodelEndomorphism
    {J : ∀ y : Y, TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y}
    {y : Remodel Ψ Y}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E × ℂ) →L[ℝ] (E × ℂ))) ∞
      (fun y ↦ TotalSpace.mk' ((E × ℂ) →L[ℝ] (E × ℂ))
        (E := fun y : Y ↦ TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y)
        y (J y)) ((remodelDiffeomorph Ψ Y).symm y)) :
    ContMDiffAt (I'.prod 𝓘(ℝ, ℂ)) ((I'.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E' × ℂ) →L[ℝ] (E' × ℂ))) ∞
      (fun y ↦ TotalSpace.mk' ((E' × ℂ) →L[ℝ] (E' × ℂ))
        (E := fun y : Remodel Ψ Y ↦
          TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y)
        y (remodelEndomorphism Ψ J y)) y := by
  have h := (remodelDiffeomorph Ψ Y).symm.contMDiffAt_of_mfderiv_apply_eq (m := ∞) le_rfl
    (P := Remodel Ψ Y) (IP := I'.prod 𝓘(ℝ, ℂ)) (Q := Y) (IQ := I.prod 𝓘(ℝ, ℂ))
    (g := (remodelDiffeomorph Ψ Y).symm) (A := fun _ ↦ remodelEndomorphism Ψ J)
    (B := fun _ ↦ J) (p := y) (x := y)
    (.of_forall fun r v ↦ by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (hn := by simp)]
      exact (remodelTangentEquiv Ψ r.2).apply_symm_apply _)
    ((remodelDiffeomorph Ψ Y).symm.contMDiff.contMDiffAt)
    (hJ.comp ((remodelDiffeomorph Ψ Y).symm y, (remodelDiffeomorph Ψ Y).symm y) contMDiffAt_snd)
  exact h.comp (f := fun y : Remodel Ψ Y ↦ (y, y)) y (contMDiffAt_id.prodMk contMDiffAt_id)

/-- A node chart of `F` is a node chart of the family on the new models, once its first
coordinate is read in `Remodel Φ B`. -/
private theorem isNodeChart_remodel {x : X} {U : Set X} {V : Set B} {t : B → ℂ}
    {φ : X → B × ℂ × ℂ} (h : IsNodeChart I F.proj F.incl F.verticalStructure x U V t φ) :
    IsNodeChart I' (remodelHomeomorph Φ B ∘ F.proj) (F.incl ∘ (remodelHomeomorph Ψ Y).symm)
      (fun y ↦ (F.verticalStructure ((remodelDiffeomorph Ψ Y).symm y)).transport
        (verticalSpaceEquiv F Φ Ψ y))
      x U ((remodelHomeomorph Φ B).symm ⁻¹' V) (t ∘ (remodelHomeomorph Φ B).symm)
      (Prod.map (remodelHomeomorph Φ B) id ∘ φ) := by
  have hsnd : (fun y ↦ ((Prod.map (remodelHomeomorph Φ B) id ∘ φ)
      ((F.incl ∘ (remodelHomeomorph Ψ Y).symm) y)).2) =
        (fun y ↦ (φ (F.incl y)).2) ∘ (remodelDiffeomorph Ψ Y).symm := by
    rw [coe_remodelDiffeomorph_symm]
    -- Both sides are `fun y ↦ (φ (F.incl ((remodelHomeomorph Ψ Y).symm y))).2`.
    rfl
  have hU : (F.incl ∘ (remodelHomeomorph Ψ Y).symm) ⁻¹' U =
      (remodelDiffeomorph Ψ Y).symm ⁻¹' (F.incl ⁻¹' U) := by
    rw [coe_remodelDiffeomorph_symm, Set.preimage_comp]
  refine
    { isOpen_source := h.isOpen_source
      mem_source := h.mem_source
      isOpen_base := h.isOpen_base.preimage (remodelHomeomorph Φ B).symm.continuous
      contMDiffOn_gluingParam := ?_
      isEmbedding := ?_
      image_eq := ?_
      fst_apply := fun x' hx' ↦ by simp [h.fst_apply x' hx']
      apply_self := by simp [h.apply_self]
      notMem_range_iff := fun x' hx' ↦ by
        rw [(remodelHomeomorph Ψ Y).symm.surjective.range_comp, Function.comp_apply,
          Prod.map_snd, id_eq]
        exact h.notMem_range_iff x' hx'
      contMDiffOn_snd := ?_
      isComplexLinear := ?_ }
  · rw [← coe_remodelDiffeomorph_symm]
    exact h.contMDiffOn_gluingParam.comp (remodelDiffeomorph Φ B).symm.contMDiff.contMDiffOn
      fun _ hb ↦ hb
  · exact ((remodelHomeomorph Φ B).prodCongr (Homeomorph.refl (ℂ × ℂ))).isEmbedding.comp
      h.isEmbedding
  · rw [Set.image_comp, h.image_eq]
    ext ⟨b, z, w⟩
    constructor
    · rintro ⟨⟨b', z', w'⟩, hq, hp⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      simpa using hq
    · intro hp
      exact ⟨((remodelHomeomorph Φ B).symm b, z, w), by simpa using hp, by simp⟩
  · rw [hsnd, hU]
    exact h.contMDiffOn_snd.comp (remodelDiffeomorph Ψ Y).symm.contMDiff.contMDiffOn
      fun _ hy ↦ hy
  · intro y hy
    rw [hU] at hy
    have hD := (mfderiv_congr (I := I'.prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ)) (x := y) hsnd).trans
      (((remodelDiffeomorph Ψ Y).symm.isLocalDiffeomorph y).mfderiv_comp (by simp)
        (fun y ↦ (φ (F.incl y)).2))
    convert (h.isComplexLinear _ hy).comp_transport_symm (verticalSpaceEquiv F Φ Ψ y) using 1
    refine LinearMap.ext fun v ↦ ?_
    -- The two sides agree up to the identification of `TangentSpace 𝓘(ℝ, ℂ × ℂ) _` with `ℂ × ℂ`.
    refine (DFunLike.congr_fun hD (v : TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y)).trans (congrArg
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (φ (F.incl y)).2)
        ((remodelDiffeomorph Ψ Y).symm y)) ?_)
    rw [LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, coe_verticalSpaceEquiv_symm_apply,
      ContinuousLinearMap.coe_coe]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ B]

/-- The family `F` on the new models: the base `Remodel Φ B` and the smooth locus
`Remodel Ψ Y`, with the same total space `X`. The projection and the inclusion are those of `F`,
read through `remodelHomeomorph`; the complex structure of each fibre is that of `F`, carried by
the derivative of the identity `Y → Remodel Ψ Y`; and each node chart of `F` is a node chart of
the new family once its first coordinate is read in `Remodel Φ B`. The new model `I'` has no
boundary, so that the projection read on `Remodel Ψ Y` is still a submersion. -/
def remodel [I'.Boundaryless] : NodalCurveFamily I' (Remodel Φ B) X (Remodel Ψ Y) where
  proj := remodelHomeomorph Φ B ∘ F.proj
  isProperMap_proj := (remodelHomeomorph Φ B).isProperMap.comp F.isProperMap_proj
  surjective_proj := (remodelHomeomorph Φ B).surjective.comp F.surjective_proj
  incl := F.incl ∘ (remodelHomeomorph Ψ Y).symm
  isOpenEmbedding_incl := F.isOpenEmbedding_incl.comp (remodelHomeomorph Ψ Y).symm.isOpenEmbedding
  finite_compl_range_inter_preimage b := by
    rw [(remodelHomeomorph Ψ Y).symm.surjective.range_comp,
      F.preimage_remodel_proj]
    exact F.finite_compl_range_inter_preimage _
  preimage_subset_closure b := by
    rw [(remodelHomeomorph Ψ Y).symm.surjective.range_comp,
      F.preimage_remodel_proj]
    exact F.preimage_subset_closure _
  isSubmersion_proj_comp_incl := by
    rw [comp_remodel_eq]
    exact ((F.isSubmersion_proj_comp_incl.comp_diffeomorph (remodelDiffeomorph Ψ Y).symm
      (by simp)).diffeomorph_comp (remodelDiffeomorph Φ B) (by simp))
  verticalStructure y :=
    (F.verticalStructure ((remodelDiffeomorph Ψ Y).symm y)).transport (verticalSpaceEquiv F Φ Ψ y)
  exists_contMDiffOn_restrict y₀ := by
    obtain ⟨U, hU, J, hJ, hJU⟩ := F.exists_contMDiffOn_restrict ((remodelDiffeomorph Ψ Y).symm y₀)
    refine ⟨(remodelDiffeomorph Ψ Y).symm ⁻¹' interior U,
      (remodelDiffeomorph Ψ Y).symm.continuous.continuousAt.preimage_mem_nhds
        (interior_mem_nhds.2 hU), remodelEndomorphism Ψ J,
      fun y hy ↦ (contMDiffAt_remodelEndomorphism Ψ
        (hJ.contMDiffAt (mem_interior_iff_mem_nhds.1 hy))).contMDiffWithinAt, fun y hy v ↦ ?_⟩
    rw [AlmostComplexStructure.transport_apply, LinearEquiv.ofSubmodules_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ← hJU _ (interior_subset hy),
      coe_verticalSpaceEquiv_symm_apply,
      ← Diffeomorph.mfderivToContinuousLinearEquiv_apply (hn := by simp)]
    simp only [remodelEndomorphism, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exists_nodeChart x hx := by
    rw [(remodelHomeomorph Ψ Y).symm.surjective.range_comp] at hx
    obtain ⟨U, V, t, φ, h⟩ := F.exists_nodeChart x hx
    exact ⟨_, _, _, _, F.isNodeChart_remodel Φ Ψ h⟩

section API

variable [I'.Boundaryless]

@[simp]
theorem remodel_proj : (F.remodel Φ Ψ).proj = remodelHomeomorph Φ B ∘ F.proj :=
  (rfl)

@[simp]
theorem remodel_incl : (F.remodel Φ Ψ).incl = F.incl ∘ (remodelHomeomorph Ψ Y).symm :=
  (rfl)

/-- The smooth locus of the family on the new models is that of `F`. -/
@[simp]
theorem remodel_smoothLocus : (F.remodel Φ Ψ).smoothLocus = F.smoothLocus := by
  rw [smoothLocus_def, smoothLocus_def, remodel_incl,
    (remodelHomeomorph Ψ Y).symm.surjective.range_comp]

/-- The nodes of the family on the new models are those of `F`. -/
@[simp]
theorem remodel_nodes : (F.remodel Φ Ψ).nodes = F.nodes := by
  rw [nodes_def, nodes_def, remodel_smoothLocus]

/-- The fibre of the family on the new models over a point `b` is the fibre of `F` over the same
point of `B`. -/
@[simp]
theorem remodel_fibre (b : Remodel Φ B) :
    (F.remodel Φ Ψ).fibre b = F.fibre ((remodelHomeomorph Φ B).symm b) := by
  rw [fibre_def, fibre_def, remodel_proj, preimage_remodel_proj]

/-- A tangent vector of `Remodel Ψ Y` at `y` is vertical for the family on the new models if and
only if its image under the derivative of the identity `Remodel Ψ Y → Y` is vertical for `F`. -/
theorem mem_remodel_verticalSpace_iff {y : Remodel Ψ Y}
    {v : TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y} :
    v ∈ (F.remodel Φ Ψ).verticalSpace y ↔
      mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y v ∈
        F.verticalSpace ((remodelDiffeomorph Ψ Y).symm y) := by
  rw [verticalSpace_def, remodel_proj, remodel_incl, ker_mfderiv_comp_remodel,
    ← Diffeomorph.mfderivToContinuousLinearEquiv_apply (hn := by simp)]
  exact Submodule.mem_map_equiv (e := (remodelTangentEquiv Ψ y).symm.toLinearEquiv) _

/-- The vertical tangent spaces of the family on the new models are the preimages of those of `F`
under the derivative of the identity `Remodel Ψ Y → Y`. -/
@[simp]
theorem remodel_verticalSpace (y : Remodel Ψ Y) :
    (F.remodel Φ Ψ).verticalSpace y =
      (F.verticalSpace ((remodelDiffeomorph Ψ Y).symm y)).comap
        (mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y).toLinearMap :=
  Submodule.ext fun _ ↦ F.mem_remodel_verticalSpace_iff Φ Ψ

/-- The derivative of the identity `Remodel Ψ Y → Y` carries the fibre structure of the family on
the new models to that of `F`. -/
theorem mfderiv_remodel_verticalStructure_apply (y : Remodel Ψ Y)
    (v : (F.remodel Φ Ψ).verticalSpace y) :
    mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y
        ((F.remodel Φ Ψ).verticalStructure y v) =
      F.verticalStructure ((remodelDiffeomorph Ψ Y).symm y)
        ⟨_, (F.mem_remodel_verticalSpace_iff Φ Ψ).1 v.property⟩ := by
  have hv : (verticalSpaceEquiv F Φ Ψ y).symm v =
      ⟨_, (F.mem_remodel_verticalSpace_iff Φ Ψ).1 v.property⟩ :=
    Subtype.ext (coe_verticalSpaceEquiv_symm_apply F Φ Ψ y v)
  rw [← hv]
  -- The fibre structure of `F.remodel Φ Ψ` is, by definition, that of `F` transported along
  -- `verticalSpaceEquiv`.
  exact mfderiv_transport_apply F Φ Ψ y v

end API

section ContinuousLinearEquiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd E ℂ) Y] [IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞ Y]

/-- A continuous linear equivalence `e : E ≃L[ℝ] E'` moves a family over a base modelled on `E`
to one over a base modelled on `E'`. -/
example (F : NodalCurveFamily 𝓘(ℝ, E) B X Y) (e : E ≃L[ℝ] E') :
    NodalCurveFamily 𝓘(ℝ, E') (Remodel e.toDiffeomorph B) X
      (Remodel ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y) :=
  F.remodel _ _

end ContinuousLinearEquiv

end NodalCurveFamily

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalCurveFamily
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import TauCeti.Geometry.Symplectic.Transport
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Submersion.Split
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Endomorphism
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Vertical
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
over a base modelled on `E` to one over a base modelled on `E'`; there, the derivative of the
identity `Remodel Ψ Y → Y` applies `e.symm` to the first component of a tangent vector.

## Main definitions

* `SymplecticGeometry.NodalCurveFamily.remodel F Φ Ψ`: the family `F` on the new models.

## Main results

* `SymplecticGeometry.NodalCurveFamily.remodel_proj`, `remodel_incl`, `remodel_smoothLocus`,
  `remodel_nodes`, `remodel_fibre`: the projection, the inclusion, the smooth locus, the nodes and
  the fibres are those of `F`.
* `SymplecticGeometry.NodalCurveFamily.isNodeChart_remodel`: a node chart of `F` is a node chart
  of `F.remodel Φ Ψ`, with its first coordinate read in `Remodel Φ B`.
* `SymplecticGeometry.NodalCurveFamily.remodel_verticalSpace`,
  `SymplecticGeometry.NodalCurveFamily.mem_remodel_verticalSpace_iff`: a tangent vector is
  vertical for the new family exactly when its image under the derivative of the identity
  `Remodel Ψ Y → Y` is vertical for `F`.
* `SymplecticGeometry.NodalCurveFamily.mfderiv_remodel_verticalStructure_apply`: that derivative
  carries the fibre structures of the new family to those of `F`.
* `SymplecticGeometry.NodalCurveFamily.mem_remodel_prodCongr_verticalSpace_iff`,
  `SymplecticGeometry.NodalCurveFamily.coe_remodel_prodCongr_verticalStructure_apply`: for
  `Ψ = (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞`, a vector `v` is
  vertical for the new family exactly when `(e.symm v.1, v.2)` is vertical for `F`, and the new
  fibre structure is that of `F` on `(e.symm v.1, v.2)`, followed by `Prod.map e id`.
* `SymplecticGeometry.NodalCurveFamily.mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace`,
  `SymplecticGeometry.NodalCurveFamily.isComplexLinear_codRestrict_mfderiv_remodelHomeomorph_comp`:
  if the differential of a map `f : N → Y` at `z` takes vertical values for `F`
  and is complex linear from an endomorphism `j` of the tangent space at `z` to the fibre
  structure of `F`, then the differential of `f` read into `Remodel Ψ Y` takes vertical values
  for `F.remodel Φ Ψ` and is complex linear from `j` to the fibre structure of `F.remodel Φ Ψ`.

## Implementation notes

The new endomorphism fields are those of `F` conjugated by the derivatives of the identity
`Remodel Ψ Y → Y`, smooth by `Diffeomorph.contMDiffAt_inverse_mfderiv_comp_comp`. The vertical
tangent spaces of `F` and of the new family are identified by `Diffeomorph.mfderivKerEquiv`, and
the complex structures on the new ones are transported along it with Tau Ceti's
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

/-- The vertical tangent spaces of the family on the new models are those of
`(F.proj ∘ F.incl) ∘ (remodelDiffeomorph Ψ Y).symm`: reading the base in `Remodel Φ B` does not
change them. -/
private theorem ker_mfderiv_comp_remodel (y : Remodel Ψ Y) :
    (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
        ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker =
      (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I ((F.proj ∘ F.incl) ∘ (remodelDiffeomorph Ψ Y).symm) y).ker := by
  have hf : MDifferentiableAt (I'.prod 𝓘(ℝ, ℂ)) I
      ((F.proj ∘ F.incl) ∘ (remodelDiffeomorph Ψ Y).symm) y :=
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp)).comp y
      ((remodelDiffeomorph Ψ Y).symm.mdifferentiable (by simp) y)
  rw [comp_remodel_eq,
    ((remodelDiffeomorph Φ B).isLocalDiffeomorph _).ker_mfderiv_comp (by simp) hf]

/-- The vertical tangent spaces of `F` and of the family on the new models, as linearly
equivalent spaces: the inverse of the derivative of the identity `Remodel Ψ Y → Y`, restricted to
vertical spaces. -/
private abbrev verticalSpaceEquiv (y : Remodel Ψ Y) :
    F.verticalSpace ((remodelDiffeomorph Ψ Y).symm y) ≃ₗ[ℝ]
      (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
        ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker :=
  ((LinearEquiv.ofEq _ _ (ker_mfderiv_comp_remodel F Φ Ψ y)).trans
    ((remodelDiffeomorph Ψ Y).symm.mfderivKerEquiv I (by simp) rfl y).toLinearEquiv).symm

/-- The inverse of `verticalSpaceEquiv` is the derivative of the identity `Remodel Ψ Y → Y`, on
vertical vectors. -/
private theorem coe_verticalSpaceEquiv_symm_apply (y : Remodel Ψ Y)
    (v : (mfderiv (I'.prod 𝓘(ℝ, ℂ)) I'
      ((remodelHomeomorph Φ B ∘ F.proj) ∘ (F.incl ∘ (remodelHomeomorph Ψ Y).symm)) y).ker) :
    ((verticalSpaceEquiv F Φ Ψ y).symm v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) _) =
      mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y v :=
  -- `(verticalSpaceEquiv F Φ Ψ y).symm v` is `mfderivKerEquiv` applied to `v`, read in the
  -- kernel that `ker_mfderiv_comp_remodel` gives.
  (remodelDiffeomorph Ψ Y).symm.coe_mfderivKerEquiv_apply (IB := I) (by simp) rfl y
    (LinearEquiv.ofEq _ _ (ker_mfderiv_comp_remodel F Φ Ψ y) v)

/-- A node chart of `F` is a node chart of the family on the new models, once its first
coordinate is read in `Remodel Φ B`, stated with the data of `remodel` before it is defined
(`isNodeChart_remodel` states it with those of `F.remodel Φ Ψ`). -/
private theorem isNodeChart_remodel_aux {x : X} {U : Set X} {V : Set B} {t : B → ℂ}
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
  · rw [Set.image_comp, h.image_eq, ← Homeomorph.refl_apply (ℂ × ℂ), ← Homeomorph.coe_prodCongr,
      Homeomorph.image_eq_preimage_symm]
    ext p
    simp
  · rw [hsnd, hU]
    exact h.contMDiffOn_snd.comp (remodelDiffeomorph Ψ Y).symm.contMDiff.contMDiffOn
      fun _ hy ↦ hy
  · intro y hy
    rw [hU] at hy
    have hD := (mfderiv_congr (I := I'.prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ)) (x := y) hsnd).trans
      (((remodelDiffeomorph Ψ Y).symm.isLocalDiffeomorph y).mfderiv_comp (by simp)
        (fun y ↦ (φ (F.incl y)).2))
    convert (h.isComplexLinear _ hy).comp ((isComplexLinearMap_iff_isComplexLinear _ _ _).1
      ((F.verticalStructure _).isComplexLinearMap_symm_transport (verticalSpaceEquiv F Φ Ψ y)))
      using 1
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
        (interior_mem_nhds.2 hU),
      fun y ↦
        (mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y).inverse ∘L
          J ((remodelDiffeomorph Ψ Y).symm y) ∘L
            mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm y,
      fun y hy ↦ ((remodelDiffeomorph Ψ Y).symm.contMDiffAt_inverse_mfderiv_comp_comp le_rfl
        (hJ.contMDiffAt (mem_interior_iff_mem_nhds.1 hy))).contMDiffWithinAt, fun y hy v ↦ ?_⟩
    rw [AlmostComplexStructure.transport_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← coe_verticalSpaceEquiv_symm_apply,
      hJU _ (interior_subset hy)]
    conv_lhs => rw [← (verticalSpaceEquiv F Φ Ψ y).symm_apply_apply (F.verticalStructure _ _),
      coe_verticalSpaceEquiv_symm_apply,
      ((remodelDiffeomorph Ψ Y).symm.isInvertible_mfderiv (by simp)).inverse_apply_self]
  exists_nodeChart x hx := by
    rw [(remodelHomeomorph Ψ Y).symm.surjective.range_comp] at hx
    obtain ⟨U, V, t, φ, h⟩ := F.exists_nodeChart x hx
    exact ⟨_, _, _, _, F.isNodeChart_remodel_aux Φ Ψ h⟩

section API

variable [I'.Boundaryless]

@[simp]
theorem remodel_proj : (F.remodel Φ Ψ).proj = remodelHomeomorph Φ B ∘ F.proj :=
  (rfl)

@[simp]
theorem remodel_incl : (F.remodel Φ Ψ).incl = F.incl ∘ (remodelHomeomorph Ψ Y).symm :=
  (rfl)

/-- **Node charts move to the new models.** A node chart `φ` of `F` at `x`, over `V` with gluing
parameter `t`, is a node chart of `F.remodel Φ Ψ` at `x` once its first coordinate is read in
`Remodel Φ B`: it lies over the preimage of `V` in `Remodel Φ B`, with the gluing parameter `t`
read on `Remodel Φ B`. -/
theorem isNodeChart_remodel {x : X} {U : Set X} {V : Set B} {t : B → ℂ}
    {φ : X → B × ℂ × ℂ} (h : IsNodeChart I F.proj F.incl F.verticalStructure x U V t φ) :
    IsNodeChart I' (F.remodel Φ Ψ).proj (F.remodel Φ Ψ).incl (F.remodel Φ Ψ).verticalStructure
      x U ((remodelHomeomorph Φ B).symm ⁻¹' V) (t ∘ (remodelHomeomorph Φ B).symm)
      (Prod.map (remodelHomeomorph Φ B) id ∘ φ) :=
  F.isNodeChart_remodel_aux Φ Ψ h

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
  rw [verticalSpace_def, remodel_proj, remodel_incl, ker_mfderiv_comp_remodel]
  refine ⟨fun hv ↦ ?_, fun hw ↦ ?_⟩
  · simpa using
      ((remodelDiffeomorph Ψ Y).symm.mfderivKerEquiv I (by simp) rfl y ⟨v, hv⟩).property
  · have := (((remodelDiffeomorph Ψ Y).symm.mfderivKerEquiv I (by simp) rfl y).symm
      ⟨_, hw⟩).property
    simp only [Diffeomorph.coe_mfderivKerEquiv_symm_apply] at this
    rwa [← Diffeomorph.mfderivToContinuousLinearEquiv_apply (hn := by simp),
      ContinuousLinearEquiv.symm_apply_apply] at this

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
  -- The fibre structure of `F.remodel Φ Ψ` is, by definition, that of `F` transported along
  -- `verticalSpaceEquiv`.
  have hJ : ((F.remodel Φ Ψ).verticalStructure y v : TangentSpace (I'.prod 𝓘(ℝ, ℂ)) y) =
      verticalSpaceEquiv F Φ Ψ y
        (F.verticalStructure _ ((verticalSpaceEquiv F Φ Ψ y).symm v)) :=
    congrArg Subtype.val (AlmostComplexStructure.transport_apply _ _ _)
  rw [← hv, hJ, ← coe_verticalSpaceEquiv_symm_apply, LinearEquiv.symm_apply_apply]

variable {E'' G : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace G]
  {J : ModelWithCorners ℝ E'' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- If the differential of a map `f : N → Y` at `z` sends `v` to a vector that is vertical for
`F`, then the differential of `f` read into `Remodel Ψ Y` sends `v` to a vector that is vertical
for `F.remodel Φ Ψ`. -/
theorem mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace {f : N → Y} {z : N}
    {v : TangentSpace J z}
    (hv : mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z v ∈ F.verticalSpace (f z)) :
    mfderiv J (I'.prod 𝓘(ℝ, ℂ)) (remodelHomeomorph Ψ Y ∘ f) z v ∈
      (F.remodel Φ Ψ).verticalSpace ((remodelHomeomorph Ψ Y ∘ f) z) := by
  rw [mem_remodel_verticalSpace_iff, ← coe_remodelDiffeomorph,
    Diffeomorph.mfderiv_diffeomorph_comp _ (by simp), ContinuousLinearMap.comp_apply,
    Function.comp_apply, Diffeomorph.mfderiv_symm_apply_mfderiv_apply _ (by simp),
    Diffeomorph.symm_apply_apply]
  exact hv

/-- Let the differential of a map `f : N → Y` at `z` take vertical values for `F` and be complex
linear from an endomorphism `j` of the tangent space at `z` to the fibre structure of `F`. Then
the differential of `f` read into `Remodel Ψ Y`, which takes vertical values for `F.remodel Φ Ψ`
(`mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace`), is complex linear from `j` to the
fibre structure of `F.remodel Φ Ψ`. -/
theorem isComplexLinear_codRestrict_mfderiv_remodelHomeomorph_comp {f : N → Y}
    {z : N} {j : TangentSpace J z →ₗ[ℝ] TangentSpace J z}
    (hv : ∀ v, mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z v ∈ F.verticalSpace (f z))
    (h : IsComplexLinear j (F.verticalStructure (f z)).toLinearMap
      (LinearMap.codRestrict _
        (mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z : TangentSpace J z →ₗ[ℝ] _) hv)) :
    IsComplexLinear j
      ((F.remodel Φ Ψ).verticalStructure ((remodelHomeomorph Ψ Y ∘ f) z)).toLinearMap
      (LinearMap.codRestrict _
        (mfderiv J (I'.prod 𝓘(ℝ, ℂ)) (remodelHomeomorph Ψ Y ∘ f) z :
          TangentSpace J z →ₗ[ℝ] _)
        fun v ↦ F.mfderiv_remodelHomeomorph_comp_mem_remodel_verticalSpace Φ Ψ (hv v)) := by
  refine isComplexLinear_of_apply fun w ↦ Subtype.ext ?_
  -- The fibre structure of `F` at a point equal to `f z`, on a vector equal to the image of `w`.
  have key (p : Y) (hp : p = f z) (a : F.verticalSpace p)
      (ha : (a : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) = mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z w) :
      ((F.verticalStructure p).toLinearMap a : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) =
        mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z (j w) := by
    subst hp
    obtain ⟨a, ha'⟩ := a
    subst ha
    exact (congrArg Subtype.val (h.apply w)).symm
  have hp : (remodelDiffeomorph Ψ Y).symm ((remodelHomeomorph Ψ Y ∘ f) z) = f z := by
    rw [coe_remodelDiffeomorph_symm, Function.comp_apply, Homeomorph.symm_apply_apply]
  -- The derivative of the identity `Remodel Ψ Y → Y` undoes that of `Y → Remodel Ψ Y`.
  have hd (u : TangentSpace J z) :
      mfderiv (I'.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (remodelDiffeomorph Ψ Y).symm
          ((remodelHomeomorph Ψ Y ∘ f) z)
          (mfderiv J (I'.prod 𝓘(ℝ, ℂ)) (remodelHomeomorph Ψ Y ∘ f) z u) =
        mfderiv J (I.prod 𝓘(ℝ, ℂ)) f z u := by
    rw [← coe_remodelDiffeomorph, Diffeomorph.mfderiv_diffeomorph_comp _ (by simp),
      ContinuousLinearMap.comp_apply, Function.comp_apply,
      Diffeomorph.mfderiv_symm_apply_mfderiv_apply _ (by simp)]
  refine Function.LeftInverse.injective (fun v ↦
    (remodelDiffeomorph Ψ Y).symm.mfderiv_symm_apply_mfderiv_apply (by simp) _ v) ?_
  rw [LinearMap.codRestrict_apply, ContinuousLinearMap.coe_coe, hd,
    mfderiv_remodel_verticalStructure_apply]
  refine (key _ hp _ ?_).symm
  rw [Subtype.coe_mk, LinearMap.codRestrict_apply, ContinuousLinearMap.coe_coe, hd]

end API

section ContinuousLinearEquiv

/-! ### Re-modelling along a continuous linear equivalence

For `e : E ≃L[ℝ] E'`, the smooth locus of a family over a base modelled on `E` can be re-modelled
along `(e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞`, and its base along
any diffeomorphism `Φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ E'`, such as `e.toDiffeomorph`. A tangent vector of
the new smooth locus is then compared with the old one by applying `e.symm` to its first
component (`mfderiv_remodelDiffeomorph_prodCongr_symm_apply`). -/

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd E ℂ) Y] [IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞ Y]
  (F : NodalCurveFamily 𝓘(ℝ, E) B X Y) (Φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ E') (e : E ≃L[ℝ] E')

/-- A continuous linear equivalence `e : E ≃L[ℝ] E'` moves a family over a base modelled on `E`
to one over a base modelled on `E'`. -/
example : NodalCurveFamily 𝓘(ℝ, E') (Remodel e.toDiffeomorph B) X
      (Remodel ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y) :=
  F.remodel _ _

/-- For `Ψ = (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞`, a tangent
vector `v` of `Remodel Ψ Y` at `y` is vertical for `F.remodel Φ Ψ` exactly when `(e.symm v.1, v.2)`
is vertical for `F` at the same point of `Y`. -/
theorem mem_remodel_prodCongr_verticalSpace_iff
    {y : Remodel ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y}
    {v : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, ℂ)) y} :
    v ∈ (F.remodel Φ
        ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞)).verticalSpace y ↔
      (e.symm v.1, v.2) ∈ F.verticalSpace ((remodelDiffeomorph
        ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y).symm y) := by
  rw [mem_remodel_verticalSpace_iff, mfderiv_remodelDiffeomorph_prodCongr_symm_apply]
  -- The two sides differ only in the type of the pair, `E × ℂ` or the tangent space of `Y`
  -- at the point, which is `E × ℂ` by definition.
  exact Iff.rfl

/-- For `Ψ = (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞`, the
complex structure of the fibres of `F.remodel Φ Ψ` on a vertical vector `v` is
`Prod.map e id` applied to the structure of `F` on `(e.symm v.1, v.2)`. -/
theorem coe_remodel_prodCongr_verticalStructure_apply
    (y : Remodel ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y)
    (v : (F.remodel Φ
      ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞)).verticalSpace y) :
    ((F.remodel Φ ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞)
        ).verticalStructure y v : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, ℂ)) y) =
      Prod.map e id (F.verticalStructure _
        ⟨_, (F.mem_remodel_prodCongr_verticalSpace_iff Φ e).1 v.property⟩ :
          TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ((remodelDiffeomorph ((e.prodCongr
            (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) Y).symm y)) := by
  have h := F.mfderiv_remodel_verticalStructure_apply Φ
    ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorphModelProd ∞) y v
  have hv : (⟨_, (F.mem_remodel_verticalSpace_iff Φ _).1 v.property⟩ : F.verticalSpace _) =
      ⟨_, (F.mem_remodel_prodCongr_verticalSpace_iff Φ e).1 v.property⟩ :=
    Subtype.ext (mfderiv_remodelDiffeomorph_prodCongr_symm_apply _ _)
  rw [hv, mfderiv_remodelDiffeomorph_prodCongr_symm_apply] at h
  rw [← h, Prod.map_apply, ContinuousLinearEquiv.apply_symm_apply, id_eq]
  -- `Prod.mk.eta` applies to the vector of the tangent space of `Remodel Ψ Y`, a product by
  -- definition.
  exact Prod.mk.eta.symm

end ContinuousLinearEquiv

end NodalCurveFamily

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Transport
import TauCeti.Topology.Homeomorph.SetCongr
import SymplecticGeometry.Topology.LocallyConstant.Units

/-!
# The closed stratum of a boundary face in the boundary atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite poset
`S` with boundary faces `∂S`, and `t ∈ ∂S` a boundary face. Tau Ceti's `σ.restrictAtlas t` is the
implicit atlas on the closed stratum `X^≤t`, with thickenings the closed strata `X_I^≤t`. The
boundary stratification `σ.boundaryStratification` of the boundary atlas
(`CellLike/Boundary/Basic.lean`) has its own restriction to the closed stratum of `⟨t, ht⟩`, an
atlas on the points of `∂X` of stratum at most `t`, with thickenings the points of `∂X_I` of
stratum at most `t`. Since `∂S` is a lower set, these are the points of `X` and of `X_I` of stratum
at most `t`, and the two atlases agree up to this identification of their spaces.

The orientation data of the boundary stratification (`Orientation.boundary`) give, for a boundary
face `t` of dimension `d - 1`, the sign `o.boundary.deformationTopLineSign` (`CellLike/Sign.lean`)
on the deformation spaces of the second atlas. This file carries it to the deformation spaces of
`σ.restrictAtlas t`, where the virtual complexes of the closed strata live.

## Main definitions

* `boundaryRestrictBaseHomeomorph ht` and `boundaryRestrictThickeningHomeomorph ht I`: the base
  `X^≤t` and the thickenings `X_I^≤t` of `σ.restrictAtlas t` are homeomorphic to those of
  `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, by the identity on points.
* `boundaryRestrictAtlasIso ht`: the isomorphism of atlases (`TauCeti.ImplicitAtlas.Core.Iso`)
  from the transport of `σ.restrictAtlas t` along `boundaryRestrictBaseHomeomorph ht` to
  `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, the identity on isotropy groups and
  obstruction spaces. It follows `restrictAtlasBoundaryIicIso` (`CellLike/StratumInclusion.lean`).
* `deformationBoundaryRestrictMap ht I hJB`: the continuous map from the deformation spaces
  `D_(I,J,B)` of `σ.restrictAtlas t` to those of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`,
  the identification of the transport followed by the embedding of the shrinking
  `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso` of `boundaryRestrictAtlasIso ht`. It is
  `(e, t', x) ↦ (e, t', x)` (`val_deformationBoundaryRestrictMap_apply`). It is equivariant, as
  both of its factors are, and it commutes with the comparison maps
  `TauCeti.ImplicitAtlas.Core.deformationMap`, as both composites send a point to the same
  triple. It follows `deformationIicInclusion` (`CellLike/StratumInclusion.lean`).
* `Orientation.boundaryDeformationTopLineSign o ht hdim hJB b`: for `dim t = d - 1`, the sign
  `o.boundary.deformationTopLineSign` pulled back along `deformationBoundaryRestrictMap ht`, a
  locally constant function on the deformation spaces of `σ.restrictAtlas t`.

## Main results

* `Orientation.boundaryDeformationTopLineSign_deformationAction` and
  `boundaryDeformationTopLineSign_comap_deformationAction`: the transported sign is invariant under
  `Γ_B`.
* `Orientation.boundaryDeformationTopLineSign_deformationMap`: it is compatible with the
  comparison maps `deformationMap : D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` of
  `σ.restrictAtlas t`.
* `Orientation.isUnit_boundaryDeformationTopLineSign_apply`,
  `isUnit_boundaryDeformationTopLineSign` and `boundaryDeformationTopLineSign_eq_or_eq_neg`: its
  values are units, and two generators of `o_t` give equal or opposite signs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2.
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {t : S}
  (ht : t ∈ bdS)

/-- The base of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, a set of points of `∂X`,
consists of the points of `X` of stratum at most `t`. -/
theorem preimage_baseStratum_boundaryStratification_Iic :
    σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨t, ht⟩ =
      Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iic t) := by
  ext y
  simp

/-- The thickening at `I` of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, a set of points of
`∂X_I`, consists of the points of `T I` of stratum at most `t`. -/
theorem preimage_stratum_boundaryStratification_Iic (I : Finset A) :
    σ.boundaryStratification.stratum I ⁻¹' Iic ⟨t, ht⟩ =
      Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iic t) := by
  ext x
  simp

include ht in
/-- The closed stratum `X^≤t` of a boundary face lies in `∂X`. -/
theorem preimage_baseStratum_Iic_subset_boundary : σ.baseStratum ⁻¹' Iic t ⊆ bd := fun _ hy ↦
  σ.preimage_baseStratum_boundary ▸ bdS.lower hy ht

include ht in
/-- The closed stratum `X_I^≤t` of a boundary face lies in `∂X_I`. -/
theorem preimage_stratum_Iic_subset_boundary (I : Finset A) :
    σ.stratum I ⁻¹' Iic t ⊆ 𝒜.boundary I := fun _ hx ↦
  σ.mem_boundary_iff.2 (bdS.lower hx ht)

/-- **The base homeomorphism.** For a boundary face `t`, the closed stratum `X^≤t`, the base of
`σ.restrictAtlas t`, is homeomorphic to the base of `σ.boundaryStratification.restrictAtlas
⟨t, ht⟩`: both consist of the points of `X` of stratum at most `t`, and the homeomorphism is the
identity on them. -/
def boundaryRestrictBaseHomeomorph :
    (σ.baseStratum ⁻¹' Iic t) ≃ₜ (σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨t, ht⟩) :=
  ((Homeomorph.setCongr (σ.preimage_baseStratum_boundaryStratification_Iic ht)).trans
    (Homeomorph.Set.preimageVal (σ.preimage_baseStratum_Iic_subset_boundary ht))).symm

/-- The homeomorphism `boundaryRestrictBaseHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_coe_boundaryRestrictBaseHomeomorph_apply (y : σ.baseStratum ⁻¹' Iic t) :
    ((σ.boundaryRestrictBaseHomeomorph ht y).val : X) = y := by
  simp [boundaryRestrictBaseHomeomorph]

/-- The inverse of `boundaryRestrictBaseHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_boundaryRestrictBaseHomeomorph_symm_apply
    (y : σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨t, ht⟩) :
    ((σ.boundaryRestrictBaseHomeomorph ht).symm y : X) = y.val.val := by
  simp [boundaryRestrictBaseHomeomorph]

/-- **The thickening homeomorphisms.** For a boundary face `t`, the closed stratum `X_I^≤t`, the
thickening of `σ.restrictAtlas t` at `I`, is homeomorphic to the thickening of
`σ.boundaryStratification.restrictAtlas ⟨t, ht⟩` at `I`: both consist of the points of `T I` of
stratum at most `t`, and the homeomorphism is the identity on them. -/
def boundaryRestrictThickeningHomeomorph (I : Finset A) :
    (σ.stratum I ⁻¹' Iic t) ≃ₜ (σ.boundaryStratification.stratum I ⁻¹' Iic ⟨t, ht⟩) :=
  ((Homeomorph.setCongr (σ.preimage_stratum_boundaryStratification_Iic ht I)).trans
    (Homeomorph.Set.preimageVal (σ.preimage_stratum_Iic_subset_boundary ht I))).symm

/-- The homeomorphism `boundaryRestrictThickeningHomeomorph` is the identity on the points of
`T I`. -/
@[simp]
theorem coe_coe_boundaryRestrictThickeningHomeomorph_apply (I : Finset A)
    (x : σ.stratum I ⁻¹' Iic t) :
    ((σ.boundaryRestrictThickeningHomeomorph ht I x).val : T I) = x := by
  simp [boundaryRestrictThickeningHomeomorph]

/-- The inverse of `boundaryRestrictThickeningHomeomorph` is the identity on the points of
`T I`. -/
@[simp]
theorem coe_boundaryRestrictThickeningHomeomorph_symm_apply (I : Finset A)
    (x : σ.boundaryStratification.stratum I ⁻¹' Iic ⟨t, ht⟩) :
    ((σ.boundaryRestrictThickeningHomeomorph ht I).symm x : T I) = x.val.val := by
  simp [boundaryRestrictThickeningHomeomorph]

variable [Finite S]

/-- **The closed stratum of a boundary face in the boundary atlas.** For a boundary face `t`, the
isomorphism of atlases from the transport of `σ.restrictAtlas t` along
`boundaryRestrictBaseHomeomorph ht` to `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`. Both
atlases have the isotropy groups and obstruction spaces of `𝒜`, and the isomorphism is the
identity on them (`boundaryRestrictAtlasIso_groupEquiv`,
`boundaryRestrictAtlasIso_obstructionEquiv`); on the thickening at `I` it is
`boundaryRestrictThickeningHomeomorph ht I`. -/
def boundaryRestrictAtlasIso :
    ((σ.restrictAtlas t).toCore.transport (σ.boundaryRestrictBaseHomeomorph ht)).Iso
      (σ.boundaryStratification.restrictAtlas ⟨t, ht⟩).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph (σ.boundaryRestrictThickeningHomeomorph ht)
    (fun I g x ↦ by ext; simp) (fun x ↦ by ext; simp) (fun I α x ↦ by simp) (fun I x ↦ by simp)
    fun I J h x hx ↦ by
      ext
      simp only [coe_footprintMap_restrictAtlas,
        ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary, coe_footprintMap_boundaryAtlas,
        coe_coe_boundaryRestrictThickeningHomeomorph_apply]
      -- the zero sets of the transport are those of `σ.restrictAtlas t` by definition
      -- (`kuranishi_transport` is `rfl`), so `x` is a point of the latter, where `rw` cannot
      -- move it
      exact (σ.coe_footprintMap_restrictAtlas t h x).symm

/-- The isomorphisms of isotropy groups of `boundaryRestrictAtlasIso` are identities. -/
@[simp]
theorem boundaryRestrictAtlasIso_groupEquiv (α : A) :
    (σ.boundaryRestrictAtlasIso ht).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

/-- The isomorphisms of obstruction spaces of `boundaryRestrictAtlasIso` are identities. -/
@[simp]
theorem boundaryRestrictAtlasIso_obstructionEquiv (α : A) :
    (σ.boundaryRestrictAtlasIso ht).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

/-- On the thickening at `I`, `boundaryRestrictAtlasIso` is `boundaryRestrictThickeningHomeomorph`,
the identity on the points of `T I`. -/
@[simp]
theorem boundaryRestrictAtlasIso_thickeningHomeomorph (I : Finset A) :
    (σ.boundaryRestrictAtlasIso ht).thickeningHomeomorph I =
      σ.boundaryRestrictThickeningHomeomorph ht I :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

/-- **The deformation spaces of a boundary face in the boundary atlas.** For a boundary face `t`,
the continuous map `D_(I,J,B) → D'_(I,J,B)` from the deformation spaces of `σ.restrictAtlas t` to
those of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`: the identification of the deformation
spaces of the transport of `σ.restrictAtlas t`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`) followed by the embedding
`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding` of `boundaryRestrictAtlasIso ht`. -/
def deformationBoundaryRestrictMap (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C((σ.restrictAtlas t).deformationSpace I hJB,
      (σ.boundaryStratification.restrictAtlas ⟨t, ht⟩).deformationSpace I hJB) :=
  ((ImplicitAtlas.Core.Shrinking.ofIso (σ.boundaryRestrictAtlasIso ht)
      (σ.boundaryRestrictAtlasIso_groupEquiv ht)
      (σ.boundaryRestrictAtlasIso_obstructionEquiv ht)).deformationEmbedding I hJB).comp
    ((σ.restrictAtlas t).toCore.deformationSpaceTransportHomeomorph
      (σ.boundaryRestrictBaseHomeomorph ht) I hJB).symm.toContinuousMap

/-- The map `deformationBoundaryRestrictMap` is `(e, t', x) ↦ (e, t', x)`: it sends a point `x` of
the thickening of `σ.restrictAtlas t` at `J` to the same point of `T J`. -/
@[simp]
theorem val_deformationBoundaryRestrictMap_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    (σ.deformationBoundaryRestrictMap ht I hJB p).val =
      (p.val.1, p.val.2.1, σ.boundaryRestrictThickeningHomeomorph ht J p.val.2.2) := by
  rw [deformationBoundaryRestrictMap, ContinuousMap.comp_apply,
    ImplicitAtlas.Core.Shrinking.val_deformationEmbedding_apply]
  simp

/-- The map `deformationBoundaryRestrictMap` is equivariant for `Γ_B`. -/
theorem deformationBoundaryRestrictMap_deformationAction (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    σ.deformationBoundaryRestrictMap ht I hJB ((σ.restrictAtlas t).deformationAction I hJB g p) =
      (σ.boundaryStratification.restrictAtlas ⟨t, ht⟩).deformationAction I hJB g
        (σ.deformationBoundaryRestrictMap ht I hJB p) := by
  rw [deformationBoundaryRestrictMap, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    ← ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationAction]
  congr 1
  apply (ImplicitAtlas.Core.deformationSpaceTransportHomeomorph _ _ I hJB).injective
  simp [ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationAction]

/-- The map `deformationBoundaryRestrictMap` commutes with the comparison maps
`D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` (`TauCeti.ImplicitAtlas.Core.deformationMap`): both
composites send `(e, t', x)` and `e'` to `(e ⊕ e', t' ⊕ 0, ψ_J'J(x))`. -/
theorem deformationBoundaryRestrictMap_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : (σ.restrictAtlas t).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    σ.deformationBoundaryRestrictMap ht I' (hJ'J.trans (hJB.trans hBB'))
        ((σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      (σ.boundaryStratification.restrictAtlas ⟨t, ht⟩).deformationMap hII' hIJ' hJ'J hJB hBB'
        (σ.deformationBoundaryRestrictMap ht I hJB p) e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · ext
    simp [coe_footprintMap_restrictAtlas, ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary,
      coe_footprintMap_boundaryAtlas]

namespace Orientation

variable {σ} {k : Type u} [CommRing k] (o : σ.Orientation k) {J B : Finset A} (I : Finset A)
  (hdim : dim t = d - 1) (hJB : J ⊆ B)

/-- **The sign of a boundary face on the deformation spaces of its closed stratum.** For a
boundary face `t` of dimension `d - 1`, a generator `b ()` of the line `o_t` and a deformation
space `D_(I,J,B)` of `σ.restrictAtlas t`, the locally constant function on `D_(I,J,B)` obtained by
pulling back the sign `o.boundary.deformationTopLineSign` of the boundary data of `o`, which lives
on the deformation spaces of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, along
`deformationBoundaryRestrictMap ht`. -/
def boundaryDeformationTopLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    LocallyConstant ((σ.restrictAtlas t).deformationSpace I hJB) k :=
  (o.boundary.deformationTopLineSign (t := ⟨t, ht⟩) I hdim hJB b).comap
    (σ.deformationBoundaryRestrictMap ht I hJB)

/-- The value of `boundaryDeformationTopLineSign` at a point `p` is the value of
`o.boundary.deformationTopLineSign` at its image under `deformationBoundaryRestrictMap ht`. -/
theorem boundaryDeformationTopLineSign_apply (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.boundaryDeformationTopLineSign ht I hdim hJB b p =
      o.boundary.deformationTopLineSign (t := ⟨t, ht⟩) I hdim hJB b
        (σ.deformationBoundaryRestrictMap ht I hJB p) :=
  (rfl)

/-- **`boundaryDeformationTopLineSign` takes its values in the units of `k`.** -/
theorem isUnit_boundaryDeformationTopLineSign_apply (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    IsUnit (o.boundaryDeformationTopLineSign ht I hdim hJB b p) :=
  o.boundary.isUnit_deformationTopLineSign_apply (t := ⟨t, ht⟩) I hdim hJB b _

/-- `boundaryDeformationTopLineSign` is a unit of the ring of locally constant functions on
`D_(I,J,B)`. -/
theorem isUnit_boundaryDeformationTopLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    IsUnit (o.boundaryDeformationTopLineSign ht I hdim hJB b) :=
  LocallyConstant.isUnit_iff.2 (o.isUnit_boundaryDeformationTopLineSign_apply ht I hdim hJB b)

/-- **Any two generators give the same sign up to a global sign.** For two generators of `o_t`,
the functions `boundaryDeformationTopLineSign` are equal or opposite. -/
theorem boundaryDeformationTopLineSign_eq_or_eq_neg (b b' : Module.Basis Unit ℤ (o.line t)) :
    o.boundaryDeformationTopLineSign ht I hdim hJB b' =
        o.boundaryDeformationTopLineSign ht I hdim hJB b ∨
      o.boundaryDeformationTopLineSign ht I hdim hJB b' =
        -o.boundaryDeformationTopLineSign ht I hdim hJB b := by
  rcases o.boundary.deformationTopLineSign_eq_or_eq_neg (t := ⟨t, ht⟩) I hdim hJB b b' with
    h | h <;> [left; right] <;> ext p <;> simp [boundaryDeformationTopLineSign_apply, h]

/-- **`boundaryDeformationTopLineSign` is `Γ_B`-invariant.** Its value at the image of a point of
`D_(I,J,B)` under `g ∈ Γ_B`, acting by `deformationAction`, is its value at that point. -/
theorem boundaryDeformationTopLineSign_deformationAction (b : Module.Basis Unit ℤ (o.line t))
    (g : (α : B) → Γ α) (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.boundaryDeformationTopLineSign ht I hdim hJB b
        ((σ.restrictAtlas t).deformationAction I hJB g p) =
      o.boundaryDeformationTopLineSign ht I hdim hJB b p := by
  rw [boundaryDeformationTopLineSign_apply, boundaryDeformationTopLineSign_apply,
    deformationBoundaryRestrictMap_deformationAction]
  exact o.boundary.deformationTopLineSign_deformationAction (t := ⟨t, ht⟩) I hdim hJB b g _

/-- **`boundaryDeformationTopLineSign` is `Γ_B`-invariant**, as locally constant functions: its
pullback along `deformationAction g` is itself, for each `g ∈ Γ_B`. -/
theorem boundaryDeformationTopLineSign_comap_deformationAction
    (b : Module.Basis Unit ℤ (o.line t)) (g : (α : B) → Γ α) :
    (o.boundaryDeformationTopLineSign ht I hdim hJB b).comap
        ((σ.restrictAtlas t).deformationAction I hJB g).toContinuousMap =
      o.boundaryDeformationTopLineSign ht I hdim hJB b := by
  ext p
  rw [LocallyConstant.coe_comap_apply, Homeomorph.coe_toContinuousMap,
    boundaryDeformationTopLineSign_deformationAction]

/-- **`boundaryDeformationTopLineSign` is compatible with the comparison maps.** For `I ⊆ I'`,
`I ⊆ J'` and `J' ⊆ J ⊆ B ⊆ B'`, its value on `D_(I',J',B')` at the image of a point of
`D_(I,J,B)` under the comparison map `deformationMap` of `σ.restrictAtlas t` is its value on
`D_(I,J,B)` at that point, since `deformationBoundaryRestrictMap` commutes with the comparison
maps and `o.boundary.deformationTopLineSign` is compatible with them. -/
@[simp]
theorem boundaryDeformationTopLineSign_deformationMap {I' J' B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hBB' : B ⊆ B') (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    o.boundaryDeformationTopLineSign ht I' hdim (hJ'J.trans (hJB.trans hBB')) b
        ((σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      o.boundaryDeformationTopLineSign ht I hdim hJB b p := by
  rw [boundaryDeformationTopLineSign_apply, boundaryDeformationTopLineSign_apply,
    deformationBoundaryRestrictMap_deformationMap]
  exact o.boundary.deformationTopLineSign_deformationMap (t := ⟨t, ht⟩) I hdim hJB hII' hIJ' hJ'J
    hBB' b _ e'

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

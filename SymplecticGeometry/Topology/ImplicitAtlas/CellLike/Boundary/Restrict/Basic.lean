/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The restriction of the boundary atlas to the closed stratum of a boundary face

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite poset
`S` with boundary faces `∂S`, and `t ∈ ∂S` a boundary face. Two atlases live on the points of `X`
of stratum at most `t`: Tau Ceti's `σ.restrictAtlas t`, on the closed stratum `X^≤t` with
thickenings the closed strata `X_I^≤t`, and the restriction
`σ.boundaryStratification.restrictAtlas ⟨t, ht⟩` of the boundary stratification
(`CellLike/Boundary/Basic.lean`), on the points of `∂X` of stratum at most `t` with thickenings
the points of `∂X_I` of stratum at most `t`. As `∂S` is a lower set, the closed strata of `t`
lie in the boundaries (`preimage_baseStratum_Iic_subset_boundary`,
`preimage_stratum_Iic_subset_boundary`), so the spaces of the two atlases are the same sets of
points, seen in different subspaces. This file identifies the two atlases.

## Main definitions

* `boundaryRestrictBaseHomeomorph ht` and `boundaryRestrictThickeningHomeomorph ht I`: the base
  `X^≤t` and the thickenings `X_I^≤t` of `σ.restrictAtlas t` are homeomorphic to those of
  `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, by the identity on points. They are built
  from Mathlib's `Homeomorph.setCongr` and Tau Ceti's `Homeomorph.Set.preimageVal`.
* `boundaryRestrictAtlasIso ht`: the isomorphism of atlases (`TauCeti.ImplicitAtlas.Core.Iso`)
  from the transport of `σ.restrictAtlas t` along `boundaryRestrictBaseHomeomorph ht`
  (`TauCeti.ImplicitAtlas.Core.transport`) to `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`.
  Its isomorphisms of isotropy groups and of obstruction spaces are identities, and on the
  thickening at `I` it is `boundaryRestrictThickeningHomeomorph ht I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2.
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {t : S}
  (ht : t ∈ bdS)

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

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

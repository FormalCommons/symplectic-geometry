/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Defs
public import TauCeti.Topology.ImplicitAtlas.Iso
public import TauCeti.Topology.ImplicitAtlas.Shrinking
import SymplecticGeometry.Topology.ImplicitAtlas.Basic
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# Shrinkings of implicit atlases as maps of atlases

Let `𝒜` and `𝒜'` be implicit atlases on the same space `X`, with the same index set `A`, isotropy
groups `Γ_α` and obstruction representations `E_α`, and thickenings `X_I` and `X'_I`. Pardon
(Section 5.2) shows that the virtual fundamental class does not change when the thickenings
`X_I`, the images `U_IJ` of the footprint maps and the regular loci `X_I^reg` are replaced by open
subsets on which the data of `𝒜` still form an atlas. This file states that relation as a map of
atlases, `TauCeti.ImplicitAtlas.Core.Shrinking 𝒜' 𝒜`: open embeddings `ι_I : X'_I → X_I`,
equivariant, over the identity of `X` at `I = ∅`, with `s_α ∘ ι_I = s'_α`,
`ι_I(X'^reg_I) ⊆ X_I^reg` and `ι_I ∘ ψ'_IJ = ψ_IJ ∘ ι_J` on the zero sets. The images
`ι_I(U'_IJ)` are then open subsets of `U_IJ`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.image_range_footprintMap_subset`,
`TauCeti.ImplicitAtlas.Core.Shrinking.isOpen_image_range_footprintMap`), so an atlas obtained by
Pardon's restriction to open subsets is a shrinking, through the inclusions. Tau Ceti's two
shrinkings do not reach all of these: on a fixed base, `TauCeti.ImplicitAtlas.restrictThickening`
forces `U'_IJ = U_IJ ∩ O_I`, and `TauCeti.ImplicitAtlas.restrictRegLocus` keeps the thickenings.

The structure is modelled on Tau Ceti's isomorphisms of atlases,
`TauCeti.ImplicitAtlas.Core.Iso`, with open embeddings in place of homeomorphisms, the identity
on groups and obstruction spaces, and an inclusion of regular loci in place of their equality.
The proof of `TauCeti.ImplicitAtlas.Core.Shrinking.trans` adapts that of Tau Ceti's
`TauCeti.ImplicitAtlas.Core.Iso.trans`. A shrinking is a map of thickenings over the identity of
`X` (`TauCeti.ImplicitAtlas.Core.ThickeningMap`, which the structure extends), so the facts that
hold for every such map, such as
`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`,
`TauCeti.ImplicitAtlas.Core.ThickeningMap.kuranishiSdiff_thickeningMap` and
`TauCeti.ImplicitAtlas.Core.ThickeningMap.mapsTo_footprint` (the regular footprints of `𝒜'` lie
in those of `𝒜`), apply to it through `TauCeti.ImplicitAtlas.Core.Shrinking.toThickeningMap`.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.Shrinking 𝒜' 𝒜`: a shrinking of `𝒜` to `𝒜'`.
* `TauCeti.ImplicitAtlas.Core.Shrinking.refl`, `TauCeti.ImplicitAtlas.Core.Shrinking.trans`:
  the identity and the composite.
* `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`: an isomorphism of atlases
  (`TauCeti.ImplicitAtlas.Core.Iso`) with identity maps of isotropy groups and obstruction spaces,
  as a shrinking, through its homeomorphisms of thickenings; it carries `Iso.refl` and `Iso.trans`
  to `refl` and `trans`, and composed with the shrinking of the inverse, in either order, it is
  `refl`.
* `TauCeti.ImplicitAtlas.Core.Shrinking.restrictRegLocus`: Tau Ceti's shrinking of the regular
  loci, with the identity maps. The regular loci themselves are such a shrinking
  (`TauCeti.ImplicitAtlas.Core.isRegLocusShrinking_regLocus`), which gives the atlas back
  (`TauCeti.ImplicitAtlas.Core.restrictRegLocus_regLocus`).
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking 𝒜' 𝒜`: a shrinking of atlases with boundary on
  `(X, ∂X)`, with `∂X'_I = ι_I⁻¹(∂X_I)`, with its `refl`, `trans` and `restrictRegLocus`.
* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.boundaryAtlas`: the shrinking of the boundary
  atlases that a shrinking of atlases with boundary restricts to.
* `TauCeti.ImplicitAtlas.Core.Shrinking.toImplicitAtlasWithBoundary`: a shrinking of atlases
  without boundary, as one of atlases with empty boundary.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 5.2 [Pardon2016].
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}

/-- A **shrinking** `𝒜' → 𝒜` of implicit atlases on the same space `X`, with the same index set,
isotropy groups and obstruction spaces: open embeddings `ι_I : X'_I → X_I` of the thickenings,
equivariant for `Γ_I` and over the identity of `X` at `I = ∅`, with `s_α ∘ ι_I = s'_α`,
`X'^reg_I ⊆ ι_I⁻¹(X_I^reg)`, and `ι_I ∘ ψ'_IJ = ψ_IJ ∘ ι_J` on the zero set `Z'_IJ`, which `ι_J`
carries into `Z_IJ`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`).
That is, a map of thickenings over the identity of `X` whose maps are open embeddings, and the
structure extends `TauCeti.ImplicitAtlas.Core.ThickeningMap`.

Milestone: *Properties of the virtual fundamental class* (`F4776`, `R7AS3@1`), the shrinkings of
its second property. -/
@[ext]
structure Shrinking (𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X)
    (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) extends 𝒜'.ThickeningMap (ContinuousMap.id X) 𝒜 where
  continuous_thickeningMap I := (isOpenEmbedding_thickeningMap I).continuous
  /-- Each map `ι_I : X'_I → X_I` of the thickenings is an open embedding. -/
  isOpenEmbedding_thickeningMap (I : Finset A) : IsOpenEmbedding (thickeningMap I)

/-- The regular loci `X_I^reg` of an implicit atlas are a shrinking of its regular loci
(`TauCeti.ImplicitAtlas.Core.IsRegLocusShrinking`), the trivial one. -/
theorem isRegLocusShrinking_regLocus (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) :
    𝒜.IsRegLocusShrinking 𝒜.regLocus where
  isOpen := 𝒜.isOpen_regLocus
  subset_regLocus _ := subset_rfl
  act_mem := 𝒜.act_mem_regLocus
  mem_of_footprintMap_mem := 𝒜.mem_regLocus_of_footprintMap_mem
  exists_footprintMap_eq := 𝒜.exists_footprintMap_eq

/-- Shrinking the regular loci of an implicit atlas to its regular loci gives the atlas back. -/
@[simp]
theorem restrictRegLocus_regLocus (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) :
    𝒜.restrictRegLocus 𝒜.isRegLocusShrinking_regLocus = 𝒜 :=
  Core.ext (baseHomeomorph_restrictRegLocus _) (kuranishi_restrictRegLocus _)
    (funext (regLocus_restrictRegLocus _)) fun _ _ ↦ footprintMap_restrictRegLocus _

namespace Iso

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X}

/-- The isomorphisms of isotropy groups of the inverse of an isomorphism of atlases are
identities when those of the isomorphism are. -/
theorem symm_groupEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (α : A) : Φ.symm.groupEquiv α = MulEquiv.refl _ := by
  rw [symm_groupEquiv, hg, MulEquiv.refl_symm]

/-- The isomorphisms of obstruction spaces of the inverse of an isomorphism of atlases are
identities when those of the isomorphism are. -/
theorem symm_obstructionEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'}
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) (α : A) :
    Φ.symm.obstructionEquiv α = LinearEquiv.refl ℝ _ := by
  rw [symm_obstructionEquiv, hE, LinearEquiv.refl_symm]

/-- The isomorphisms of isotropy groups of a composite of isomorphisms of atlases are identities
when those of both factors are. -/
theorem trans_groupEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} {Ψ : 𝒜'.Iso 𝒜''}
    (hΦ : ∀ α, Φ.groupEquiv α = MulEquiv.refl _) (hΨ : ∀ α, Ψ.groupEquiv α = MulEquiv.refl _)
    (α : A) : (Φ.trans Ψ).groupEquiv α = MulEquiv.refl _ := by
  rw [trans_groupEquiv, hΦ, hΨ]
  ext
  simp

/-- The isomorphisms of obstruction spaces of a composite of isomorphisms of atlases are
identities when those of both factors are. -/
theorem trans_obstructionEquiv_eq_refl {Φ : 𝒜.Iso 𝒜'} {Ψ : 𝒜'.Iso 𝒜''}
    (hΦ : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _)
    (hΨ : ∀ α, Ψ.obstructionEquiv α = LinearEquiv.refl ℝ _) (α : A) :
    (Φ.trans Ψ).obstructionEquiv α = LinearEquiv.refl ℝ _ := by
  rw [trans_obstructionEquiv, hΦ, hΨ, LinearEquiv.refl_trans]

end Iso

namespace Shrinking

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X}

/-- `ι_∅` lies over the identity of `X`: the field
`TauCeti.ImplicitAtlas.Core.ThickeningMap.baseHomeomorph_thickeningMap` without
`ContinuousMap.id`. -/
theorem baseHomeomorph_thickeningMap' (S : 𝒜'.Shrinking 𝒜) (x : T' ∅) :
    𝒜.baseHomeomorph (S.thickeningMap ∅ x) = 𝒜'.baseHomeomorph x :=
  S.toThickeningMap.baseHomeomorph_thickeningMap x

/-- The image `ι_I(U'_IJ)` of the image of `ψ'_IJ` is open in `X_I`, so in `U_IJ`. -/
theorem isOpen_image_range_footprintMap (S : 𝒜'.Shrinking 𝒜) {I J : Finset A} (h : I ⊆ J) :
    IsOpen (S.thickeningMap I '' range (𝒜'.footprintMap h)) :=
  (S.isOpenEmbedding_thickeningMap I).isOpenMap _ (𝒜'.isOpen_range_footprintMap h)

variable (𝒜) in
/-- The identity shrinking of an implicit atlas. -/
def refl : 𝒜.Shrinking 𝒜 where
  thickeningMap _ := id
  isOpenEmbedding_thickeningMap _ := .id
  thickeningMap_act _ _ _ := rfl
  baseHomeomorph_thickeningMap _ := rfl
  kuranishi_thickeningMap _ _ _ := rfl
  regLocus_subset_preimage_regLocus _ := subset_rfl
  thickeningMap_footprintMap _ _ _ _ _ := rfl

variable (𝒜) in
@[simp]
theorem refl_thickeningMap (I : Finset A) : (refl 𝒜).thickeningMap I = id :=
  (rfl)

/-- The composite `𝒜'' → 𝒜' → 𝒜` of two shrinkings. -/
def trans (S : 𝒜''.Shrinking 𝒜') (S' : 𝒜'.Shrinking 𝒜) : 𝒜''.Shrinking 𝒜 where
  thickeningMap I := S'.thickeningMap I ∘ S.thickeningMap I
  isOpenEmbedding_thickeningMap I :=
    (S'.isOpenEmbedding_thickeningMap I).comp (S.isOpenEmbedding_thickeningMap I)
  thickeningMap_act I g x := by
    simp only [Function.comp_apply, S.thickeningMap_act, S'.thickeningMap_act]
  baseHomeomorph_thickeningMap x := by
    simp only [Function.comp_apply, S'.baseHomeomorph_thickeningMap',
      S.baseHomeomorph_thickeningMap', ContinuousMap.id_apply]
  kuranishi_thickeningMap I α x := by
    simp only [Function.comp_apply, S'.kuranishi_thickeningMap, S.kuranishi_thickeningMap]
  regLocus_subset_preimage_regLocus I x hx :=
    S'.regLocus_subset_preimage_regLocus I (S.regLocus_subset_preimage_regLocus I hx)
  thickeningMap_footprintMap I J h x hx := by
    simp only [Function.comp_apply, S.thickeningMap_footprintMap_mk]
    exact S'.thickeningMap_footprintMap h ⟨S.thickeningMap J x, _⟩ hx

@[simp]
theorem trans_thickeningMap (S : 𝒜''.Shrinking 𝒜') (S' : 𝒜'.Shrinking 𝒜) (I : Finset A) :
    (S.trans S').thickeningMap I = S'.thickeningMap I ∘ S.thickeningMap I :=
  (rfl)

@[simp]
theorem refl_trans (S : 𝒜'.Shrinking 𝒜) : (refl 𝒜').trans S = S :=
  (rfl)

@[simp]
theorem trans_refl (S : 𝒜'.Shrinking 𝒜) : S.trans (refl 𝒜) = S :=
  (rfl)

theorem trans_assoc {T''' : Finset A → Type*} [∀ I, TopologicalSpace (T''' I)]
    [∀ I, T2Space (T''' I)] {act''' : ∀ I : Finset A, ((α : I) → Γ α) →* (T''' I ≃ₜ T''' I)}
    {𝒜''' : ImplicitAtlas.Core Γ E ρ T''' act''' X} (S : 𝒜'''.Shrinking 𝒜'')
    (S' : 𝒜''.Shrinking 𝒜') (S'' : 𝒜'.Shrinking 𝒜) :
    (S.trans S').trans S'' = S.trans (S'.trans S'') :=
  (rfl)

/-- An isomorphism `Φ : 𝒜' ≅ 𝒜` of implicit atlases (`TauCeti.ImplicitAtlas.Core.Iso`) with the
same isotropy groups and obstruction spaces, whose isomorphisms of isotropy groups and of
obstruction spaces are identities, is a shrinking `𝒜' → 𝒜`, with the homeomorphisms
`Φ_I : X'_I ≃ₜ X_I` as maps of thickenings. -/
def ofIso (Φ : 𝒜'.Iso 𝒜) (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) : 𝒜'.Shrinking 𝒜 where
  thickeningMap I := Φ.thickeningHomeomorph I
  isOpenEmbedding_thickeningMap I := (Φ.thickeningHomeomorph I).isOpenEmbedding
  thickeningMap_act I g x := by
    simp only [Φ.thickeningHomeomorph_act, hg, MulEquiv.refl_apply]
  baseHomeomorph_thickeningMap x := Φ.baseHomeomorph_thickeningHomeomorph x
  kuranishi_thickeningMap I α x := by
    rw [Φ.kuranishi_thickeningHomeomorph, hE, LinearEquiv.refl_apply]
  regLocus_subset_preimage_regLocus I x hx := (Φ.thickeningHomeomorph_mem_regLocus_iff I x).2 hx
  thickeningMap_footprintMap I J h x hx := (Φ.footprintMap_thickeningHomeomorph h x hx).symm

@[simp]
theorem ofIso_thickeningMap (Φ : 𝒜'.Iso 𝒜) (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) (I : Finset A) :
    (ofIso Φ hg hE).thickeningMap I = Φ.thickeningHomeomorph I :=
  (rfl)

variable (𝒜) in
/-- The shrinking given by the identity isomorphism is the identity shrinking. -/
@[simp]
theorem ofIso_refl :
    ofIso (Iso.refl 𝒜) (Iso.refl_groupEquiv 𝒜) (Iso.refl_obstructionEquiv 𝒜) = refl 𝒜 := by
  ext I x
  simp

/-- The shrinking given by a composite of isomorphisms is the composite of their shrinkings. -/
theorem ofIso_trans (Φ : 𝒜''.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜)
    (hΦg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (hΦE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _)
    (hΨg : ∀ α, Ψ.groupEquiv α = MulEquiv.refl _)
    (hΨE : ∀ α, Ψ.obstructionEquiv α = LinearEquiv.refl ℝ _) :
    ofIso (Φ.trans Ψ) (Iso.trans_groupEquiv_eq_refl hΦg hΨg)
        (Iso.trans_obstructionEquiv_eq_refl hΦE hΨE) =
      (ofIso Φ hΦg hΦE).trans (ofIso Ψ hΨg hΨE) := by
  ext I x
  simp

/-- The shrinking of an isomorphism of atlases followed by that of its inverse is the identity
shrinking. -/
theorem ofIso_trans_ofIso_symm (Φ : 𝒜.Iso 𝒜')
    (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) :
    (ofIso Φ hg hE).trans (ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
      (Iso.symm_obstructionEquiv_eq_refl hE)) = refl 𝒜 := by
  ext I x
  simp

/-- The shrinking of the inverse of an isomorphism of atlases followed by that of the
isomorphism is the identity shrinking. -/
theorem ofIso_symm_trans_ofIso (Φ : 𝒜.Iso 𝒜')
    (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
    (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) :
    (ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg) (Iso.symm_obstructionEquiv_eq_refl hE)).trans
      (ofIso Φ hg hE) = refl 𝒜' := by
  ext I x
  simp

/-- A shrinking `𝒜' → 𝒜`, as a shrinking between atlases equal to `𝒜'` and `𝒜`, with the same
maps of thickenings. Tau Ceti's equalities such as
`TauCeti.ImplicitAtlasWithBoundary.toCore_restrictRegLocus` hold by `rfl` only inside Tau Ceti,
since the definitions they unfold are not exposed, so a shrinking is moved along them with this. -/
def copy {𝒞' : ImplicitAtlas.Core Γ E ρ T' act' X} {𝒞 : ImplicitAtlas.Core Γ E ρ T act X}
    (S : 𝒜'.Shrinking 𝒜) (h' : 𝒞' = 𝒜') (h : 𝒞 = 𝒜) : 𝒞'.Shrinking 𝒞 where
  thickeningMap := S.thickeningMap
  isOpenEmbedding_thickeningMap := S.isOpenEmbedding_thickeningMap
  thickeningMap_act := S.thickeningMap_act
  baseHomeomorph_thickeningMap := by
    subst h' h
    exact S.baseHomeomorph_thickeningMap
  kuranishi_thickeningMap := by
    subst h' h
    exact S.kuranishi_thickeningMap
  regLocus_subset_preimage_regLocus := by
    subst h' h
    exact S.regLocus_subset_preimage_regLocus
  thickeningMap_footprintMap := by
    subst h' h
    exact S.thickeningMap_footprintMap

@[simp]
theorem copy_thickeningMap {𝒞' : ImplicitAtlas.Core Γ E ρ T' act' X}
    {𝒞 : ImplicitAtlas.Core Γ E ρ T act X} (S : 𝒜'.Shrinking 𝒜) (h' : 𝒞' = 𝒜') (h : 𝒞 = 𝒜) :
    (S.copy h' h).thickeningMap = S.thickeningMap :=
  (rfl)

variable {R : ∀ I : Finset A, Set (T I)}

/-- Tau Ceti's shrinking of the regular loci (`TauCeti.ImplicitAtlas.Core.restrictRegLocus`) is a
shrinking, with the identity maps of the thickenings. -/
def restrictRegLocus (hR : 𝒜.IsRegLocusShrinking R) : (𝒜.restrictRegLocus hR).Shrinking 𝒜 where
  thickeningMap _ := id
  isOpenEmbedding_thickeningMap _ := .id
  thickeningMap_act _ _ _ := rfl
  baseHomeomorph_thickeningMap _ := by
    rw [baseHomeomorph_restrictRegLocus, id_eq, ContinuousMap.id_apply]
  kuranishi_thickeningMap _ _ _ := by rw [kuranishi_restrictRegLocus, id_eq]
  regLocus_subset_preimage_regLocus I := by
    rw [regLocus_restrictRegLocus, preimage_id]
    exact hR.subset_regLocus I
  thickeningMap_footprintMap _ _ h x _ := by
    rw [footprintMap_restrictRegLocus, id_eq]
    rfl

@[simp]
theorem restrictRegLocus_thickeningMap (hR : 𝒜.IsRegLocusShrinking R) (I : Finset A) :
    (restrictRegLocus hR).thickeningMap I = id :=
  (rfl)

end Shrinking

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}

/-- A **shrinking** `𝒜' → 𝒜` of implicit atlases with boundary on `(X, ∂X)`, of the same virtual
dimension: a shrinking `ι` of the underlying atlases (`TauCeti.ImplicitAtlas.Core.Shrinking`)
with `∂X'_I = ι_I⁻¹(∂X_I)`.

Milestone: *Properties of the virtual fundamental class* (`F4776`, `R7AS3@1`), the shrinkings of
its second property, for atlases with boundary. -/
@[ext]
structure Shrinking (𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d)
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) extends 𝒜'.toCore.Shrinking 𝒜.toCore where
  /-- `∂X'_I = ι_I⁻¹(∂X_I)`. -/
  boundary_eq_preimage (I : Finset A) : 𝒜'.boundary I = thickeningMap I ⁻¹' 𝒜.boundary I

namespace Shrinking

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d}
  {𝒜'' : ImplicitAtlasWithBoundary Γ E ρ T'' act'' X bd d}

/-- A point of `X'_I` lies on the boundary exactly when its image under `ι_I` does. -/
@[simp]
theorem thickeningMap_mem_boundary_iff (S : 𝒜'.Shrinking 𝒜) {I : Finset A} {x : T' I} :
    S.thickeningMap I x ∈ 𝒜.boundary I ↔ x ∈ 𝒜'.boundary I := by
  rw [S.boundary_eq_preimage, mem_preimage]

variable (𝒜) in
/-- The identity shrinking of an implicit atlas with boundary. -/
def refl : 𝒜.Shrinking 𝒜 where
  toShrinking := Core.Shrinking.refl 𝒜.toCore
  boundary_eq_preimage _ := rfl

variable (𝒜) in
@[simp]
theorem toShrinking_refl : (refl 𝒜).toShrinking = Core.Shrinking.refl 𝒜.toCore :=
  (rfl)

/-- The composite `𝒜'' → 𝒜' → 𝒜` of two shrinkings of atlases with boundary. -/
def trans (S : 𝒜''.Shrinking 𝒜') (S' : 𝒜'.Shrinking 𝒜) : 𝒜''.Shrinking 𝒜 where
  toShrinking := S.toShrinking.trans S'.toShrinking
  boundary_eq_preimage I := by
    rw [S.boundary_eq_preimage, S'.boundary_eq_preimage, Core.Shrinking.trans_thickeningMap,
      preimage_comp]

@[simp]
theorem toShrinking_trans (S : 𝒜''.Shrinking 𝒜') (S' : 𝒜'.Shrinking 𝒜) :
    (S.trans S').toShrinking = S.toShrinking.trans S'.toShrinking :=
  (rfl)

@[simp]
theorem refl_trans (S : 𝒜'.Shrinking 𝒜) : (refl 𝒜').trans S = S :=
  (rfl)

@[simp]
theorem trans_refl (S : 𝒜'.Shrinking 𝒜) : S.trans (refl 𝒜) = S :=
  (rfl)

theorem trans_assoc {T''' : Finset A → Type*} [∀ I, TopologicalSpace (T''' I)]
    [∀ I, T2Space (T''' I)] {act''' : ∀ I : Finset A, ((α : I) → Γ α) →* (T''' I ≃ₜ T''' I)}
    {𝒜''' : ImplicitAtlasWithBoundary Γ E ρ T''' act''' X bd d} (S : 𝒜'''.Shrinking 𝒜'')
    (S' : 𝒜''.Shrinking 𝒜') (S'' : 𝒜'.Shrinking 𝒜) :
    (S.trans S').trans S'' = S.trans (S'.trans S'') :=
  (rfl)

variable {R : ∀ I : Finset A, Set (T I)}

/-- Tau Ceti's shrinking of the regular loci of an atlas with boundary
(`TauCeti.ImplicitAtlasWithBoundary.restrictRegLocus`) is a shrinking, with the identity maps of
the thickenings. -/
def restrictRegLocus (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    (𝒜.restrictRegLocus hR).Shrinking 𝒜 where
  toShrinking := (Core.Shrinking.restrictRegLocus hR).copy (toCore_restrictRegLocus 𝒜 hR) rfl
  boundary_eq_preimage I := by
    rw [boundary_restrictRegLocus, Core.Shrinking.copy_thickeningMap,
      Core.Shrinking.restrictRegLocus_thickeningMap, preimage_id]

@[simp]
theorem restrictRegLocus_thickeningMap (hR : 𝒜.toCore.IsRegLocusShrinking R) (I : Finset A) :
    (restrictRegLocus hR).thickeningMap I = id :=
  (rfl)

/-- **A shrinking restricts to the boundary atlases.** The maps `ι_I` carry `∂X'_I` into `∂X_I`,
and their restrictions form a shrinking of the boundary atlas `𝒜.boundaryAtlas` to
`𝒜'.boundaryAtlas`. -/
noncomputable def boundaryAtlas (S : 𝒜'.Shrinking 𝒜) :
    𝒜'.boundaryAtlas.toCore.Shrinking 𝒜.boundaryAtlas.toCore where
  thickeningMap I x := ⟨S.thickeningMap I x, S.thickeningMap_mem_boundary_iff.2 x.property⟩
  isOpenEmbedding_thickeningMap I :=
    (S.isOpenEmbedding_thickeningMap I).restrict_of_mem_iff fun _ ↦
      S.thickeningMap_mem_boundary_iff
  thickeningMap_act I g x := Subtype.ext <| by
    simp only [coe_restrictAct_apply, S.thickeningMap_act]
  baseHomeomorph_thickeningMap x := Subtype.ext <| by
    simp only [coe_baseHomeomorph_boundaryAtlas, S.baseHomeomorph_thickeningMap',
      ContinuousMap.id_apply]
  kuranishi_thickeningMap I α x := by
    simp only [kuranishi_boundaryAtlas, S.kuranishi_thickeningMap]
  regLocus_subset_preimage_regLocus I x hx := by
    rw [regLocus_boundaryAtlas, mem_preimage] at hx ⊢
    exact S.regLocus_subset_preimage_regLocus I hx
  thickeningMap_footprintMap I J h x hx := Subtype.ext <| by
    simp only [coe_footprintMap_boundaryAtlas, S.thickeningMap_footprintMap_mk]

@[simp]
theorem coe_boundaryAtlas_thickeningMap (S : 𝒜'.Shrinking 𝒜) (I : Finset A)
    (x : 𝒜'.boundary I) :
    (S.boundaryAtlas.thickeningMap I x : T I) = S.thickeningMap I x :=
  (rfl)

variable (𝒜) in
/-- The identity shrinking restricts to the identity shrinking of the boundary atlas. -/
@[simp]
theorem boundaryAtlas_refl :
    (refl 𝒜).boundaryAtlas = Core.Shrinking.refl 𝒜.boundaryAtlas.toCore := by
  ext I x
  simp

/-- The restriction of a composite to the boundary atlases is the composite of the
restrictions. -/
@[simp]
theorem boundaryAtlas_trans (S : 𝒜''.Shrinking 𝒜') (S' : 𝒜'.Shrinking 𝒜) :
    (S.trans S').boundaryAtlas = S.boundaryAtlas.trans S'.boundaryAtlas := by
  ext I x
  simp

end Shrinking

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlas.Core.Shrinking

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X] {d : ℤ}
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas Γ E ρ T act X d} {𝒜' : ImplicitAtlas Γ E ρ T' act' X d}

/-- A shrinking of implicit atlases is a shrinking of the same atlases viewed as atlases with empty
boundary (`TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`). -/
def toImplicitAtlasWithBoundary (S : 𝒜'.toCore.Shrinking 𝒜.toCore) :
    𝒜'.toImplicitAtlasWithBoundary.Shrinking 𝒜.toImplicitAtlasWithBoundary where
  toShrinking := S.copy (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary 𝒜')
    (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary 𝒜)
  boundary_eq_preimage I := by
    rw [ImplicitAtlas.boundary_toImplicitAtlasWithBoundary,
      ImplicitAtlas.boundary_toImplicitAtlasWithBoundary, preimage_empty]

@[simp]
theorem toImplicitAtlasWithBoundary_thickeningMap (S : 𝒜'.toCore.Shrinking 𝒜.toCore) :
    S.toImplicitAtlasWithBoundary.thickeningMap = S.thickeningMap :=
  (rfl)

variable (𝒜) in
/-- The identity shrinking, viewed with empty boundary, is the identity shrinking. -/
@[simp]
theorem toImplicitAtlasWithBoundary_refl :
    (refl 𝒜.toCore).toImplicitAtlasWithBoundary =
      ImplicitAtlasWithBoundary.Shrinking.refl 𝒜.toImplicitAtlasWithBoundary := by
  ext I x
  simp

/-- Viewing shrinkings with empty boundary commutes with composition. -/
@[simp]
theorem toImplicitAtlasWithBoundary_trans {T'' : Finset A → Type*}
    [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
    {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
    {𝒜'' : ImplicitAtlas Γ E ρ T'' act'' X d} (S : 𝒜''.toCore.Shrinking 𝒜'.toCore)
    (S' : 𝒜'.toCore.Shrinking 𝒜.toCore) :
    (S.trans S').toImplicitAtlasWithBoundary =
      S.toImplicitAtlasWithBoundary.trans S'.toImplicitAtlasWithBoundary := by
  ext I x
  simp

end TauCeti.ImplicitAtlas.Core.Shrinking

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# Maps of thickenings of implicit atlases: the structure

Let `𝒜'` and `𝒜` be implicit atlases on spaces `X'` and `X`, with the same index set `A`,
isotropy groups `Γ_α` and obstruction representations `E_α`, and thickenings `X'_I` and `X_I`, and
let `g : X' → X` be continuous. This file defines a map of thickenings of `𝒜'` to `𝒜` over `g`,
`TauCeti.ImplicitAtlas.Core.ThickeningMap g 𝒜' 𝒜`: a family of continuous maps
`f_I : X'_I → X_I`, equivariant for `Γ_I`, over `g` at `I = ∅`, with `s_α ∘ f_I = s'_α`,
`f_I(X'^reg_I) ⊆ X_I^reg` and `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero sets. The structure has no
map of index sets: the maps of thickenings are indexed by the same `I`, so that no cast along an
equality of index sets enters them.

It proves the facts that need nothing beyond Tau Ceti's atlases: the zero set `Z'_IJ` is the
preimage of `Z_IJ` under `f_J`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`), the extra
obstructions satisfy `s_(J ∖ I) ∘ f_J = s'_(J ∖ I)`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.kuranishiSdiff_thickeningMap`), the footprint maps
commute with the `f_I`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_footprintMap_mk`), so that `f_I` carries
the image `U'_IJ` of `ψ'_IJ` into the image `U_IJ` of `ψ_IJ`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.image_range_footprintMap_subset`),
and `g` carries the regular footprints of `𝒜'` into those of `𝒜`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.mapsTo_footprint`). A shrinking
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in `SymplecticGeometry.Topology.ImplicitAtlas.Shrinking`)
is such a map over the identity of `X` whose maps are open embeddings. The maps of regular loci,
regular zero sets and slices that a map of thickenings induces are in
`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic`.

The structure is modelled on Tau Ceti's isomorphisms of atlases,
`TauCeti.ImplicitAtlas.Core.Iso`, with continuous maps in place of homeomorphisms. The proofs of
`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff` and
`TauCeti.ImplicitAtlas.Core.ThickeningMap.mapsTo_footprint` adapt those of Tau Ceti's
`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff` and
`TauCeti.ImplicitAtlas.Core.Iso.footprint_subset`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §5.2 (maps of atlases).
-/

public section

open Set

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {X' : Type*} [TopologicalSpace X']
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}

/-- A **map of thickenings** `𝒜' → 𝒜` of implicit atlases on `X'` and `X` over a continuous map
`g : X' → X`, with the same index set, isotropy groups and obstruction spaces: continuous maps
`f_I : X'_I → X_I`, equivariant for `Γ_I`, with `f_∅` over `g`, `s_α ∘ f_I = s'_α`,
`X'^reg_I ⊆ f_I⁻¹(X_I^reg)`, and `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero set `Z'_IJ`, which `f_J`
carries into `Z_IJ`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`). -/
@[ext]
structure ThickeningMap (g : C(X', X)) (𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X')
    (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) where
  /-- The map `f_I : X'_I → X_I` of the thickenings. -/
  thickeningMap (I : Finset A) : T' I → T I
  continuous_thickeningMap (I : Finset A) : Continuous (thickeningMap I)
  /-- `f_I` is `Γ_I`-equivariant. -/
  thickeningMap_act (I : Finset A) (γ : (α : I) → Γ α) (x : T' I) :
    thickeningMap I (act' I γ x) = act I γ (thickeningMap I x)
  /-- `f_∅` lies over `g`. -/
  baseHomeomorph_thickeningMap (x : T' ∅) :
    𝒜.baseHomeomorph (thickeningMap ∅ x) = g (𝒜'.baseHomeomorph x)
  /-- `s_α ∘ f_I = s'_α`. -/
  kuranishi_thickeningMap (I : Finset A) (α : I) (x : T' I) :
    𝒜.kuranishi I α (thickeningMap I x) = 𝒜'.kuranishi I α x
  /-- `f_I` carries the regular locus `X'^reg_I` into `X_I^reg`. -/
  regLocus_subset_preimage_regLocus (I : Finset A) :
    𝒜'.regLocus I ⊆ thickeningMap I ⁻¹' 𝒜.regLocus I
  /-- `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J` on the zero set `Z'_IJ`. -/
  thickeningMap_footprintMap ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜'.kuranishi I J)
    (hx : thickeningMap J x ∈ kuranishiZeroSet 𝒜.kuranishi I J) :
    thickeningMap I (𝒜'.footprintMap h x) = 𝒜.footprintMap h ⟨thickeningMap J x, hx⟩

namespace ThickeningMap

attribute [simp] thickeningMap_act baseHomeomorph_thickeningMap kuranishi_thickeningMap

variable {g : C(X', X)} {𝒜 : ImplicitAtlas.Core Γ E ρ T act X}
  {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X'} (F : 𝒜'.ThickeningMap g 𝒜)

/-- A map of thickenings carries the zero set `Z'_IJ` of `𝒜'` into the zero set `Z_IJ` of `𝒜`,
and `Z'_IJ = f_J⁻¹(Z_IJ)`. -/
theorem thickeningMap_mem_kuranishiZeroSet_iff {I J : Finset A} {x : T' J} :
    F.thickeningMap J x ∈ kuranishiZeroSet 𝒜.kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜'.kuranishi I J := by
  simp only [mem_kuranishiZeroSet, F.kuranishi_thickeningMap]

/-- The extra obstruction `s_(J ∖ I)` of `𝒜` composed with `f_J` is that of `𝒜'`:
`s_(J ∖ I) ∘ f_J = s'_(J ∖ I)`. -/
@[simp]
theorem kuranishiSdiff_thickeningMap (I : Finset A) {J : Finset A} (x : T' J) :
    kuranishiSdiff 𝒜.kuranishi I J (F.thickeningMap J x) = kuranishiSdiff 𝒜'.kuranishi I J x :=
  funext fun _ ↦ by simp only [kuranishiSdiff_apply, F.kuranishi_thickeningMap]

/-- `f_I ∘ ψ'_IJ = ψ_IJ ∘ f_J`, with the domain of `ψ_IJ` supplied by
`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff`. -/
@[simp]
theorem thickeningMap_footprintMap_mk {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜'.kuranishi I J) :
    F.thickeningMap I (𝒜'.footprintMap h x) =
      𝒜.footprintMap h
        ⟨F.thickeningMap J x, F.thickeningMap_mem_kuranishiZeroSet_iff.2 x.property⟩ :=
  F.thickeningMap_footprintMap h x _

/-- `f_I` carries the image `U'_IJ` of `ψ'_IJ` into the image `U_IJ` of `ψ_IJ`. -/
theorem image_range_footprintMap_subset {I J : Finset A} (h : I ⊆ J) :
    F.thickeningMap I '' range (𝒜'.footprintMap h) ⊆ range (𝒜.footprintMap h) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, (F.thickeningMap_footprintMap_mk h x).symm⟩

include F in
/-- `g` carries the regular footprint `V'_I` of `𝒜'` into the regular footprint `V_I` of `𝒜`. -/
theorem mapsTo_footprint (I : Finset A) : MapsTo g (𝒜'.footprint I) (𝒜.footprint I) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒜'.mem_footprint.1 hy
  refine 𝒜.mem_footprint.2
    ⟨⟨F.thickeningMap I x, F.thickeningMap_mem_kuranishiZeroSet_iff.2 x.property⟩,
    F.regLocus_subset_preimage_regLocus I hx, ?_⟩
  rw [← F.thickeningMap_footprintMap_mk, F.baseHomeomorph_thickeningMap]

end ThickeningMap

end TauCeti.ImplicitAtlas.Core

end

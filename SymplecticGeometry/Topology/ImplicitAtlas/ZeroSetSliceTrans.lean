/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf

/-!
# The maps between the regular zeros of the slices, for `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `Z_K` for the regular zero
set of `X_K` and `W_IK ⊆ Z_K` for its part over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSlice`), and similarly `W_JK ⊆ Z_K` and
`W_IJ ⊆ Z_J`. Pointwise, `W_IK` lies in `W_JK`, the footprint map `ψ_JK` sends `W_IK` into
`W_IJ`, and `ψ_IJ ∘ ψ_JK = ψ_IK` on `W_IK` (`regZeroSetSlice_subset_regZeroSetSlice`,
`regZeroSetSliceFootprint_mem_regZeroSetSlice`,
`regZeroSetSliceFootprint_regZeroSetSliceFootprint`). This file turns these facts into continuous
maps and equations of morphisms of `TopCat`, in the form of their counterparts on the slices
`C_IK`, `C_JK`, `C_IJ` of the regular loci (`regLocusSliceFootprintRestrict` and the lemmas that
follow it in `SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate`):

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceFootprintRestrict`: the restriction
  `W_IK → W_IJ` of `ψ_JK`, with `coe_regZeroSetSliceFootprintRestrict_apply`;
* `ofHom_regZeroSetSliceInclusion_comp_inclusion`: the inclusions `W_IK → W_JK` and
  `C_IK → C_JK` commute with the inclusions `W_• → C_•`;
* `ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion`: the maps `W_IK → W_IJ`
  and `C_IK → C_IJ` commute with the inclusions `W_• → C_•`;
* `ofHom_inclusion_comp_regZeroSetSliceFootprint`: `ψ_JK` on `W_JK`, restricted to `W_IK`, is the
  map `W_IK → W_IJ` followed by the inclusion of `W_IJ` into `Z_J`;
* `regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict`,
  `regZeroSetSliceFootprint_comp_regZeroSetSliceFootprintRestrict` and
  `ofHom_regZeroSetSliceFootprintRestrict_comp`: the cocycle condition `ψ_IJ ∘ ψ_JK = ψ_IK` on
  `W_IK`, pointwise, as an equation of continuous maps, and in `TopCat`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.1.1 and
  3.2.1 (the implicit atlas, without and with boundary, its footprint maps and their cocycle
  condition), and Definition 4.1.3 (the compatibility of the isomorphisms of the virtual orientation
  sheaf with the footprint maps `ψ_IJ`; these maps serve its consistency with `ψ_IJ ψ_JK = ψ_IK` for
  `I ⊆ J ⊆ K`).
-/

public section

open CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The footprint map `ψ_JK`, for `I ⊆ J ⊆ K`, read from the part `W_IK` of the regular zero set
`Z_K` over `X_I^reg` to the part `W_IJ` of `Z_J` over `X_I^reg`
(`regZeroSetSliceFootprint_mem_regZeroSetSlice`), as a continuous map. -/
noncomputable def regZeroSetSliceFootprintRestrict {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    C(𝒜.regZeroSetSlice (hIJ.trans hJK), 𝒜.regZeroSetSlice hIJ) where
  toFun x := ⟨_, 𝒜.regZeroSetSliceFootprint_mem_regZeroSetSlice hIJ hJK x.val x.property⟩
  continuous_toFun := ((𝒜.regZeroSetSliceFootprint hJK).continuous.comp
    (continuous_inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK))).subtype_mk _

@[simp]
theorem coe_regZeroSetSliceFootprintRestrict_apply {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK x : 𝒜.regZeroSet J) =
      𝒜.regZeroSetSliceFootprint hJK
        (Set.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK) x) :=
  (rfl)

/-- **The cocycle condition on the regular zeros**, for the continuous map
`regZeroSetSliceFootprintRestrict`: for `I ⊆ J ⊆ K`, `ψ_IJ ∘ ψ_JK = ψ_IK` on `W_IK`. -/
@[simp]
theorem regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (x : 𝒜.regZeroSetSlice (hIJ.trans hJK)) :
    𝒜.regZeroSetSliceFootprint hIJ (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK x) =
      𝒜.regZeroSetSliceFootprint (hIJ.trans hJK) x :=
  𝒜.regZeroSetSliceFootprint_regZeroSetSliceFootprint hIJ hJK x.val x.property

/-- The cocycle condition on the regular zeros, `ψ_IJ ∘ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`, as an
equality of continuous maps from `W_IK` to the regular zero set `Z_I`. -/
theorem regZeroSetSliceFootprint_comp_regZeroSetSliceFootprintRestrict {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (𝒜.regZeroSetSliceFootprint hIJ).comp (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) =
      𝒜.regZeroSetSliceFootprint (hIJ.trans hJK) :=
  ContinuousMap.ext (𝒜.regZeroSetSliceFootprint_regZeroSetSliceFootprintRestrict hIJ hJK)

/-- For `I ⊆ J ⊆ K`, the inclusion `W_IK → C_IK` of the regular zeros into the slice of `X_K^reg`
over `X_I^reg`, followed by the inclusion `C_IK → C_JK` of the slices, is the inclusion
`W_IK → W_JK` followed by the inclusion `W_JK → C_JK`. -/
theorem ofHom_regZeroSetSliceInclusion_comp_inclusion {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
        ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) =
      ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
        ofHom (𝒜.regZeroSetSliceInclusion hJK) := by
  ext x
  simp

/-- For `I ⊆ J ⊆ K`, the map `W_IK → W_IJ` (`regZeroSetSliceFootprintRestrict`) followed by the
inclusion `W_IJ → C_IJ` is the inclusion `W_IK → C_IK` followed by the map `C_IK → C_IJ`
(`regLocusSliceFootprintRestrict`); both are restrictions of `ψ_JK`. -/
theorem ofHom_regZeroSetSliceFootprintRestrict_comp_regZeroSetSliceInclusion {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) ≫ ofHom (𝒜.regZeroSetSliceInclusion hIJ) =
      ofHom (𝒜.regZeroSetSliceInclusion (hIJ.trans hJK)) ≫
        ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK) := by
  ext x
  simp

/-- For `I ⊆ J ⊆ K`, the inclusion `W_IK → W_JK` followed by the footprint map
`ψ_JK : W_JK → Z_J` is the map `W_IK → W_IJ` (`regZeroSetSliceFootprintRestrict`) followed by the
inclusion `W_IJ → Z_J`. -/
theorem ofHom_inclusion_comp_regZeroSetSliceFootprint {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    ofHom (ContinuousMap.inclusion (𝒜.regZeroSetSlice_subset_regZeroSetSlice hIJ hJK)) ≫
        ofHom (𝒜.regZeroSetSliceFootprint hJK) =
      ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice hIJ)) := by
  ext x
  simp

/-- The cocycle condition on the regular zeros, `ψ_IJ ∘ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`, as an
equality of morphisms of topological spaces from `W_IK` to the regular zero set `Z_I`. -/
theorem ofHom_regZeroSetSliceFootprintRestrict_comp {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    ofHom (𝒜.regZeroSetSliceFootprintRestrict hIJ hJK) ≫ ofHom (𝒜.regZeroSetSliceFootprint hIJ) =
      ofHom (𝒜.regZeroSetSliceFootprint (hIJ.trans hJK)) := by
  rw [← TopCat.ofHom_comp, regZeroSetSliceFootprint_comp_regZeroSetSliceFootprintRestrict]

end TauCeti.ImplicitAtlasWithBoundary

end

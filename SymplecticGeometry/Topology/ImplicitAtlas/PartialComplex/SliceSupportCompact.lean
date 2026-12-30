/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist

/-!
# The supports in the slice over a compact set of the overlap are compact

Let `𝒜` be an implicit atlas with boundary, `I ⊆ J ⊆ B` finite sets of indices, `Y_IJ` the slice
`regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`, and for a compact set `K ⊆ X` let
`L_K = deformationSliceZeroSupportHom hIJ hJB K ⊆ Y_IJ` be the support on the slice. Write `L`
for the points of the regular zero set `Z_J` whose footprint lies in `V_I ∩ V_J`, and
`p = regZeroSetOverlapFootprint hIJ : L → V_I ∩ V_J` and `c = regZeroSetOverlapSliceMap hIJ :
L → Y_IJ` for the footprint map and the inclusion.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom_eq_image_preimage`: `L_K` is
  the image under `c` of the preimage of `K` under `p`, for every `K`.
* `TauCeti.ImplicitAtlasWithBoundary.isCompact_deformationSliceZeroSupportHom`: when `K` lies in
  `V_I ∩ V_J`, `L_K` is compact, since `p` is proper
  (`isProperMap_regZeroSetOverlapFootprint`) and `c` is continuous.

Neither statement involves the boundary of the slice, so both serve the relative and the absolute
local computations alike.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes).
-/

public section

open CategoryTheory TopCat TopologicalSpace Set

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The support `L_K ⊆ Y_IJ` on the slice is the image under the inclusion
`regZeroSetOverlapSliceMap hIJ : L → Y_IJ` of the points of `L` whose footprint
(`regZeroSetOverlapFootprint hIJ`) lies in `K`. -/
theorem deformationSliceZeroSupportHom_eq_image_preimage {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      𝒜.regZeroSetOverlapSliceMap hIJ ''
        (𝒜.regZeroSetOverlapFootprint hIJ ⁻¹' (Subtype.val ⁻¹' (K : Set X))) := by
  ext y
  rw [deformationSliceZeroSupportHom_apply, deformationSliceSupportHom_apply,
    preimage_deformationSlice_deformationSupport, mk_preimage_prod_right (mem_singleton 0)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzL : (z.val : 𝒜.regZeroSet J) ∈
        (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) := by
      rw [← SetLike.mem_coe, 𝒜.coe_map_footprintInter_eq_regZeroSetSlice hIJ]
      exact z.property
    refine ⟨⟨z.val, hzL⟩, ?_, Subtype.ext ?_⟩
    · rw [mem_preimage, mem_preimage, coe_regZeroSetOverlapFootprint_apply]
      exact hz
    · rw [coe_regZeroSetOverlapSliceMap_apply, coe_regZeroSetSliceInclusion_apply]
  · rintro ⟨x, hx, rfl⟩
    have hxW : (x.val : 𝒜.regZeroSet J) ∈ 𝒜.regZeroSetSlice hIJ := by
      rw [← 𝒜.coe_map_footprintInter_eq_regZeroSetSlice hIJ]
      exact x.property
    refine ⟨⟨x.val, hxW⟩, ?_, Subtype.ext ?_⟩
    · rw [mem_preimage, mem_preimage, coe_regZeroSetOverlapFootprint_apply] at hx
      exact hx
    · rw [coe_regZeroSetOverlapSliceMap_apply, coe_regZeroSetSliceInclusion_apply]

/-- **The support `L_K ⊆ Y_IJ` is compact** for a compact set `K ⊆ X` contained in
`V_I ∩ V_J`: it is the image under the continuous inclusion `L → Y_IJ` of the preimage of `K`
under the proper footprint map `L → V_I ∩ V_J`
(`deformationSliceZeroSupportHom_eq_image_preimage`, `isProperMap_regZeroSetOverlapFootprint`). -/
theorem isCompact_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X))
    (hK : (K : Set X) ⊆ (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :
    IsCompact (𝒜.deformationSliceZeroSupportHom hIJ hJB K) := by
  rw [deformationSliceZeroSupportHom_eq_image_preimage]
  refine ((𝒜.isProperMap_regZeroSetOverlapFootprint hIJ).isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' K.isCompact ?_)).image
    (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous
  rwa [Subtype.range_coe]

end TauCeti.ImplicitAtlasWithBoundary

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate

/-!
# The normal coordinate of `Z_IK` split along `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The slice `C_IK` of `X_K^reg` over
`X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice`) has the normal coordinate
`s_(K ∖ I) : X_K^reg → E_(K ∖ I)`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). To cut `C_IK` out of
`X_K^reg` in two steps, first by `s_(K ∖ J)` and then by the components of `s_K` along `J ∖ I`,
as `SymplecticGeometry.IsNormalCoordinate.fstSlice` and
`SymplecticGeometry.IsNormalCoordinate.sndSlice` do for a normal coordinate valued in a product,
this file moves `s_(K ∖ I)` to `E_(K ∖ J) × E_(J ∖ I)` by the linear isomorphism
`LinearEquiv.piFinsetSdiffSdiff`.

* `TauCeti.fst_piFinsetSdiffSdiff_kuranishiSdiff` and
  `TauCeti.snd_piFinsetSdiffSdiff_kuranishiSdiff`: for any family of Kuranishi maps, the two
  components of `s_(K ∖ I)` after the splitting are `s_(K ∖ J)` and the components of `s_K` along
  `J ∖ I`.
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`: the
  split map is a normal coordinate of `C_IK`
  (`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`).

The slice isomorphism of `s_(K ∖ I)` on `C_IK` is then the twist by the identification of the
orientation lines along this isomorphism followed by the two-step slice isomorphism of the split
map: this is
`IsNormalCoordinate.sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom`
applied to the unsplit normal coordinate `s_(K ∖ I)` of `C_IK`
(`isNormalCoordinate_regLocusSlice` for `I ⊆ K`) and to
`L = (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).toContinuousLinearEquiv`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  and Definition A.6.2.
-/

public section

open Set SymplecticGeometry

universe w

namespace TauCeti

variable {A : Type*} [DecidableEq A] {T : Finset A → Type*} {E : A → Type*}
  (R : Type*) [Semiring R] [∀ α, AddCommMonoid (E α)] [∀ α, Module R (E α)]
  (s : ∀ (J : Finset A) (α : J), T J → E α) {I J K : Finset A}

/-- For `I ⊆ J ⊆ K`, the component along `E_(K ∖ J)` of `s_(K ∖ I)`, for the splitting
`E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` of `LinearEquiv.piFinsetSdiffSdiff`, is `s_(K ∖ J)`. -/
@[simp]
theorem fst_piFinsetSdiffSdiff_kuranishiSdiff (hIJ : I ⊆ J) (hJK : J ⊆ K) (y : T K) :
    (LinearEquiv.piFinsetSdiffSdiff R E hIJ hJK (kuranishiSdiff s I K y)).1 =
      kuranishiSdiff s J K y := by
  ext α
  simp

/-- For `I ⊆ J ⊆ K`, the component along `E_(J ∖ I)` of `s_(K ∖ I)`, for the splitting
`E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` of `LinearEquiv.piFinsetSdiffSdiff`, is made of the
components `s_(K, α)` of `s_K` for `α ∈ J ∖ I`. -/
@[simp]
theorem snd_piFinsetSdiffSdiff_kuranishiSdiff (hIJ : I ⊆ J) (hJK : J ⊆ K) (y : T K) :
    (LinearEquiv.piFinsetSdiffSdiff R E hIJ hJK (kuranishiSdiff s I K y)).2 =
      fun α : (J \ I : Finset A) ↦ s K ⟨α, hJK (Finset.mem_sdiff.1 α.property).1⟩ y := by
  ext α
  simp

end TauCeti

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The split normal coordinate of `C_IK`.** For `I ⊆ J ⊆ K`, the map
`X_K^reg → E_(K ∖ J) × E_(J ∖ I)` that sends `y` to `s_(K ∖ I)(y)` split by
`LinearEquiv.piFinsetSdiffSdiff`, that is to `(s_(K ∖ J)(y), (s_(K, α)(y))_(α ∈ J ∖ I))`, is a
normal coordinate of the slice of `X_K^reg` over `X_I^reg`, for the charts `regLocusChartedSpace`
of `X_K^reg` and the model of `X_I^reg`. -/
theorem isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocus K ↦ (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).toContinuousLinearEquiv
        (kuranishiSdiff 𝒜.kuranishi I K y))
      (𝒜.regLocusSlice (hIJ.trans hJK)) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).continuousLinearEquiv_comp _

end TauCeti.ImplicitAtlasWithBoundary

end

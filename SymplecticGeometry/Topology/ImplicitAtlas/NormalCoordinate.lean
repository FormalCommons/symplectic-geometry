/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.Basic
public import SymplecticGeometry.LinearAlgebra.Pi
public import SymplecticGeometry.Topology.ContinuousMap.RestrictPreimage
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.RepresentationTheory.Pi.External
import TauCeti.Topology.ImplicitAtlas.LocalHomeomorph
import TauCeti.Topology.IsLocalHomeomorph.Basic
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The Kuranishi maps of an implicit atlas are normal coordinates of the slices `Z_IJ`

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) whose
thickenings live in a universe `Type w`, and let `I ⊆ J`. The slice `Z_IJ = s_(J ∖ I)⁻¹(0)` of
the thickening `X_J`, over the regular locus `X_I^reg`, is the set
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice` of points `y` of `X_J^reg` at which
`s_(J ∖ I)` vanishes and whose footprint `ψ_IJ(y)` lies in `X_I^reg`.

On the slice, `ψ_IJ` is a continuous map to `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint`). It is a local homeomorphism
(`TauCeti.ImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceFootprint`): the slice is
homeomorphic to the open set `ψ_IJ⁻¹(X_I^reg)` of `Z_IJ`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceHomeomorph`), on which Tau Ceti's
`TauCeti.ImplicitAtlas.Core.isLocalHomeomorph_restrict_footprintMap` applies. At `I ⊆ I`, by
Tau Ceti's field `TauCeti.ImplicitAtlas.Core.footprintMap_self`, the slice is all of `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_self`) and `ψ_II` is its inclusion
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint_self`). For
`I ⊆ J ⊆ K`, the slice of `X_K^reg` over `X_I^reg` lies in the slice over `X_J^reg`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_subset_regLocusSlice`, whose proof follows a
step of Tau Ceti's `TauCeti.ImplicitAtlas.Core.exists_isOpen_forall_footprintMap_mem_regLocus`).

On the slice of `X_K^reg` over `X_I^reg`, the footprint map `ψ_JK` lands in the slice of `X_J^reg`
over `X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint_mem_regLocusSlice`),
which gives the continuous map
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprintRestrict` between the two slices. It
satisfies the cocycle condition `ψ_IJ ∘ ψ_JK = ψ_IK` of the atlas
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceFootprint_regLocusSliceFootprintRestrict`
pointwise, `regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict` for continuous maps and
`ofHom_regLocusSliceFootprintRestrict_comp` for morphisms of `TopCat`), and so is a local
homeomorphism (`isLocalHomeomorph_regLocusSliceFootprintRestrict`), by Mathlib's
`IsLocalHomeomorph.of_comp`. Conversely, a point of the slice of `X_K^reg` over `X_J^reg`
whose footprint `ψ_JK` lies in the slice of `X_J^reg` over `X_I^reg` lies in the slice of
`X_K^reg` over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.preimage_regLocusSliceFootprint_regLocusSlice`), so the
inclusion is a homeomorphism of the slice of `X_K^reg` over `X_I^reg` onto that preimage
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSlicePreimageHomeomorph`), which followed by the
restriction of `ψ_JK` is `regLocusSliceFootprintRestrict`
(`restrictPreimage_comp_regLocusSlicePreimageHomeomorph`). For any
implicit atlas, on `Z_JK`, `s_(J ∖ I) ∘ ψ_JK` is the
component of `s_(K ∖ I)` along `E_(J ∖ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.Core.kuranishiSdiff_footprintMap`), the first factor of the splitting
`LinearEquiv.piFinsetSdiff`; on the slice of `X_K^reg` over `X_J^reg`
this is `TauCeti.ImplicitAtlasWithBoundary.kuranishiSdiff_regLocusSliceFootprint`. By Tau Ceti's
field `TauCeti.ImplicitAtlas.Core.kuranishi_act`, `s_(J ∖ I)` is `Γ_J`-equivariant, with `Γ_J`
acting on `E_(J ∖ I)` through `Γ_J → Γ_(J ∖ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.Core.kuranishiSdiff_act`).

With the charts `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` on `X_J^reg` and
`X_I^reg`, the map `s_(J ∖ I) : X_J^reg → E_(J ∖ I)` is a normal coordinate of this slice in the
sense of `SymplecticGeometry.IsNormalCoordinate`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). Its normal slice charts
(`TauCeti.ImplicitAtlasWithBoundary.isNormalSliceChart_of_product`) are the local
product charts of the atlas read on the model `SymplecticGeometry.HalfSpaceOrSelf` of `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph_halfSpaceOrSelf`), cut down to
an open part of `X_J^reg` over which the footprints of `Z_IJ` are regular
(`TauCeti.ImplicitAtlas.Core.exists_isOpen_forall_footprintMap_mem_regLocus`), with their two
factors swapped. This puts them on the one model that `SymplecticGeometry.IsNormalSliceChart`
asks for. The boundary condition of a normal slice chart is about the manifold interior
of `X_J^reg`, which is the complement of the boundary `∂X_J` of the atlas
(`TauCeti.ImplicitAtlasWithBoundary.interior_regLocus`); the product chart cuts `∂X_J` out by its
first factor. The lemma `TauCeti.ImplicitAtlasWithBoundary.isNormalSliceChart_of_product` is stated
for any charted space with a map to `X_J^reg` and a chart on it, and
`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_of_product` turns a family of such product
charts, given on a space into which the charted space embeds openly, into a normal coordinate.
`X_J^reg` is the case of its inclusion into `X_J`; the closed strata of a cell-like
stratification, which map into `X_J^reg`, get their normal coordinates from it too.

So `SymplecticGeometry.IsNormalCoordinate.chartedSpace` puts charts on the slice, on the model
of `X_I^reg`, for which the manifold boundary of the slice is the trace of that of `X_J^reg`.
For `I ⊆ J ⊆ K`, pulling `s_(J ∖ I)` back along the local homeomorphism `ψ_JK` from the slice of
`X_K^reg` over `X_J^reg`, with these charts, gives a normal coordinate `s_(J ∖ I) ∘ ψ_JK` of the
slice of `X_K^reg` over `X_I^reg`, seen as the preimage of the slice of `X_J^reg` over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`,
from `SymplecticGeometry.IsNormalCoordinate.comp_of_finrank_eq`).

For a set `Y` of `X_J^reg` and a set `Y'` of `X_I^reg` such that a point of the slice lies in `Y`
exactly when `ψ_IJ` sends it into `Y'`, `ψ_IJ` restricts to a map from the part `Y ↓∩ C_IJ` of
the slice in `Y` to `Y'`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint`), along the inclusion
`ContinuousMap.preimageValInclusion Y C_IJ`. It is a local homeomorphism
(`TauCeti.ImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceInterFootprint`), as the
restriction of `ψ_IJ` to the whole preimage of `Y'` (Tau Ceti's
`IsLocalHomeomorph.of_isEmbedding_of_range_eq`). At `I ⊆ I` it is the inclusion of `Y ↓∩ C_II`
into `Y` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint_self`). The closed strata
of a cell-like stratification and their boundaries are such sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and 4.1.3.
-/

public section

open Set Topology TopologicalSpace SymplecticGeometry CategoryTheory

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The slice `Z_IJ` of `X_J^reg` over the regular locus `X_I^reg`, for `I ⊆ J`: the points `y`
of `X_J^reg` in the zero set `Z_IJ` of `s_(J ∖ I)` whose footprint `ψ_IJ(y)` lies in `X_I^reg`. -/
def regLocusSlice {I J : Finset A} (h : I ⊆ J) : Set (𝒜.regLocus J) :=
  {y | ∃ hy : (y : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J,
    𝒜.footprintMap h ⟨y, hy⟩ ∈ 𝒜.regLocus I}

/-- A point of `X_J^reg` lies in the slice over `X_I^reg` when it lies in `Z_IJ` and its footprint
lies in `X_I^reg`. -/
@[simp]
theorem mem_regLocusSlice {I J : Finset A} {h : I ⊆ J} {y : 𝒜.regLocus J} :
    y ∈ 𝒜.regLocusSlice h ↔ ∃ hy : (y : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J,
      𝒜.footprintMap h ⟨y, hy⟩ ∈ 𝒜.regLocus I :=
  Iff.rfl

/-- When `d + dim E_I < 0`, the slice over `X_I^reg` is empty, since `X_I^reg` is
(`regLocus_eq_empty_of_neg`). -/
theorem regLocusSlice_eq_empty_of_neg {I J : Finset A} (h : I ⊆ J)
    (hI : d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) < 0) : 𝒜.regLocusSlice h = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hy⟩ ↦ by
    simp [𝒜.regLocus_eq_empty_of_neg hI] at hy

/-- When `d + dim E_I < 0`, the slice over `X_I^reg` is empty (`regLocusSlice_eq_empty_of_neg`). -/
theorem isEmpty_regLocusSlice_of_neg {I J : Finset A} (hIJ : I ⊆ J)
    (hI : d + Module.finrank ℝ ((α : I) → E α) < 0) : IsEmpty (𝒜.regLocusSlice hIJ) := by
  rw [Module.natCast_finrank_pi_finset] at hI
  exact isEmpty_coe_sort.mpr (𝒜.regLocusSlice_eq_empty_of_neg hIJ hI)

/-- For `I ⊆ J ⊆ K`, the slice of `X_K^reg` over `X_I^reg` lies in the slice over `X_J^reg`: a
point of `Z_IK` whose footprint `ψ_IK` is regular lies in `Z_JK` and has a regular footprint
`ψ_JK`. -/
theorem regLocusSlice_subset_regLocusSlice {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    𝒜.regLocusSlice (hIJ.trans hJK) ⊆ 𝒜.regLocusSlice hJK := by
  intro y hy
  obtain ⟨hIK, hreg⟩ := 𝒜.mem_regLocusSlice.1 hy
  have hJK' : (y : T K) ∈ kuranishiZeroSet 𝒜.kuranishi J K := kuranishiZeroSet_mono _ hIJ K hIK
  refine 𝒜.mem_regLocusSlice.2 ⟨hJK', 𝒜.mem_regLocus_of_footprintMap_mem hIJ
    ⟨_, (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK ⟨_, hJK'⟩).1 hIK⟩ ?_⟩
  rwa [𝒜.footprintMap_footprintMap_mk hIJ hJK ⟨_, hJK'⟩ hIK]

/-- The footprint map `ψ_IJ`, for `I ⊆ J`, read on the slice `regLocusSlice h ⊆ X_J^reg` over
`X_I^reg`, as a continuous map to the regular locus `X_I^reg`. -/
def regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regLocusSlice h, 𝒜.regLocus I) where
  toFun y := ⟨𝒜.footprintMap h ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩,
    (𝒜.mem_regLocusSlice.1 y.property).snd⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((𝒜.continuous_footprintMap h).comp ?_) _
    exact (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regLocusSliceFootprint_apply {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regLocusSlice h) :
    (𝒜.regLocusSliceFootprint h y : T I) =
      𝒜.footprintMap h ⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩ :=
  (rfl)

/-- The slice of `X_I^reg` over itself is all of `X_I^reg`: every point lies in `Z_II`, and its
footprint `ψ_II` is itself. -/
@[simp]
theorem regLocusSlice_self (I : Finset A) : 𝒜.regLocusSlice (subset_refl I) = univ :=
  eq_univ_of_forall fun y ↦ 𝒜.mem_regLocusSlice.2
    ⟨mem_kuranishiZeroSet_self _ _, by rw [𝒜.footprintMap_self]; exact y.property⟩

/-- On the slice of `X_I^reg` over itself, the footprint map `ψ_II` sends a point to itself. -/
@[simp]
theorem regLocusSliceFootprint_self_apply (I : Finset A)
    (y : 𝒜.regLocusSlice (subset_refl I)) :
    𝒜.regLocusSliceFootprint (subset_refl I) y = y :=
  Subtype.ext (𝒜.footprintMap_self I _)

/-- On the slice of `X_I^reg` over itself, the footprint map `ψ_II` is the inclusion of the slice
into `X_I^reg`. -/
theorem regLocusSliceFootprint_self (I : Finset A) :
    𝒜.regLocusSliceFootprint (subset_refl I) =
      ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I)) :=
  ContinuousMap.ext (𝒜.regLocusSliceFootprint_self_apply I)

/-- The slice `regLocusSlice h ⊆ X_J^reg` over `X_I^reg` and the open set `ψ_IJ⁻¹(X_I^reg)` of
`Z_IJ` are the same subspace of `X_J`, since `ψ_IJ⁻¹(X_I^reg) ⊆ X_J^reg`. -/
def regLocusSliceHomeomorph {I J : Finset A} (h : I ⊆ J) :
    𝒜.regLocusSlice h ≃ₜ (𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) where
  toFun y := ⟨⟨y.val, (𝒜.mem_regLocusSlice.1 y.property).fst⟩,
    (𝒜.mem_regLocusSlice.1 y.property).snd⟩
  invFun p := ⟨⟨p.val, 𝒜.mem_regLocus_of_footprintMap_mem h p.val p.property⟩,
    𝒜.mem_regLocusSlice.2 ⟨p.val.property, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

@[simp]
theorem coe_regLocusSliceHomeomorph_apply {I J : Finset A} (h : I ⊆ J)
    (y : 𝒜.regLocusSlice h) : ((𝒜.regLocusSliceHomeomorph h y : _) : T J) = y :=
  (rfl)

@[simp]
theorem coe_regLocusSliceHomeomorph_symm_apply {I J : Finset A} (h : I ⊆ J)
    (p : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) :
    (((𝒜.regLocusSliceHomeomorph h).symm p : 𝒜.regLocus J) : T J) = p :=
  (rfl)

/-- **The footprint map of the slice is a local homeomorphism.** For `I ⊆ J`, the footprint map
`ψ_IJ` from the slice `regLocusSlice h ⊆ X_J^reg` over `X_I^reg` to `X_I^reg` is a local
homeomorphism. -/
theorem isLocalHomeomorph_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    IsLocalHomeomorph (𝒜.regLocusSliceFootprint h) := by
  refine IsLocalHomeomorph.of_comp (g := Subtype.val) ?_
    (𝒜.isOpen_regLocus I).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (𝒜.regLocusSliceFootprint h).continuous
  exact (𝒜.isLocalHomeomorph_restrict_footprintMap h).comp
    (𝒜.regLocusSliceHomeomorph h).isLocalHomeomorph

/-- For `I ⊆ J ⊆ K`, the footprint map `ψ_JK` of the slice of `X_K^reg` over `X_J^reg` sends a
point of the slice over `X_I^reg`, which lies in the former
(`regLocusSlice_subset_regLocusSlice`), into the slice of `X_J^reg` over `X_I^reg`. -/
theorem regLocusSliceFootprint_mem_regLocusSlice {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (y : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    𝒜.regLocusSliceFootprint hJK (inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) y) ∈
      𝒜.regLocusSlice hIJ := by
  obtain ⟨hIK, hreg⟩ := 𝒜.mem_regLocusSlice.1 y.property
  have hmem : (𝒜.regLocusSliceFootprint hJK
      (inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) y) : T J) ∈
      kuranishiZeroSet 𝒜.kuranishi I J := by
    rw [coe_regLocusSliceFootprint_apply]
    exact (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK _).1 hIK
  refine 𝒜.mem_regLocusSlice.2 ⟨hmem, ?_⟩
  simp only [coe_regLocusSliceFootprint_apply]
  rwa [𝒜.footprintMap_footprintMap_mk hIJ hJK]

/-- The footprint map `ψ_JK`, for `I ⊆ J ⊆ K`, read from the slice of `X_K^reg` over `X_I^reg` to
the slice of `X_J^reg` over `X_I^reg` (`regLocusSliceFootprint_mem_regLocusSlice`), as a
continuous map. -/
def regLocusSliceFootprintRestrict {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    C(𝒜.regLocusSlice (hIJ.trans hJK), 𝒜.regLocusSlice hIJ) where
  toFun y := ⟨_, 𝒜.regLocusSliceFootprint_mem_regLocusSlice hIJ hJK y⟩
  continuous_toFun := ((𝒜.regLocusSliceFootprint hJK).continuous.comp
    (continuous_inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK))).subtype_mk _

@[simp]
theorem coe_regLocusSliceFootprintRestrict_apply {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (y : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    (𝒜.regLocusSliceFootprintRestrict hIJ hJK y : 𝒜.regLocus J) =
      𝒜.regLocusSliceFootprint hJK (inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) y) :=
  (rfl)

/-- **The cocycle condition on the slices.** For `I ⊆ J ⊆ K`, on the slice of `X_K^reg` over
`X_I^reg`, the footprint maps satisfy `ψ_IJ ∘ ψ_JK = ψ_IK`. -/
@[simp]
theorem regLocusSliceFootprint_regLocusSliceFootprintRestrict {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (y : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    𝒜.regLocusSliceFootprint hIJ (𝒜.regLocusSliceFootprintRestrict hIJ hJK y) =
      𝒜.regLocusSliceFootprint (hIJ.trans hJK) y := by
  ext
  simp only [coe_regLocusSliceFootprint_apply]
  exact 𝒜.footprintMap_footprintMap_mk hIJ hJK _ (𝒜.mem_regLocusSlice.1 y.property).fst

/-- For `I ⊆ J ⊆ K`, the points of the slice of `X_K^reg` over `X_J^reg` whose footprint `ψ_JK`
lies in the slice of `X_J^reg` over `X_I^reg` are exactly those of the slice of `X_K^reg` over
`X_I^reg` (`regLocusSlice_subset_regLocusSlice`). -/
theorem preimage_regLocusSliceFootprint_regLocusSlice {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ =
      range (inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) := by
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨hJK', -⟩ := 𝒜.mem_regLocusSlice.1 y.property
    obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 hy
    rw [coe_regLocusSliceFootprint_apply] at hz
    have hIK : ((y : 𝒜.regLocus K) : T K) ∈ kuranishiZeroSet 𝒜.kuranishi I K :=
      (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK ⟨_, hJK'⟩).2 hz
    refine ⟨⟨y, 𝒜.mem_regLocusSlice.2 ⟨hIK, ?_⟩⟩, rfl⟩
    rw [← 𝒜.footprintMap_footprintMap_mk hIJ hJK ⟨_, hJK'⟩ hIK]
    exact hreg
  · rintro _ ⟨y, rfl⟩
    exact 𝒜.regLocusSliceFootprint_mem_regLocusSlice hIJ hJK y

/-- For `I ⊆ J ⊆ K`, the slice of `X_K^reg` over `X_I^reg` is homeomorphic, by the inclusion
`regLocusSlice_subset_regLocusSlice`, to the preimage under the footprint map `ψ_JK` of the slice
of `X_J^reg` over `X_I^reg`, as a subspace of the slice of `X_K^reg` over `X_J^reg`
(`preimage_regLocusSliceFootprint_regLocusSlice`). -/
noncomputable def regLocusSlicePreimageHomeomorph {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    𝒜.regLocusSlice (hIJ.trans hJK) ≃ₜ
      (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ) :=
  (Topology.IsEmbedding.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)).toHomeomorph.trans
    (Homeomorph.setCongr (𝒜.preimage_regLocusSliceFootprint_regLocusSlice hIJ hJK).symm)

@[simp]
theorem coe_regLocusSlicePreimageHomeomorph_apply {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (y : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK y : 𝒜.regLocusSlice hJK) =
      inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) y :=
  (rfl)

/-- For `I ⊆ J ⊆ K`, the inverse of `regLocusSlicePreimageHomeomorph` sends a point of the
preimage to the same point of `X_K^reg`. -/
@[simp]
theorem coe_regLocusSlicePreimageHomeomorph_symm_apply {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) (x : 𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ) :
    (((𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).symm x : 𝒜.regLocusSlice (hIJ.trans hJK)) :
        𝒜.regLocus K) = ((x : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K) :=
  congrArg (fun y : 𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ ↦
      ((y : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K))
    ((𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).apply_symm_apply x)

/-- For `I ⊆ J ⊆ K`, the homeomorphism `regLocusSlicePreimageHomeomorph` followed by the inclusion
of the preimage into the slice of `X_K^reg` over `X_J^reg` is the inclusion of the slice of
`X_K^reg` over `X_I^reg` into it. -/
theorem subtypeVal_comp_regLocusSlicePreimageHomeomorph {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    (ContinuousMap.subtypeVal (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)).comp
        (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap =
      ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) :=
  ContinuousMap.ext (𝒜.coe_regLocusSlicePreimageHomeomorph_apply hIJ hJK)

/-- `subtypeVal_comp_regLocusSlicePreimageHomeomorph` as an equality of morphisms of topological
spaces. -/
theorem ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    TopCat.ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap ≫
        TopCat.ofHom
          (ContinuousMap.subtypeVal (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) =
      TopCat.ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) := by
  rw [← TopCat.ofHom_comp, subtypeVal_comp_regLocusSlicePreimageHomeomorph]

/-- For `I ⊆ J ⊆ K`, the homeomorphism `regLocusSlicePreimageHomeomorph` followed by the
restriction of the footprint map `ψ_JK` to the preimage of the slice of `X_J^reg` over `X_I^reg`
is `regLocusSliceFootprintRestrict`. -/
theorem restrictPreimage_comp_regLocusSlicePreimageHomeomorph {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    ((𝒜.regLocusSliceFootprint hJK).restrictPreimage (𝒜.regLocusSlice hIJ)).comp
        (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap =
      𝒜.regLocusSliceFootprintRestrict hIJ hJK :=
  ContinuousMap.ext fun _ ↦ (rfl)

/-- The cocycle condition on the slices, `ψ_IJ ∘ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`, as an equality of
continuous maps from the slice of `X_K^reg` over `X_I^reg` to `X_I^reg`. -/
theorem regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (𝒜.regLocusSliceFootprint hIJ).comp (𝒜.regLocusSliceFootprintRestrict hIJ hJK) =
      𝒜.regLocusSliceFootprint (hIJ.trans hJK) :=
  ContinuousMap.ext (𝒜.regLocusSliceFootprint_regLocusSliceFootprintRestrict hIJ hJK)

/-- The cocycle condition on the slices, `ψ_IJ ∘ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`, as an equality of
morphisms of topological spaces from the slice of `X_K^reg` over `X_I^reg` to `X_I^reg`. -/
theorem ofHom_regLocusSliceFootprintRestrict_comp {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK) ≫
        TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ) =
      TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK)) := by
  rw [← TopCat.ofHom_comp, regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict]

/-- For `I ⊆ J ⊆ K`, the map from the slice of `X_K^reg` over `X_I^reg` to the slice of `X_J^reg`
over `X_I^reg`, followed by the inclusion into `X_J^reg`, is the inclusion into the slice of
`X_K^reg` over `X_J^reg` followed by its footprint map `ψ_JK`. -/
theorem ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)) =
      TopCat.ofHom (ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)) ≫
        TopCat.ofHom (𝒜.regLocusSliceFootprint hJK) := by
  ext y
  simp

/-- For `I ⊆ J ⊆ K`, the map from the slice of `X_K^reg` over `X_I^reg` to the slice of `X_J^reg`
over `X_I^reg` induced by the footprint map `ψ_JK` is a local homeomorphism. -/
theorem isLocalHomeomorph_regLocusSliceFootprintRestrict {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) : IsLocalHomeomorph (𝒜.regLocusSliceFootprintRestrict hIJ hJK) := by
  refine IsLocalHomeomorph.of_comp ?_ (𝒜.isLocalHomeomorph_regLocusSliceFootprint hIJ)
    (𝒜.regLocusSliceFootprintRestrict hIJ hJK).continuous
  rw [← ContinuousMap.coe_comp, regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict]
  exact 𝒜.isLocalHomeomorph_regLocusSliceFootprint (hIJ.trans hJK)

/-- **The normal coordinate of a slice of a slice.** For `J ⊆ K` and any `I`, at a point `y` of the
slice of `X_K^reg` over `X_J^reg`, the extra obstruction `s_(J ∖ I)` at the footprint `ψ_JK(y)` is
the component along `E_(J ∖ I)` of `s_(K ∖ I)(y)`, for the splitting
`E_(K ∖ I) ≃ E_(J ∖ I) × E_((K ∖ I) ∖ (J ∖ I))` of `LinearEquiv.piFinsetSdiff`. -/
theorem kuranishiSdiff_regLocusSliceFootprint (I : Finset A) {J K : Finset A} (hJK : J ⊆ K)
    (y : 𝒜.regLocusSlice hJK) :
    kuranishiSdiff 𝒜.kuranishi I J (𝒜.regLocusSliceFootprint hJK y : T J) =
      (LinearEquiv.piFinsetSdiff ℝ E (Finset.sdiff_subset_sdiff hJK (subset_refl I))
        (kuranishiSdiff 𝒜.kuranishi I K ((y : 𝒜.regLocus K) : T K))).1 := by
  rw [coe_regLocusSliceFootprint_apply, LinearEquiv.piFinsetSdiff_apply]
  exact ImplicitAtlas.Core.kuranishiSdiff_footprintMap _ I hJK _

/-- **Product charts are normal slice charts.** For `I ⊆ J`, let `M` be a charted space on the
model `𝓘` with a map `f : M → X_J^reg`, and `e : M → H' × E_(J ∖ I)` a partial homeomorphism
whose second factor is `s_(J ∖ I) ∘ f`, such that a point of the source of `e` lies in the manifold
interior of `M` exactly when `𝓘'` sends the first factor of its image into the interior of its
range. Then `e`, cut down to an open set `W` of `M` whose points that `f` sends into `Z_IJ` have
regular footprints, with its factors swapped, is a normal slice chart of the preimage under `f` of
the slice `regLocusSlice h`, for the normal coordinate `s_(J ∖ I) ∘ f` and the models `𝓘`, `𝓘'`. -/
theorem isNormalSliceChart_of_product {I J : Finset A} (h : I ⊆ J) {F H F' H' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [TopologicalSpace H'] (𝓘 : ModelWithCorners ℝ F H)
    (𝓘' : ModelWithCorners ℝ F' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → 𝒜.regLocus J) (e : OpenPartialHomeomorph M (H' × ((α : ↥(J \ I)) → E α)))
    {W : Set M} (hW : IsOpen W)
    (hWreg : ∀ y ∈ W, ∀ hz : ((f y : 𝒜.regLocus J) : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J,
      𝒜.footprintMap h ⟨_, hz⟩ ∈ 𝒜.regLocus I)
    (hsnd : ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒜.kuranishi I J (f y : T J))
    (hint : ∀ y ∈ e.source, (y ∈ 𝓘.interior M ↔ 𝓘' (e y).1 ∈ interior (range 𝓘'))) :
    IsNormalSliceChart 𝓘 𝓘'
      (fun y ↦ kuranishiSdiff 𝒜.kuranishi I J (f y : T J)) (f ⁻¹' 𝒜.regLocusSlice h)
      ((e.restrOpen W hW).trans (Homeomorph.prodComm _ _).toOpenPartialHomeomorph) := by
  set c := (e.restrOpen W hW).trans (Homeomorph.prodComm _ _).toOpenPartialHomeomorph
  have hsrc : ∀ y, y ∈ c.source ↔ y ∈ e.source ∧ y ∈ W := fun y ↦ by
    simp [c]
  have happ : ∀ y, c y = ((e y).2, (e y).1) := fun y ↦ by
    simp [c, Prod.swap]
  refine ⟨fun y hy ↦ ?_, TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [happ]
    exact hsnd _ ((hsrc y).1 hy).1
  · obtain ⟨hye, hyW⟩ := (hsrc y).1 hy
    simp only [happ, mem_prod, mem_singleton_iff, mem_univ, and_true, hsnd _ hye,
      kuranishiSdiff_eq_zero_iff, mem_preimage, mem_regLocusSlice]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hWreg y hyW hz⟩⟩
  · rw [happ]
    exact hint _ ((hsrc y).1 hy).1

/-- **Product charts give normal coordinates.** For `I ⊆ J`, let `M` be a charted space on the
model `𝓘` with a continuous map `f : M → X_J^reg`, and `ι : M → N` an open embedding into a space
`N` with a map `g : N → X_J` such that `g ∘ ι = f`. Let `B` be a set of `N` such that a point of
`M` lies in the manifold interior of `M` exactly when `ι` sends it into `B`. Suppose that `ι`
sends each point of the preimage under `f` of the slice `regLocusSlice h` into the source of a
partial homeomorphism `c : N → H' × E_(J ∖ I)` whose second factor is `s_(J ∖ I) ∘ g`, and such
that a point of its source lies in `B` exactly when `𝓘'` sends the first factor of its image into
the interior of its range. Then `s_(J ∖ I) ∘ f` is a normal coordinate of that preimage, for `𝓘`
and `𝓘'`. Its normal slice charts are the charts `c` pulled back along `ι`, cut down to an open
set over which the footprints of `Z_IJ` are regular, with their factors swapped
(`isNormalSliceChart_of_product`). -/
theorem isNormalCoordinate_of_product {I J : Finset A} (h : I ⊆ J) {F H F' H' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [TopologicalSpace H'] (𝓘 : ModelWithCorners ℝ F H)
    (𝓘' : ModelWithCorners ℝ F' H') {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] (f : M → 𝒜.regLocus J) (hf : Continuous f) {ι : M → N}
    (hι : IsOpenEmbedding ι) {g : N → T J} (hgι : ∀ y, g (ι y) = f y) (B : Set N)
    (hint : ∀ y : M, y ∈ 𝓘.interior M ↔ ι y ∈ B)
    (hchart : ∀ x ∈ f ⁻¹' 𝒜.regLocusSlice h,
      ∃ c : OpenPartialHomeomorph N (H' × ((α : ↥(J \ I)) → E α)), ι x ∈ c.source ∧
        (∀ y ∈ c.source, y ∈ B ↔ 𝓘' (c y).1 ∈ interior (range 𝓘')) ∧
        ∀ y ∈ c.source, (c y).2 = kuranishiSdiff 𝒜.kuranishi I J (g y)) :
    IsNormalCoordinate 𝓘 𝓘' (fun y ↦ kuranishiSdiff 𝒜.kuranishi I J (f y : T J))
      (f ⁻¹' 𝒜.regLocusSlice h) := by
  refine isNormalCoordinate_iff.2 fun x hx ↦ ?_
  obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 hx
  obtain ⟨W, hWo, hxW, hW⟩ := 𝒜.exists_isOpen_forall_footprintMap_mem_regLocus h ⟨_, hz⟩ hreg
  obtain ⟨c, hxc, hB, hsnd⟩ := hchart x hx
  have : Nonempty M := ⟨x⟩
  set e := (hι.toOpenPartialHomeomorph ι).trans c
  have hsrc : ∀ y, y ∈ e.source ↔ ι y ∈ c.source := fun y ↦ by
    simp [e]
  have happ : ∀ y, e y = c (ι y) := fun y ↦ by
    simp [e]
  refine ⟨_, ?_, 𝒜.isNormalSliceChart_of_product h _ _ f e
    (hWo.preimage (continuous_subtypeVal.comp hf))
    (fun y hy hz ↦ hW (subset_refl I) h ⟨_, hz⟩ hy) (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · simpa [hsrc] using ⟨hxc, hxW⟩
  · rw [happ, ← hgι]
    exact hsnd _ ((hsrc y).1 hy)
  · rw [hint, happ]
    exact hB _ ((hsrc y).1 hy)

/-- **`s_(J ∖ I)` is a normal coordinate of `Z_IJ`.** For `I ⊆ J`, the map
`s_(J ∖ I) : X_J^reg → E_(J ∖ I)` is a normal coordinate, in the sense of `IsNormalCoordinate`,
of the slice `Z_IJ` of `X_J^reg` over `X_I^reg`, for the charts `regLocusChartedSpace` of
`X_J^reg` and the model of `X_I^reg`. -/
theorem isNormalCoordinate_regLocusSlice {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace J
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) (𝒜.regLocusSlice h) := by
  let := 𝒜.regLocusChartedSpace J
  refine 𝒜.isNormalCoordinate_of_product h _ _ id continuous_id (g := id)
    (𝒜.isOpen_regLocus J).isOpenEmbedding_subtypeVal (fun _ ↦ rfl) (𝒜.boundary J)ᶜ
    (fun y ↦ ?_) fun x ⟨hz, hreg⟩ ↦ ?_
  · rw [interior_regLocus, mem_ofPred_eq, mem_compl_iff]
  · obtain ⟨e, hxe, hbd, hsnd⟩ := 𝒜.exists_openPartialHomeomorph_halfSpaceOrSelf h ⟨_, hz⟩ hreg
    exact ⟨e, hxe, fun y hy ↦ by rw [mem_compl_iff, hbd y hy, not_not], hsnd⟩

/-- **`s_(J ∖ I) ∘ ψ_JK` is a normal coordinate.** For `I ⊆ J ⊆ K`, on the slice of `X_K^reg`
over `X_J^reg`, with its charts from `isNormalCoordinate_regLocusSlice` on the model of `X_J^reg`,
the map `s_(J ∖ I) ∘ ψ_JK` is a normal coordinate of the preimage under `ψ_JK` of the slice of
`X_J^reg` over `X_I^reg`, for the model of `X_J^reg` and that of `X_I^reg`. That preimage is the
slice of `X_K^reg` over `X_I^reg` (`preimage_regLocusSliceFootprint_regLocusSlice`). -/
theorem isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      ((fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) ∘ 𝒜.regLocusSliceFootprint hJK)
      (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace K
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  exact (𝒜.isNormalCoordinate_regLocusSlice hIJ).comp_of_finrank_eq
    (𝒜.isLocalHomeomorph_regLocusSliceFootprint hJK) rfl

section SliceInter

open Set.Notation

/-- The footprint map `Y ↓∩ C_IJ → Y'`, the restriction of `ψ_IJ = regLocusSliceFootprint h` to
the part of the slice `C_IJ` in a set `Y` of `X_J^reg`, for a set `Y'` of `X_I^reg` such that a
point of `C_IJ` lies in `Y` exactly when `ψ_IJ` sends it into `Y'`. -/
def regLocusSliceInterFootprint {I J : Finset A} (h : I ⊆ J) {Y : Set (𝒜.regLocus J)}
    {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    C(Y ↓∩ 𝒜.regLocusSlice h, Y') where
  toFun y := ⟨𝒜.regLocusSliceFootprint h
    (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h) y), (hY _).2 y.val.property⟩
  continuous_toFun := ((𝒜.regLocusSliceFootprint h).continuous.comp
    (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)).continuous).subtype_mk _

@[simp]
theorem coe_regLocusSliceInterFootprint_apply {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y)
    (y : Y ↓∩ 𝒜.regLocusSlice h) :
    (𝒜.regLocusSliceInterFootprint h hY y : 𝒜.regLocus I) =
      𝒜.regLocusSliceFootprint h
        (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h) y) :=
  (rfl)

/-- The value in `T I` of the footprint map `Y ↓∩ C_IJ → Y'` at `y` is `ψ_IJ` of the point `y`
of `X_J`. -/
theorem coe_coe_regLocusSliceInterFootprint_apply {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y)
    (y : Y ↓∩ 𝒜.regLocusSlice h) :
    ((𝒜.regLocusSliceInterFootprint h hY y : 𝒜.regLocus I) : T I) =
      𝒜.footprintMap h ⟨((y : Y) : 𝒜.regLocus J), (𝒜.mem_regLocusSlice.1 y.property).fst⟩ :=
  (rfl)

/-- The footprint map `ψ_IJ : C_IJ → X_I^reg` after the inclusion `Y ↓∩ C_IJ → C_IJ` is the
footprint map `Y ↓∩ C_IJ → Y'` after the inclusion `Y' → X_I^reg`, as a commutative square of
`TopCat`. -/
theorem ofHom_preimageValInclusion_comp_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    TopCat.ofHom (ContinuousMap.preimageValInclusion Y (𝒜.regLocusSlice h)) ≫
        TopCat.ofHom (𝒜.regLocusSliceFootprint h) =
      TopCat.ofHom (𝒜.regLocusSliceInterFootprint h hY) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Y') := by
  ext x
  exact (congrArg Subtype.val (𝒜.coe_regLocusSliceInterFootprint_apply h hY x)).symm

/-- **The footprint maps of the slice commute with maps of the sets.** Let `Y₁`, `Y₂` be sets of
`X_J^reg` and `Y₁'`, `Y₂'` sets of `X_I^reg` on which the footprint maps `Yᵢ ↓∩ C_IJ → Yᵢ'` are
defined, `u : Y₁ → Y₂` and `u' : Y₁' → Y₂'` maps over the identities of the regular loci, and
`v : Y₁ ↓∩ C_IJ → Y₂ ↓∩ C_IJ` a map with `v ≫ ι₂ = ι₁ ≫ u` for the inclusions `ιᵢ` into `Yᵢ`.
Then `v` and `u'` commute with the footprint maps, as a square of `TopCat`. -/
theorem comp_ofHom_regLocusSliceInterFootprint {I J : Finset A} (h : I ⊆ J)
    {Y₁ Y₂ : Set (𝒜.regLocus J)} {Y₁' Y₂' : Set (𝒜.regLocus I)}
    (hY₁ : ∀ y : 𝒜.regLocusSlice h,
      𝒜.regLocusSliceFootprint h y ∈ Y₁' ↔ (y : 𝒜.regLocus J) ∈ Y₁)
    (hY₂ : ∀ y : 𝒜.regLocusSlice h,
      𝒜.regLocusSliceFootprint h y ∈ Y₂' ↔ (y : 𝒜.regLocus J) ∈ Y₂)
    {u : TopCat.of Y₁ ⟶ TopCat.of Y₂} {u' : TopCat.of Y₁' ⟶ TopCat.of Y₂'}
    {v : TopCat.of (Y₁ ↓∩ 𝒜.regLocusSlice h) ⟶ TopCat.of (Y₂ ↓∩ 𝒜.regLocusSlice h)}
    (hu : u ≫ TopCat.ofHom (ContinuousMap.subtypeVal Y₂) =
      TopCat.ofHom (ContinuousMap.subtypeVal Y₁))
    (hu' : u' ≫ TopCat.ofHom (ContinuousMap.subtypeVal Y₂') =
      TopCat.ofHom (ContinuousMap.subtypeVal Y₁'))
    (sqW : v ≫ TopCat.ofHom (ContinuousMap.subtypeVal (Y₂ ↓∩ 𝒜.regLocusSlice h)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (Y₁ ↓∩ 𝒜.regLocusSlice h)) ≫ u) :
    v ≫ TopCat.ofHom (𝒜.regLocusSliceInterFootprint h hY₂) =
      TopCat.ofHom (𝒜.regLocusSliceInterFootprint h hY₁) ≫ u' := by
  ext y : 1
  refine Subtype.ext ?_
  -- the inclusion of `Y₂'` after `u'` is that of `Y₁'` (`hu'`)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom hu' _).symm
  refine congrArg (𝒜.regLocusSliceFootprint h) (Subtype.ext ?_)
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom sqW y)).trans
    (ConcreteCategory.congr_hom hu _)

/-- **The footprint map of the slice in a set is a local homeomorphism.** For `I ⊆ J` and sets
`Y` of `X_J^reg` and `Y'` of `X_I^reg` such that a point of `C_IJ` lies in `Y` exactly when `ψ_IJ`
sends it into `Y'`, the footprint map `Y ↓∩ C_IJ → Y'` is a local homeomorphism: it is the
restriction of the local homeomorphism `ψ_IJ` to the whole preimage of `Y'`. -/
theorem isLocalHomeomorph_regLocusSliceInterFootprint {I J : Finset A} (h : I ⊆ J)
    {Y : Set (𝒜.regLocus J)} {Y' : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice h, 𝒜.regLocusSliceFootprint h y ∈ Y' ↔ (y : 𝒜.regLocus J) ∈ Y) :
    IsLocalHomeomorph (𝒜.regLocusSliceInterFootprint h hY) := by
  refine (𝒜.isLocalHomeomorph_regLocusSliceFootprint h).of_isEmbedding_of_range_eq
    (ContinuousMap.isEmbedding_preimageValInclusion _ _) IsEmbedding.subtypeVal rfl ?_
  ext y
  rw [Subtype.range_coe, mem_preimage, hY]
  refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hy⟩, y.property⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact z.val.property

/-- On the part `Y ↓∩ C_II` of the slice of `X_I^reg` over itself in a set `Y` of `X_I^reg`, the
footprint map into `Y` is the inclusion of `Y ↓∩ C_II` into `Y`, since `ψ_II` is the identity
(`footprintMap_self`). -/
theorem regLocusSliceInterFootprint_self (I : Finset A) {Y : Set (𝒜.regLocus I)}
    (hY : ∀ y : 𝒜.regLocusSlice (subset_refl I),
      𝒜.regLocusSliceFootprint (subset_refl I) y ∈ Y ↔ (y : 𝒜.regLocus I) ∈ Y) :
    𝒜.regLocusSliceInterFootprint (subset_refl I) hY =
      ContinuousMap.subtypeVal (Y ↓∩ 𝒜.regLocusSlice (subset_refl I)) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (Subtype.ext (𝒜.footprintMap_self I _))

end SliceInter

end TauCeti.ImplicitAtlasWithBoundary

end

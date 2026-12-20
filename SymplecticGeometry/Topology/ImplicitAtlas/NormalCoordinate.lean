/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart

/-!
# The Kuranishi maps of an implicit atlas are normal coordinates of the slices `Z_IJ`

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) whose
thickenings live in a universe `Type w`, and let `I ⊆ J`. The slice `Z_IJ = s_(J ∖ I)⁻¹(0)` of
the thickening `X_J`, over the regular locus `X_I^reg`, is the set
`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice` of points `y` of `X_J^reg` at which
`s_(J ∖ I)` vanishes and whose footprint `ψ_IJ(y)` lies in `X_I^reg`.

With the charts `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` on `X_J^reg` and
`X_I^reg`, the map `s_(J ∖ I) : X_J^reg → E_(J ∖ I)` is a normal coordinate of this slice in the
sense of `SymplecticGeometry.IsNormalCoordinate`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). Its normal slice charts
(`TauCeti.ImplicitAtlasWithBoundary.exists_isNormalSliceChart_regLocusSlice`) are the local
product charts of the atlas (`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph`),
cut down to an open part of `X_J^reg` over which the footprints of `Z_IJ` are regular
(`TauCeti.ImplicitAtlas.Core.exists_isOpen_forall_footprintMap_mem_regLocus`), with their two
factors swapped, and with their first factor, in `ℝⁿ` or in `EuclideanHalfSpace (n + 1)`, read in
the model `SymplecticGeometry.HalfSpaceOrSelf n` of `X_I^reg` as the charts of
`regLocusChartedSpace` read it: through an open embedding of `ℝⁿ` into the interior of the range
of the model (`SymplecticGeometry.exists_isOpenEmbedding_halfSpaceOrSelf`), or through
`SymplecticGeometry.euclideanHalfSpaceHomeomorphHalfSpaceOrSelf`. This puts the charts of both
kinds on the one model that `SymplecticGeometry.IsNormalSliceChart` asks for. The boundary
condition of a normal slice chart is about the manifold interior of `X_J^reg`, which is the
complement of the boundary `∂X_J` of the atlas
(`TauCeti.ImplicitAtlasWithBoundary.interior_regLocus`); the product chart cuts `∂X_J` out by its
first factor.

So `SymplecticGeometry.IsNormalCoordinate.chartedSpace` puts charts on the slice, on the model
of `X_I^reg`, for which the manifold boundary of the slice is the trace of that of `X_J^reg`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and 4.1.3.
-/

public section

open Set Topology TopologicalSpace SymplecticGeometry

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

theorem mem_regLocusSlice {I J : Finset A} {h : I ⊆ J} {y : 𝒜.regLocus J} :
    y ∈ 𝒜.regLocusSlice h ↔ ∃ hy : (y : T J) ∈ kuranishiZeroSet 𝒜.kuranishi I J,
      𝒜.footprintMap h ⟨y, hy⟩ ∈ 𝒜.regLocus I :=
  Iff.rfl

/-- A product chart `e : X_J → M × E_(J ∖ I)` of the atlas, whose second factor is `s_(J ∖ I)`,
cut down to an open set `W` over which the footprints of `Z_IJ` are regular and to `X_J^reg`,
with its factors swapped and its first factor read in the model of `X_I^reg` through an open
embedding `Φ`, is a normal slice chart of the slice `Z_IJ` over `X_I^reg`, provided that on the
source of `e` a point lies off the boundary `∂X_J` exactly when `Φ` sends its first coordinate
into the interior of the range of the model. -/
private theorem isNormalSliceChart_of_product {I J : Finset A} (h : I ⊆ J) {M : Type*}
    [TopologicalSpace M] [Nonempty M] {n : ℕ} {Φ : M → HalfSpaceOrSelf.{w} n}
    (hΦ : IsOpenEmbedding Φ)
    (e : OpenPartialHomeomorph (T J) (M × ((α : ↥(J \ I)) → E α))) {W : Set (T J)}
    (hW : IsOpen W) (hWreg : ∀ y : kuranishiZeroSet 𝒜.kuranishi I J, y.val ∈ W →
      𝒜.footprintMap h y ∈ 𝒜.regLocus I)
    (hsnd : ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒜.kuranishi I J y)
    (hbd : ∀ y ∈ e.source, (y ∉ 𝒜.boundary J ↔ modelWithCornersHalfSpaceOrSelf _ (Φ (e y).1) ∈
      interior (range (modelWithCornersHalfSpaceOrSelf n))))
    (hU : Nonempty (⟨_, 𝒜.isOpen_regLocus J⟩ : Opens (T J))) :
    letI := 𝒜.regLocusChartedSpace J
    IsNormalSliceChart (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf n)
      (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) (𝒜.regLocusSlice h)
      (((e.restrOpen W hW).subtypeRestr hU).trans
        ((Homeomorph.prodComm _ _).toOpenPartialHomeomorph.trans
          ((OpenPartialHomeomorph.refl _).prod (hΦ.toOpenPartialHomeomorph Φ)))) := by
  let := 𝒜.regLocusChartedSpace J
  set c := ((e.restrOpen W hW).subtypeRestr hU).trans
    ((Homeomorph.prodComm _ _).toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl ((α : ↥(J \ I)) → E α)).prod (hΦ.toOpenPartialHomeomorph Φ)))
  have hsrc : ∀ y, y ∈ c.source ↔ (y : T J) ∈ e.source ∧ (y : T J) ∈ W := fun y ↦ by
    simp [c, OpenPartialHomeomorph.subtypeRestr_source]
  have happ : ∀ y, c y = ((e y).2, Φ (e y).1) := fun y ↦ by
    simp [c, OpenPartialHomeomorph.subtypeRestr_coe]
  refine ⟨fun y hy ↦ ?_, TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [happ]
    exact hsnd _ ((hsrc y).1 hy).1
  · obtain ⟨hye, hyW⟩ := (hsrc y).1 hy
    simp only [happ, mem_prod, mem_singleton_iff, mem_univ, and_true, hsnd _ hye,
      kuranishiSdiff_eq_zero_iff, mem_regLocusSlice]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hWreg ⟨_, hz⟩ hyW⟩⟩
  · rw [interior_regLocus, mem_ofPred_eq, happ]
    exact hbd _ ((hsrc y).1 hy).1

/-- **Normal slice charts of `Z_IJ`.** For `I ⊆ J`, each point `x` of the slice `Z_IJ` of
`X_J^reg` over `X_I^reg` lies in the source of a normal slice chart of the slice for the normal
coordinate `s_(J ∖ I)`, with values in `E_(J ∖ I) × HalfSpaceOrSelf (regLocusDim I)`, for the
charts `regLocusChartedSpace` of `X_J^reg`. It is the local product chart of the atlas at `x`
(`exists_openPartialHomeomorph`), restricted to an open part of `X_J^reg`, with its factors
swapped and its first factor read in the model of `X_I^reg`. -/
theorem exists_isNormalSliceChart_regLocusSlice {I J : Finset A} (h : I ⊆ J) (x : 𝒜.regLocus J)
    (hx : x ∈ 𝒜.regLocusSlice h) :
    letI := 𝒜.regLocusChartedSpace J
    ∃ e : OpenPartialHomeomorph (𝒜.regLocus J)
        (((α : ↥(J \ I)) → E α) × HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)),
      x ∈ e.source ∧ IsNormalSliceChart (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) (𝒜.regLocusSlice h) e := by
  obtain ⟨hz, hreg⟩ := hx
  obtain ⟨W, hWo, hxW, hW⟩ := 𝒜.exists_isOpen_forall_footprintMap_mem_regLocus h ⟨x, hz⟩ hreg
  have hWreg (y : kuranishiZeroSet 𝒜.kuranishi I J) (hy : y.val ∈ W) :
      𝒜.footprintMap h y ∈ 𝒜.regLocus I :=
    hW (subset_refl I) h y hy
  have hU : Nonempty (⟨_, 𝒜.isOpen_regLocus J⟩ : Opens (T J)) := ⟨x⟩
  rcases 𝒜.exists_openPartialHomeomorph h ⟨x, hz⟩ hreg with
    ⟨n, hn, e, hxe, hdisj, hsnd⟩ | ⟨n, hn, e, hxe, hbd, hsnd⟩
  · obtain ⟨j, hj, hjpos⟩ := exists_isOpenEmbedding_halfSpaceOrSelf.{w} n
    have hN : 𝒜.regLocusDim I = n := by rw [regLocusDim_def]; omega
    rw [hN]
    refine ⟨_, ?_, 𝒜.isNormalSliceChart_of_product h hj e hWo hWreg hsnd (fun y hy ↦ ?_) hU⟩
    · simpa [OpenPartialHomeomorph.subtypeRestr_source] using ⟨hxe, hxW⟩
    · rw [modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff]
      exact iff_of_true (disjoint_left.1 hdisj hy) (hjpos _)
  · have hN : 𝒜.regLocusDim I = n + 1 := by rw [regLocusDim_def]; omega
    rw [hN]
    refine ⟨_, ?_, 𝒜.isNormalSliceChart_of_product h
      (euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} n).isOpenEmbedding e hWo hWreg hsnd
      (fun y hy ↦ ?_) hU⟩
    · simpa [OpenPartialHomeomorph.subtypeRestr_source] using ⟨hxe, hxW⟩
    · have hpos := (e y).1.property
      rw [modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff, hbd y hy]
      simp only [halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply,
        coe_euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_apply, Nat.add_one_ne_zero, false_or]
      exact ⟨fun h' ↦ lt_of_le_of_ne hpos (Ne.symm h'), fun h' ↦ h'.ne'⟩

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
  exact isNormalCoordinate_iff.2 fun x hx ↦ 𝒜.exists_isNormalSliceChart_regLocusSlice h x hx

end TauCeti.ImplicitAtlasWithBoundary

end

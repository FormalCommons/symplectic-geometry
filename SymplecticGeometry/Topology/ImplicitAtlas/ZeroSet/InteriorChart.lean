/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Chart
import SymplecticGeometry.Analysis.Calculus.ImplicitFunction.ZeroSet
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.BoundaryChart
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The charts of the atlas of a section in the interior

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector bundle with
finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a point `x = (b, v)`
of `Z_IJ` over an interior point of `B` whose footprint is a regular point of `X_I`, this file
builds a chart of the thickening `X_J` near `x` with values in `ℝ^n × E_(J \ I)`,
`n = (d + 1) - dim F + dim E_I`, whose source misses `∂X_J` and whose second component is the
extra obstruction. This is the first alternative of the local product model
`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph` for the atlas of `s`.

## Main results

* `SectionThickeningIndex.exists_openPartialHomeomorph_of_mem_interior`: the chart at a point
  over the interior of `B`.

In the extended chart `φ` of `B` at `b` and the trivialization of `V` at `b`, the thickening `X_J`
near `x` is an open subset of the zero set of
`f_J = SectionThickeningIndex.thickenedSectionInChart s J b` in the half-space
(`SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`). Since `φ b` lies in the
open half-space `{y | 0 < y₀}` (`TauCeti.extChartAt_self_apply_pos`), the map `f_J` is `C¹`
near `(φ b, v)` (`SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart`), and its
derivative together with the projection `(y, v) ↦ v_(J \ I)` is onto
(`SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_regLocus`). Inside the open
half-space, the zero set of `f_J` in the half-space is the whole zero set of `f_J`, so the
implicit function chart `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_of_inter_eq`
gives a chart of it near `(φ b, v)`, which `OpenPartialHomeomorph.liftOpenEmbedding` carries back
to `X_J` along the inverse of `SectionThickeningIndex.thickeningChart`. That chart adapts the
proof of Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`,
the same statement for a map on an open subset of a vector space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {s : (b : B) → V b}
  {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
  [DecidableEq (SectionThickeningIndex (𝓡∂ (d + 1)) F V)]

/-- **The charts of the atlas of a section in the interior.** Let `F` be finite-dimensional,
`I ⊆ J`, and let `x = (b, v)` be a point of `Z_IJ` whose footprint is a regular point of `X_I`,
with `b` an interior point of `B` and `s` `C¹` at `b`. Then, for some `n` with
`n = (d + 1) - dim F + dim E_I`, there is an open partial homeomorphism from `X_J` to
`ℝ^n × E_(J \ I)` whose source contains `x` and is disjoint from `∂X_J`, and whose second
component is the extra obstruction `s_(J \ I)` on its source. -/
theorem exists_openPartialHomeomorph_of_mem_interior [VectorBundle ℝ F V]
    [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) (hx : footprintMap s h x ∈ regLocus s I)
    (hs : ContMDiffAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b' ↦ TotalSpace.mk' F b' (s b')) x.val.val.1)
    (hb : x.val.val.1 ∈ (𝓡∂ (d + 1)).interior B) :
    ∃ n : ℕ, (n : ℤ) =
        ((d + 1 : ℕ) : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickening s J)
          (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → Obstruction α.val)),
        x.val ∈ e.source ∧ Disjoint e.source (boundary s J) ∧
          ∀ y ∈ e.source, (e y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  set b := x.val.val.1
  set φ := extChartAt (𝓡∂ (d + 1)) b
  set p₀ : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val) := (φ b, x.val.val.2)
  set P := TauCeti.ImplicitAtlas.ThickeningData.sdiffL
    (V := EuclideanSpace ℝ (Fin (d + 1))) (E := fun α ↦ Obstruction α) I J
  have hbJ := (mem_thickening.1 x.val.property).1
  have hsd := hs.mdifferentiableAt one_ne_zero
  obtain ⟨U, hU, hfU⟩ := exists_contDiffOn_thickenedSectionInChart hbJ hs x.val.val.2
  have hD := hasFDerivWithinAt_thickenedSectionInChart hbJ hsd x.val.val.2
  set D : (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ] F :=
    mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val))
      (fun q ↦ (trivializationAt F V b ⟨q.1, thickenedSection s J q⟩).2) (b, x.val.val.2)
  have hsurj : Surjective (D.prod P) :=
    (surjective_prod_sdiffL_of_footprintMap_mem_regLocus h x hx hsd hD).1
  -- `φ b` lies in the open half-space `W`, so near `p₀` the half-space is everything.
  set W : Set (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) :=
    {p | 0 < p.1 0}
  have hpos : p₀ ∈ W := TauCeti.extChartAt_self_apply_pos hb
  have hW : IsOpen W :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
  have hH : {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
      (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))) p} ∈ 𝓝 p₀ :=
    Filter.mem_of_superset (hW.mem_nhds hpos) fun p hp ↦ by simpa using le_of_lt hp
  have hfD : HasStrictFDerivAt (thickenedSectionInChart s J b) D p₀ :=
    (hfU.contDiffAt (Filter.inter_mem hU hH)).hasStrictFDerivAt (hD.hasFDerivAt hH)
      one_ne_zero
  have hsub := thickeningInChart_subset_zeroSet_halfSpace (s := s) (J := J) b
  have hxsrc : x.val ∈ thickeningChartSource s J b :=
    mem_thickeningChartSource.2 ⟨mem_extChartAt_source b, mem_baseSet_trivializationAt F V b⟩
  have hp₀ : p₀ ∈ thickeningInChart s J b := mapsTo_thickeningChartSource b hxsrc
  -- Inside `W`, the zero set of `f_J` in the half-space is the whole zero set of `f_J`.
  have hHW : {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
      (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))) p ∧
        thickenedSectionInChart s J b p = 0} ∩ W =
      {p | thickenedSectionInChart s J b p = 0} ∩ W := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨by simpa using le_of_lt h.2, h.1⟩, h.2⟩⟩
  -- `e₀` is the chart of the zero set of `f_J` in the half-space near `p₀`.
  obtain ⟨n, hdim, e₀, hx₀, he₀W, hPe⟩ :=
    HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_of_inter_eq hW hHW ⟨p₀, hsub hp₀⟩
      hpos hfD P.hasStrictFDerivAt hsurj
  have : Nonempty (thickeningInChart s J b) := ⟨⟨_, hp₀⟩⟩
  -- `j` is the inclusion of the thickening in a chart into the zero set of `f_J` in the
  -- half-space; the chart `j ≫ e₀` lifts to `X_J` by the inverse of `thickeningChart`.
  set j := (isOpenEmbedding_inclusion_thickeningInChart s J b).toOpenPartialHomeomorph _
  set e := (j.trans e₀).liftOpenEmbedding (isOpenEmbedding_thickeningChart_symm s J b)
  have hj : ∀ q, (j q : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) = q :=
    fun q ↦ (congrArg Subtype.val (congrFun
      ((isOpenEmbedding_inclusion_thickeningInChart s J b).toOpenPartialHomeomorph_apply _)
        q)).trans (coe_inclusion _ _)
  have he : ∀ q, e ((thickeningChart s J b).symm q : thickening s J) = e₀ (j q) := fun q ↦ by
    rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, OpenPartialHomeomorph.coe_trans,
      comp_apply]
  refine ⟨n, ?_, e, ?_, ?_, ?_⟩
  · -- The dimension count: `hdim` says that `n + dim F + dim E_(J \ I) = (d + 1) + dim E_J`.
    have hJ := finrank_pi_sdiff_add_sum (R := ℝ) (M := fun α ↦ Obstruction α) h
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_pi_fintype (R := ℝ) (ι := J),
      Finset.sum_coe_sort J fun α ↦ finrank ℝ (Obstruction α)] at hdim
    rw [← Nat.cast_sum]
    omega
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    refine ⟨thickeningChart s J b ⟨x.val, hxsrc⟩, ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_preimage, OpenPartialHomeomorph.symm_symm]
      convert hx₀ using 1
      exact Subtype.ext ((hj _).trans (coe_thickeningChart_apply b _))
    · exact congrArg Subtype.val (Homeomorph.symm_apply_apply _ _)
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hbd
    have hq0 : (q : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) ∈ W :=
      hj q ▸ he₀W _ hq.2
    rw [mem_boundary, coe_coe_thickeningChart_symm_apply,
      TauCeti.extChartAt_symm_mem_boundary_iff (mem_thickeningInChart.1 q.property).1] at hbd
    exact (ne_of_gt hq0) hbd
  · rintro _ ⟨q, -, rfl⟩
    dsimp only
    rw [he, hPe, hj]
    funext α
    simp [P, TauCeti.kuranishiSdiff_apply, kuranishi_apply]

end SectionThickeningIndex

end SymplecticGeometry

end

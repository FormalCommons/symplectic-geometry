/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality
import SymplecticGeometry.Analysis.Calculus.ImplicitFunction.HalfSpace
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The charts of the atlas of a section at the boundary

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector bundle with
finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a point `x = (b, v)`
of `Z_IJ` over the boundary of `B` whose footprint is a regular point of `X_I`, this file builds a
chart of the thickening `X_J` near `x` with values in `EuclideanHalfSpace (n + 1) × E_(J \ I)`,
`n + 1 = (d + 1) - dim F + dim E_I`, in which `∂X_J` is the hyperplane `x₀ = 0` and whose second
component is the extra obstruction. This is the second alternative of the local product model
`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph` for the atlas of `s`.

## Main results

* `SectionThickeningIndex.thickeningInChart_subset_zeroSet_halfSpace`: in the extended chart
  `φ` of `B` at `b₀` and the trivialization of `V` at `b₀`, the thickening in a chart lies in the
  zero set of `f_J = SectionThickeningIndex.thickenedSectionInChart s J b₀` in the half-space
  `{(y, v) | 0 ≤ y₀}`.
* `SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`: it is an open subset of
  that zero set.
* `SectionThickeningIndex.exists_openPartialHomeomorph_halfSpace_of_mem_boundary`: the chart at
  a point over the boundary.

The chart is the implicit function theorem on a half-space,
`ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace`, applied to `f_J` and the projection
`(y, v) ↦ v_(J \ I)`, whose hypotheses are
`SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart` and
`SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_regLocus`, carried back to
`X_J` by `SectionThickeningIndex.thickeningChart`. The computation of the dimension follows
Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, the
interior case for a map on an open subset of a vector space.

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

/-- The thickening in a chart lies in the zero set of `f_J` in the half-space `{(y, v) | 0 ≤ y₀}`,
since the target of an extended chart of `B` lies in the range `{y | 0 ≤ y₀}` of `𝓡∂ (d + 1)`. -/
theorem thickeningInChart_subset_zeroSet_halfSpace (b₀ : B) :
    thickeningInChart s J b₀ ⊆
      {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
          (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))) p ∧
        thickenedSectionInChart s J b₀ p = 0} := by
  intro p hp
  obtain ⟨hp1, -, -, hp0⟩ := mem_thickeningInChart.1 hp
  have h := extChartAt_target_subset_range (I := 𝓡∂ (d + 1)) b₀ hp1
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  exact ⟨by simpa using h, hp0⟩

variable (s J) in
/-- The thickening in a chart is an open subset of the zero set of `f_J` in the half-space
`{(y, v) | 0 ≤ y₀}`: on that zero set it is cut out by the open conditions `y ∈ φ.target` and
`φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ J) U_α`. -/
theorem isOpenEmbedding_inclusion_thickeningInChart (b₀ : B) :
    IsOpenEmbedding
      (inclusion (thickeningInChart_subset_zeroSet_halfSpace (s := s) (J := J) b₀)) := by
  set W : Set B := (trivializationAt F V b₀).baseSet ∩ {b | ∀ α : J, b ∈ α.val.domain}
  have hW : IsOpen W := (trivializationAt F V b₀).open_baseSet.inter <| by
    convert isOpen_iInter_of_finite fun α : J ↦ α.val.isOpen_domain using 1
    ext
    simp
  have hO := (chartAt (EuclideanHalfSpace (d + 1)) b₀).isOpen_inter_preimage_symm hW
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  convert hO.preimage ((𝓡∂ (d + 1)).continuous_symm.comp
    (continuous_fst.comp continuous_subtypeVal)) using 1
  ext ⟨p, hp0, hpf⟩
  have hp : p.1 ∈ range (𝓡∂ (d + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using hp0
  simp only [mem_ofPred_eq, mem_thickeningInChart, mem_preimage, comp_apply, mem_inter_iff, W,
    extChartAt_target, extChartAt_coe_symm, mem_preimage, hp, and_true]
  tauto

variable [DecidableEq (SectionThickeningIndex (𝓡∂ (d + 1)) F V)]

/-- The dimension count of the boundary chart: if `(n + 1) + dim F + dim E_(J \ I)` is the
dimension of `ℝ^{d+1} × E_J`, then `n + 1 = (d + 1) - dim F + dim E_I`. -/
private theorem natCast_add_one_eq {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
    (h : I ⊆ J) {n : ℕ}
    (hn : n + 1 + finrank ℝ F + finrank ℝ ((α : ↥(J \ I)) → Obstruction α.val) =
      finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val))) :
    (n + 1 : ℤ) =
      ((d + 1 : ℕ) : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) := by
  simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_pi_fintype,
    Finset.sum_coe_sort J (fun α ↦ α.rank),
    Finset.sum_coe_sort (J \ I) (fun α ↦ α.rank)] at hn ⊢
  have hsdiff := Finset.sum_sdiff h (f := fun α ↦ α.rank)
  have hcast : ((∑ α ∈ I, α.rank : ℕ) : ℤ) = ∑ α ∈ I, (α.rank : ℤ) := Nat.cast_sum I _
  omega

/-- **The charts of the atlas of a section at the boundary.** Let `F` be finite-dimensional,
`I ⊆ J`, and let `x = (b, v)` be a point of `Z_IJ` whose footprint is a regular point of `X_I`,
with `b` in the boundary of `B` and `s` `C¹` at `b`. Then, for some `n` with
`n + 1 = (d + 1) - dim F + dim E_I`, there is an open partial homeomorphism from `X_J` to
`EuclideanHalfSpace (n + 1) × E_(J \ I)` whose source contains `x`, which sends a point of its
source to the hyperplane `x₀ = 0` exactly when the point lies in `∂X_J`, and whose second
component is the extra obstruction `s_(J \ I)` on its source. The chart rests on the condition over
`∂B` in `SectionThickeningIndex.regLocus`, transversality along the boundary. -/
theorem exists_openPartialHomeomorph_halfSpace_of_mem_boundary [VectorBundle ℝ F V]
    [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) (hx : footprintMap s h x ∈ regLocus s I)
    (hs : ContMDiffAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b' ↦ TotalSpace.mk' F b' (s b')) x.val.val.1)
    (hb : x.val.val.1 ∈ (𝓡∂ (d + 1)).boundary B) :
    ∃ n : ℕ, (n + 1 : ℤ) =
        ((d + 1 : ℕ) : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickening s J)
          (EuclideanHalfSpace (n + 1) × ((α : ↥(J \ I)) → Obstruction α.val)),
        x.val ∈ e.source ∧ (∀ y ∈ e.source, y ∈ boundary s J ↔ (e y).1.val 0 = 0) ∧
          ∀ y ∈ e.source, (e y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  set b := x.val.val.1
  set φ := extChartAt (𝓡∂ (d + 1)) b
  set ℓ := (EuclideanSpace.proj (0 : Fin (d + 1))).comp
    (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))
  set P := TauCeti.ImplicitAtlas.ThickeningData.sdiffL
    (V := EuclideanSpace ℝ (Fin (d + 1))) (E := fun α ↦ Obstruction α) I J
  have hbJ := (mem_thickening.1 x.val.property).1
  have hsd := hs.mdifferentiableAt one_ne_zero
  obtain ⟨U, hU, hfU⟩ := exists_contDiffOn_thickenedSectionInChart hbJ hs x.val.val.2
  have hD := hasFDerivWithinAt_thickenedSectionInChart hbJ hsd x.val.val.2
  have hsurj := (surjective_prod_sdiffL_of_footprintMap_mem_regLocus h x hx hsd hD).2 hb
  have hsub := thickeningInChart_subset_zeroSet_halfSpace (s := s) (J := J) b
  have hxsrc : x.val ∈ thickeningChartSource s J b :=
    mem_thickeningChartSource.2 ⟨mem_extChartAt_source b, mem_baseSet_trivializationAt F V b⟩
  have hp₀ := mapsTo_thickeningChartSource b hxsrc
  have hℓ : ℓ ≠ 0 := fun h0 ↦ by
    simpa [ℓ] using congrArg (· ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1))),
      (0 : (α : J) → Obstruction α.val))) h0
  obtain ⟨n, hdim, e₀, hx₀, -, hℓe, hPe⟩ :=
    ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace ⟨_, hsub hp₀⟩ hfU
      P.contDiff.contDiffOn hU hD P.hasFDerivAt.hasFDerivWithinAt hℓ hsurj
  have : Nonempty (thickeningInChart s J b) := ⟨⟨_, hp₀⟩⟩
  -- `m` is the inverse of `thickeningChart`, an open embedding into `X_J`, and `j` the inclusion
  -- of the thickening in a chart into the zero set of `f_J` in the half-space.
  set m := (isOpenEmbedding_thickeningChart_symm s J b).toOpenPartialHomeomorph _
  set j := (isOpenEmbedding_inclusion_thickeningInChart s J b).toOpenPartialHomeomorph _
  have hmt : m.target = thickeningChartSource s J b := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, range_thickeningChart_symm]
  -- On `thickeningChartSource`, `m.symm` is `thickeningChart`.
  have hm : ∀ y (hy : y ∈ thickeningChartSource s J b),
      m.symm y = thickeningChart s J b ⟨y, hy⟩ := fun y hy ↦ by
    have hmy : m (thickeningChart s J b ⟨y, hy⟩) = y := by
      simp only [m, IsOpenEmbedding.toOpenPartialHomeomorph_apply, Homeomorph.symm_apply_apply]
    have hl := m.left_inv (x := thickeningChart s J b ⟨y, hy⟩) (by simp [m])
    rwa [hmy] at hl
  -- On `thickeningChartSource`, `j ∘ m.symm` is `(b', v) ↦ (φ b', v)`.
  have hjm : ∀ y (hy : y ∈ thickeningChartSource s J b), (m.symm.trans j) y =
      ⟨(φ y.val.1, y.val.2), hsub (mapsTo_thickeningChartSource b hy)⟩ := fun y hy ↦ by
    simp only [OpenPartialHomeomorph.coe_trans, comp_apply, hm y hy, j,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact Subtype.ext ((coe_inclusion _ _).trans (coe_thickeningChart_apply b ⟨y, hy⟩))
  set e := (m.symm.trans j).trans e₀
  have hes : e.source ⊆ thickeningChartSource s J b := fun y hy ↦ by
    rw [← hmt]
    exact hy.1.1
  have he : ∀ y (hy : y ∈ thickeningChartSource s J b),
      e y = e₀ ⟨(φ y.val.1, y.val.2), hsub (mapsTo_thickeningChartSource b hy)⟩ := fun y hy ↦ by
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hjm y hy]
  refine ⟨n, natCast_add_one_eq h hdim, e, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hjm _ hxsrc]
    refine ⟨⟨?_, by simp [j]⟩, hx₀⟩
    rw [m.symm_symm, hmt]
    exact hxsrc
  · have hy' := mem_thickeningChartSource.1 (hes hy)
    rw [he y (hes hy), hℓe, mem_boundary]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      PiLp.proj_apply]
    rw [← TauCeti.extChartAt_symm_mem_boundary_iff (φ.map_source hy'.1), φ.left_inv hy'.1]
  · have hy₀ := hy
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hjm y (hes hy)] at hy₀
    rw [he y (hes hy), hPe _ hy₀.2]
    funext α
    simp [P, TauCeti.kuranishiSdiff_apply, kuranishi_apply]

end SectionThickeningIndex

end SymplecticGeometry

end

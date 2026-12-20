/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Chart
import Mathlib.Analysis.Calculus.Implicit
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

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
near `x` is the zero set of `f_J = SectionThickeningIndex.thickenedSectionInChart s J b`. Since
`φ b` lies in the open half-space `{y | 0 < y₀}`, the map `f_J` is `C¹` near `(φ b, v)`
(`SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart`), and its derivative together
with the projection `(y, v) ↦ v_(J \ I)` is onto
(`SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_regLocus`). The implicit
function theorem `HasStrictFDerivAt.implicitToOpenPartialHomeomorph`, restricted to the zero set
by `OpenPartialHomeomorph.subtypeCoord`, then gives a chart of the thickening in a chart, which
`OpenPartialHomeomorph.liftOpenEmbedding` carries back to `X_J` along the inverse of
`SectionThickeningIndex.thickeningChart`. The construction of the chart and the count of
dimensions adapt the proof of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, the same statement
for a map on an open subset of a vector space.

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

/-- The dimension count of the interior chart: a continuous linear map from `ℝ^{d+1} × E_J` onto
`F × E_(J \ I)` has a kernel of dimension `(d + 1) - dim F + dim E_I`. -/
private theorem natCast_finrank_ker_eq [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (G : (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ]
      F × ((α : ↥(J \ I)) → Obstruction α.val)) (hG : Surjective G) :
    (finrank ℝ G.ker : ℤ) =
      ((d + 1 : ℕ) : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top] at hrn
  simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_pi_fintype,
    Finset.sum_coe_sort J (fun α ↦ α.rank),
    Finset.sum_coe_sort (J \ I) (fun α ↦ α.rank)] at hrn ⊢
  have hsdiff := Finset.sum_sdiff h (f := fun α ↦ α.rank)
  have hcast : ((∑ α ∈ I, α.rank : ℕ) : ℤ) = ∑ α ∈ I, (α.rank : ℤ) := Nat.cast_sum I _
  omega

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
  -- `φ b` lies in the open half-space, so near `p₀` the half-space is everything.
  have hpos : 0 < p₀.1 0 := by
    have := hb
    rwa [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.IsInteriorPoint,
      interior_range_modelWithCornersEuclideanHalfSpace] at this
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val) |
      0 < p.1 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
  have hH : {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
      (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))) p} ∈ 𝓝 p₀ :=
    Filter.mem_of_superset (hopen.mem_nhds hpos) fun p hp ↦ by simpa using le_of_lt hp
  have hfD : HasStrictFDerivAt (thickenedSectionInChart s J b) D p₀ :=
    (hfU.contDiffAt (Filter.inter_mem hU hH)).hasStrictFDerivAt (hD.hasFDerivAt hH)
      one_ne_zero
  have hG : HasStrictFDerivAt (fun q ↦ (thickenedSectionInChart s J b q, P q)) (D.prod P) p₀ :=
    hfD.prodMk P.hasStrictFDerivAt
  have hr : (D.prod P).range = ⊤ := LinearMap.range_eq_top.2 hsurj
  -- `W` is the open set of points `(y, v)` with `0 < y₀`, `y ∈ φ.target` and
  -- `φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ J) U_α`.
  set W₀ : Set B := (trivializationAt F V b).baseSet ∩ {b' | ∀ α : J, b' ∈ α.val.domain}
  have hW₀ : IsOpen W₀ := (trivializationAt F V b).open_baseSet.inter <| by
    convert isOpen_iInter_of_finite fun α : J ↦ α.val.isOpen_domain using 1
    ext
    simp
  set W : Set (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) :=
    {p | (𝓡∂ (d + 1)).symm p.1 ∈
      (chartAt (EuclideanHalfSpace (d + 1)) b).target ∩
        (chartAt (EuclideanHalfSpace (d + 1)) b).symm ⁻¹' W₀ ∧ 0 < p.1 0}
  have hW : IsOpen W :=
    (((chartAt (EuclideanHalfSpace (d + 1)) b).isOpen_inter_preimage_symm hW₀).preimage
      ((𝓡∂ (d + 1)).continuous_symm.comp continuous_fst)).inter hopen
  have hmemW : ∀ p, p ∈ W ↔ (p.1 ∈ φ.target ∧ φ.symm p.1 ∈ W₀) ∧ 0 < p.1 0 := fun p ↦ by
    refine and_congr_left fun hp ↦ ?_
    have hp' : p.1 ∈ range (𝓡∂ (d + 1)) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact le_of_lt hp
    simp only [φ, extChartAt_target, extChartAt_coe_symm, mem_inter_iff, mem_preimage, comp_apply,
      hp', and_true]
  have hp₀W : p₀ ∈ W := (hmemW p₀).2
    ⟨⟨mem_extChartAt_target b, by
      rw [extChartAt_to_inv]
      exact ⟨mem_baseSet_trivializationAt F V b, hbJ⟩⟩, hpos⟩
  have hxsrc : x.val ∈ thickeningChartSource s J b :=
    mem_thickeningChartSource.2 ⟨mem_extChartAt_source b, mem_baseSet_trivializationAt F V b⟩
  have hp₀ : p₀ ∈ thickeningInChart s J b := mapsTo_thickeningChartSource b hxsrc
  -- The straightening of `q ↦ (f_J q, P q)` near `p₀`, restricted to `W`.
  set ψ := (hG.implicitToOpenPartialHomeomorph _ (D.prod P) hr).restrOpen W hW
  have hψ : ∀ q, (ψ q).1 = (thickenedSectionInChart s J b q, P q) := fun q ↦
    hG.implicitToOpenPartialHomeomorph_fst hr q
  have hψW : ∀ {q}, q ∈ ψ.source → q ∈ W := fun hq ↦ by
    rw [OpenPartialHomeomorph.restrOpen_source] at hq
    exact hq.2
  set n := finrank ℝ (D.prod P).ker
  let κ : (D.prod P).ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hleft : LeftInvOn
      (fun q : (F × ((α : ↥(J \ I)) → Obstruction α.val)) × (D.prod P).ker ↦ (κ q.2, q.1.2))
      (fun z ↦ ((0, z.2), κ.symm z.1)) ((fun z ↦ ((0, z.2), κ.symm z.1)) ⁻¹' ψ.target) :=
    fun z _ ↦ Prod.ext (κ.apply_symm_apply _) rfl
  set e₀ := ψ.subtypeCoord (thickeningInChart s J b) ⟨⟨p₀, hp₀⟩⟩
    (fun z ↦ ((0, z.2), κ.symm z.1)) (fun q ↦ (κ q.2, q.1.2)) (fun {z} hz ↦ by
      have hm := hψW (ψ.map_target hz)
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hmemW _).1 hm
      refine mem_thickeningInChart.2 ⟨h1, h2, h3, ?_⟩
      have := hψ (ψ.symm ((0, z.2), κ.symm z.1))
      rw [ψ.right_inv hz] at this
      exact (congrArg Prod.fst this).symm)
      (fun {q} _ hqs ↦ by
        refine Prod.ext (Prod.ext ?_ rfl) (κ.symm_apply_apply _)
        rw [hψ]
        exact (mem_thickeningInChart.1 hqs).2.2.2.symm)
      hleft (by fun_prop) (Continuous.continuousOn (by fun_prop))
  have : Nonempty (thickeningInChart s J b) := ⟨⟨_, hp₀⟩⟩
  set e := e₀.liftOpenEmbedding (isOpenEmbedding_thickeningChart_symm s J b)
  have he : ∀ q, e ((thickeningChart s J b).symm q : thickening s J) = e₀ q := fun q ↦
    OpenPartialHomeomorph.liftOpenEmbedding_apply _ _
  refine ⟨n, natCast_finrank_ker_eq h _ hsurj, e, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    refine ⟨thickeningChart s J b ⟨x.val, hxsrc⟩, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.subtypeCoord_source, mem_preimage, coe_thickeningChart_apply,
        OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hG.mem_implicitToOpenPartialHomeomorph_source hr, hp₀W⟩
    · exact congrArg Subtype.val (Homeomorph.symm_apply_apply _ _)
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hbd
    rw [OpenPartialHomeomorph.subtypeCoord_source, mem_preimage] at hq
    have hq0 := ((hmemW _).1 (hψW hq)).2
    rw [mem_boundary, coe_coe_thickeningChart_symm_apply,
      TauCeti.extChartAt_symm_mem_boundary_iff (mem_thickeningInChart.1 q.property).1] at hbd
    exact hq0.ne' hbd
  · rintro _ ⟨q, -, rfl⟩
    rw [he, OpenPartialHomeomorph.subtypeCoord_apply, hψ]
    funext α
    simp [P, TauCeti.kuranishiSdiff_apply, kuranishi_apply]

end SectionThickeningIndex

end SymplecticGeometry

end

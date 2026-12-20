/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus
import SymplecticGeometry.Analysis.Calculus.ImplicitFunction.ZeroSet
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Lift
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The charts of the atlas of a section over a boundaryless model

Let `B` be a manifold over a model `IB` on a finite-dimensional space `EB`, `V → B` a vector
bundle with finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a point
`x = (b, v)` of `Z_IJ` whose footprint is a transverse point of `X_I`, this file builds a chart of
the thickening `X_J` near `x` with values in `ℝ^n × E_(J \ I)`, `n = dim EB - dim F + dim E_I`,
whose second component is the extra obstruction, and whose source is read, in the extended chart
`φ` of `B` at `b`, inside a given open subset `W` of `range IB ×ˢ univ` around `(φ b, v)`. For a
boundaryless model, `W` may be everything, and the chart is the local product model
`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph` for the atlas of `s`. For the half-space,
`W` may be the open half-space, which gives the chart at a point over the interior
(`SectionThickeningIndex.exists_openPartialHomeomorph_of_mem_interior`).

## Main results

* `SectionThickeningIndex.exists_openPartialHomeomorph_of_isOpen_subset_range`: the chart at a
  point of `Z_IJ` with transverse footprint, read inside `W`.
* `SectionThickeningIndex.exists_openPartialHomeomorph_of_boundaryless`: the chart for a
  boundaryless model.

In the extended chart `φ` of `B` at `b` and the trivialization of `V` at `b`, the thickening `X_J`
near `x` is an open subset of the zero set of
`f_J = SectionThickeningIndex.thickenedSectionInChart s J b` in `range IB ×ˢ univ`
(`SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`), which agrees on `W` with
the whole zero set of `f_J`. Since `W` is a neighbourhood of `(φ b, v)` inside `range IB ×ˢ univ`,
`f_J` is `C¹` near `(φ b, v)` (`SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart`),
and its derivative together with the projection `(y, v) ↦ v_(J \ I)` is onto
(`SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus`). The
implicit function chart `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_of_inter_eq` then
gives a chart of that zero set near `(φ b, v)` with source in `W`, which
`SectionThickeningIndex.liftZeroSetChart` carries back to `X_J`. That chart adapts the proof of Tau
Ceti's `TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, the same
statement for a map on an open subset of a vector space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {s : (b : B) → V b}
  {J : Finset (SectionThickeningIndex IB F V)} [DecidableEq (SectionThickeningIndex IB F V)]

/-- **The charts of the atlas of a section, inside an open part of the model.** Let `EB` and `F`
be finite-dimensional, `I ⊆ J`, and let `x = (b, v)` be a point of `Z_IJ` whose footprint is a
transverse point of `X_I`, with `s` `C¹` at `b`. Let `φ` be the extended chart of `B` at `b`, and
`W` an open subset of `range IB ×ˢ univ` that contains `(φ b, v)`. Then, for some `n` with
`n = dim EB - dim F + dim E_I`, there is an open partial homeomorphism from `X_J` to
`ℝ^n × E_(J \ I)` whose source contains `x`, whose every point `y = (b', v')` has `b'` in the
source of `φ` and `(φ b', v') ∈ W`, and whose second component is the extra obstruction
`s_(J \ I)` on its source. -/
theorem exists_openPartialHomeomorph_of_isOpen_subset_range [FiniteDimensional ℝ EB]
    [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx : footprintMap s h x ∈ transverseLocus s I)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.val.1)
    {W : Set (EB × ((α : J) → Obstruction α.val))} (hW : IsOpen W)
    (hWR : W ⊆ range IB ×ˢ univ)
    (hxW : (extChartAt IB x.val.val.1 x.val.val.1, x.val.val.2) ∈ W) :
    ∃ n : ℕ, (n : ℤ) =
        (finrank ℝ EB : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickening s J)
          (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → Obstruction α.val)),
        x.val ∈ e.source ∧
          (∀ y ∈ e.source, y.val.1 ∈ (extChartAt IB x.val.val.1).source ∧
            (extChartAt IB x.val.val.1 y.val.1, y.val.2) ∈ W) ∧
          ∀ y ∈ e.source, (e y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  set b := x.val.val.1
  set p₀ : EB × ((α : J) → Obstruction α.val) := (extChartAt IB b b, x.val.val.2)
  set P := TauCeti.ImplicitAtlas.ThickeningData.sdiffL
    (V := EB) (E := fun α ↦ Obstruction α) I J
  have hbJ := (mem_thickening.1 x.val.property).1
  have hsd := hs.mdifferentiableAt one_ne_zero
  obtain ⟨U, hU, hfU⟩ := exists_contDiffOn_thickenedSectionInChart hbJ hs x.val.val.2
  have hD := hasFDerivWithinAt_thickenedSectionInChart hbJ hsd x.val.val.2
  have hsurj := surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus h x hx hsd hD
  -- `W` is a neighbourhood of `p₀` inside `range IB ×ˢ univ`, so `f_J` is strictly
  -- differentiable at `p₀`.
  have hR₀ : range IB ×ˢ (univ : Set ((α : J) → Obstruction α.val)) ∈ 𝓝 p₀ :=
    Filter.mem_of_superset (hW.mem_nhds hxW) hWR
  have hfD := (hfU.contDiffAt (Filter.inter_mem hU hR₀)).hasStrictFDerivAt (hD.hasFDerivAt hR₀)
    one_ne_zero
  have hsub := thickeningInChart_subset_zeroSetInChart (s := s) (J := J) b
  -- Inside `W`, the zero set of `f_J` in `range IB ×ˢ univ` is the whole zero set of `f_J`.
  have hZW : zeroSetInChart s J b ∩ W = {p | thickenedSectionInChart s J b p = 0} ∩ W := by
    ext p
    simp only [mem_inter_iff, mem_zeroSetInChart, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(hWR h.2).1, h.1⟩, h.2⟩⟩
  have hxsrc : x.val ∈ thickeningChartSource s J b :=
    mem_thickeningChartSource.2 ⟨mem_extChartAt_source b, mem_baseSet_trivializationAt F V b⟩
  have hp₀ : p₀ ∈ thickeningInChart s J b := mapsTo_thickeningChartSource b hxsrc
  obtain ⟨n, hdim, e₀, hx₀, he₀W, hPe⟩ :=
    HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_of_inter_eq hW hZW ⟨p₀, hsub hp₀⟩
      hxW hfD P.hasStrictFDerivAt hsurj
  have : Nonempty (thickeningInChart s J b) := ⟨⟨_, hp₀⟩⟩
  refine ⟨n, natCast_eq_finrank_sub_add_sum_of_add_finrank_pi_sdiff h hdim,
    liftZeroSetChart s J b hsub subset_rfl e₀,
    mem_liftZeroSetChart_source b hsub subset_rfl e₀ hxsrc hx₀, ?_,
    fun y hy ↦ snd_liftZeroSetChart_eq_kuranishiSdiff b hsub subset_rfl e₀ (fun q _ ↦ hPe q) hy⟩
  rw [liftZeroSetChart_source]
  rintro _ ⟨q, hq, rfl⟩
  have hq₁ := (mem_thickeningInChart.1 q.property).1
  rw [coe_coe_thickeningChart_symm_apply, (extChartAt IB b).right_inv hq₁]
  exact ⟨(extChartAt IB b).map_target hq₁, coe_inclusion hsub q ▸ he₀W _ hq⟩

/-- **The charts of the atlas of a section over a boundaryless model.** Let `IB` be boundaryless
on a finite-dimensional space `EB`, let `F` be finite-dimensional, `I ⊆ J`, and let `x = (b, v)`
be a point of `Z_IJ` whose footprint is a transverse point of `X_I`, with `s` `C¹` at `b`. Then,
for some `n` with `n = dim EB - dim F + dim E_I`, there is an open partial homeomorphism from `X_J`
to `ℝ^n × E_(J \ I)` whose source contains `x` and whose second component is the extra
obstruction `s_(J \ I)` on its source. -/
theorem exists_openPartialHomeomorph_of_boundaryless [IB.Boundaryless] [FiniteDimensional ℝ EB]
    [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
    {I : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx : footprintMap s h x ∈ transverseLocus s I)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.val.1) :
    ∃ n : ℕ, (n : ℤ) =
        (finrank ℝ EB : ℤ) - finrank ℝ F + ∑ α ∈ I, (finrank ℝ (Obstruction α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickening s J)
          (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → Obstruction α.val)),
        x.val ∈ e.source ∧
          ∀ y ∈ e.source, (e y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  obtain ⟨n, hdim, e, hxe, -, he⟩ := exists_openPartialHomeomorph_of_isOpen_subset_range h x hx hs
    isOpen_univ (by rw [IB.range_eq_univ, univ_prod_univ]) (mem_univ _)
  exact ⟨n, hdim, e, hxe, he⟩

end SectionThickeningIndex

end SymplecticGeometry

end

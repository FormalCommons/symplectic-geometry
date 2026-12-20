/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus
import SymplecticGeometry.Analysis.Calculus.ImplicitFunction.ZeroSet
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.HalfSpace
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The charts of the atlas of a section over a boundaryless model

Let `B` be a manifold over a boundaryless model `IB` on a finite-dimensional space `EB`, `V → B` a
vector bundle with finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a
point `x = (b, v)` of `Z_IJ` whose footprint is a transverse point of `X_I`, this file builds a
chart of the thickening `X_J` near `x` with values in `ℝ^n × E_(J \ I)`,
`n = dim EB - dim F + dim E_I`, whose second component is the extra obstruction. This is the
local product model `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph` for the atlas of `s`
over a boundaryless model.

## Main results

* `SectionThickeningIndex.exists_openPartialHomeomorph_of_boundaryless`: the chart at a point of
  `Z_IJ` with transverse footprint.

In the extended chart `φ` of `B` at `b` and the trivialization of `V` at `b`, the thickening `X_J`
near `x` is an open subset of the zero set of
`f_J = SectionThickeningIndex.thickenedSectionInChart s J b`
(`SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`), which is the whole zero
set of `f_J` since the range of `IB` is everything
(`SectionThickeningIndex.zeroSetInChart_eq_of_boundaryless`). For the same reason `f_J` is `C¹`
near `(φ b, v)` (`SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart`), and its
derivative together with the projection `(y, v) ↦ v_(J \ I)` is onto
(`SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus`). The
implicit function chart `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet` then gives a
chart of the zero set of `f_J` near `(φ b, v)`, which `SectionThickeningIndex.liftZeroSetChart`
carries back to `X_J`. That chart adapts the proof of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, the same statement
for a map on an open subset of a vector space; the half-space form at an interior point is
`SectionThickeningIndex.exists_openPartialHomeomorph_of_mem_interior`.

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
  set b := x.val.val.1
  set p₀ : EB × ((α : J) → Obstruction α.val) := (extChartAt IB b b, x.val.val.2)
  set P := TauCeti.ImplicitAtlas.ThickeningData.sdiffL
    (V := EB) (E := fun α ↦ Obstruction α) I J
  have hbJ := (mem_thickening.1 x.val.property).1
  have hsd := hs.mdifferentiableAt one_ne_zero
  have hR : range IB ×ˢ (univ : Set ((α : J) → Obstruction α.val)) = univ := by
    rw [IB.range_eq_univ, univ_prod_univ]
  obtain ⟨U, hU, hfU⟩ := exists_contDiffOn_thickenedSectionInChart hbJ hs x.val.val.2
  have hD := hasFDerivWithinAt_thickenedSectionInChart hbJ hsd x.val.val.2
  have hsurj := surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus h x hx hsd hD
  -- The range of `IB` is everything, so `U ∩ range IB ×ˢ univ` is a neighbourhood of `p₀`.
  have hR₀ : range IB ×ˢ (univ : Set ((α : J) → Obstruction α.val)) ∈ 𝓝 p₀ := by
    rw [hR]
    exact Filter.univ_mem
  have hfD := (hfU.contDiffAt (Filter.inter_mem hU hR₀)).hasStrictFDerivAt (hD.hasFDerivAt hR₀)
    one_ne_zero
  -- Over a boundaryless model, the zero set of `f_J` in `range IB ×ˢ univ` is its whole zero set.
  have hZ := zeroSetInChart_eq_of_boundaryless s J b
  have hT : thickeningInChart s J b ⊆ {p | thickenedSectionInChart s J b p = 0} :=
    hZ ▸ thickeningInChart_subset_zeroSetInChart b
  have hxsrc : x.val ∈ thickeningChartSource s J b :=
    mem_thickeningChartSource.2 ⟨mem_extChartAt_source b, mem_baseSet_trivializationAt F V b⟩
  have hp₀ : p₀ ∈ thickeningInChart s J b := mapsTo_thickeningChartSource b hxsrc
  obtain ⟨n, hdim, e₀, hx₀, -, hPe⟩ :=
    HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet isOpen_univ ⟨p₀, hT hp₀⟩
      (mem_univ _) hfD P.hasStrictFDerivAt hsurj
  have : Nonempty (thickeningInChart s J b) := ⟨⟨_, hp₀⟩⟩
  refine ⟨n, ?_, liftZeroSetChart s J b hT hZ.ge e₀,
    mem_liftZeroSetChart_source b hT hZ.ge e₀ hxsrc hx₀, ?_⟩
  · -- The dimension count: `hdim` says that `n + dim F + dim E_(J \ I) = dim EB + dim E_J`.
    have hJ := finrank_pi_sdiff_add_sum (R := ℝ) (M := fun α ↦ Obstruction α) h
    rw [finrank_prod, finrank_pi_fintype (R := ℝ) (ι := J),
      Finset.sum_coe_sort J fun α ↦ finrank ℝ (Obstruction α)] at hdim
    rw [← Nat.cast_sum]
    omega
  · rw [liftZeroSetChart_source]
    rintro _ ⟨q, -, rfl⟩
    dsimp only
    rw [liftZeroSetChart_thickeningChart_symm, hPe, coe_inclusion]
    funext α
    simp [P, TauCeti.kuranishiSdiff_apply, kuranishi_apply]

end SectionThickeningIndex

end SymplecticGeometry

end

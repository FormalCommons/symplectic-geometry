/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.OpenChart

/-!
# The charts of the atlas of a section over a boundaryless model

Let `B` be a manifold over a boundaryless model `IB` on a finite-dimensional space `EB`, `V → B` a
vector bundle with finite-dimensional model fibre `F`, and `s` a section of `V`. For `I ⊆ J` and a
point `x = (b, v)` of `Z_IJ` whose footprint is a transverse point of `X_I`, this file gives a
chart of the thickening `X_J` near `x` with values in `ℝ^n × E_(J \ I)`,
`n = dim EB - dim F + dim E_I`, whose second component is the extra obstruction. This is the
local product model `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph` for the atlas of `s`
over a boundaryless model.

## Main results

* `SectionThickeningIndex.exists_openPartialHomeomorph_of_boundaryless`: the chart at a point of
  `Z_IJ` with transverse footprint.

Since the range of `IB` is everything, this is the chart inside an open part of the model,
`SectionThickeningIndex.exists_openPartialHomeomorph_of_isOpen_subset_range`, for the whole of
`EB × E_J`.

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
  obtain ⟨n, hdim, e, hxe, -, he⟩ := exists_openPartialHomeomorph_of_isOpen_subset_range h x hx hs
    isOpen_univ (by rw [IB.range_eq_univ, univ_prod_univ]) (mem_univ _)
  exact ⟨n, hdim, e, hxe, he⟩

end SectionThickeningIndex

end SymplecticGeometry

end

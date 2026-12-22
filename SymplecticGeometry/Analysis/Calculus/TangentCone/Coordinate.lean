/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Pi.Coordinates

/-!
# Linear subspaces in the positive tangent cone at a coordinate corner

Let `T` be a finite set of coordinates of `ι → ℝ`, with `ι` finite. The vectors whose coordinates
in `T` vanish form the kernel `K` of the restriction `funLeft ℝ ℝ ((↑) : T → ι)`, of dimension
`card ι - #T` (Tau Ceti's `LinearMap.finrank_ker_funLeft_of_injective`).

If the coordinates in `T` are nonnegative on a set `s`, then every linear subspace of the
positive tangent cone of `s` at `0` lies in `K`, so has dimension at most `card ι - #T`
(`finrank_le_of_subset_posTangentConeAt`). A linear subspace contained in `s` lies in the positive
tangent cone of `s` at `0` (`Submodule.coe_subset_posTangentConeAt`). So if `s` lies between `K` and
the quadrant `{z | ∀ i ∈ T, 0 ≤ z i}`, the largest linear subspace of its cone at `0` has
dimension `card ι - #T`. A linear map that carries such cones into each other compares these
numbers (`card_le_of_mapsTo_posTangentConeAt`), which is how the number of corner coordinates of a
local model is shown not to depend on the coordinates.

The argument follows Tau Ceti's `ModelWithCorners.depthAt_eq_natCard_of_range_eq`
(`TauCeti/Geometry/Manifold/Corners/Depth.lean`), which computes the same number for the range
of a model with corners on `EuclideanSpace ℝ ι`: Fermat's rule
(`IsLocalMinOn.hasFDerivWithinAt_nonneg`) bounds the cone, and segments inside the set fill it.
The comparison `card_le_of_mapsTo_posTangentConeAt` adapts Tau Ceti's
`ModelWithCorners.finrank_sub_depthAt_le_of_mapsTo` from the same file, with the same steps: it
takes a subspace of the largest dimension in the first cone, maps it by the injective map into the
second cone, and bounds the dimension of the image there.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10
-/

public section

open Set Module

/-- A linear subspace contained in a set `s` lies in the positive tangent cone of `s` at `0`. -/
theorem Submodule.coe_subset_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {W : Submodule ℝ E} (hW : (W : Set E) ⊆ s) :
    (W : Set E) ⊆ posTangentConeAt s 0 := by
  refine fun v hv ↦ mem_posTangentConeAt_of_segment_subset ?_
  rw [zero_add]
  exact (W.convex.segment_subset W.zero_mem hv).trans hW

variable {ι : Type*} {s : Set (ι → ℝ)} {T : Finset ι}

/-- If the coordinates in `T` are nonnegative on `s`, then every linear subspace contained in
the positive tangent cone of `s` at `0` lies in the subspace where these coordinates vanish. -/
theorem le_ker_funLeft_of_subset_posTangentConeAt [Finite ι] (hs : ∀ z ∈ s, ∀ i ∈ T, 0 ≤ z i)
    {V : Submodule ℝ (ι → ℝ)} (hV : (V : Set (ι → ℝ)) ⊆ posTangentConeAt s 0) :
    V ≤ LinearMap.ker (LinearMap.funLeft ℝ ℝ ((↑) : T → ι)) := by
  have := Fintype.ofFinite ι
  -- A vector of the cone is nonnegative in the coordinates of `T`, by Fermat's rule.
  have hcone {v : ι → ℝ} (hv : v ∈ posTangentConeAt s 0) {i : ι} (hi : i ∈ T) : 0 ≤ v i := by
    have hmin : IsLocalMinOn (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) s 0 :=
      eventually_mem_nhdsWithin.mono fun z hz ↦ by simpa using hs z hz i hi
    simpa using hmin.hasFDerivWithinAt_nonneg
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivWithinAt hv
  refine fun v hv ↦ LinearMap.mem_ker_funLeft.2 fun i ↦ le_antisymm ?_ (hcone (hV hv) i.prop)
  simpa using hcone (hV (V.neg_mem hv)) i.prop

/-- If the coordinates in `T` are nonnegative on `s`, then every linear subspace contained in
the positive tangent cone of `s` at `0` has dimension at most `card ι - #T`. -/
theorem finrank_le_of_subset_posTangentConeAt [Fintype ι] (hs : ∀ z ∈ s, ∀ i ∈ T, 0 ≤ z i)
    {V : Submodule ℝ (ι → ℝ)} (hV : (V : Set (ι → ℝ)) ⊆ posTangentConeAt s 0) :
    finrank ℝ V ≤ Fintype.card ι - T.card := by
  rw [← Fintype.card_coe T,
    ← LinearMap.finrank_ker_funLeft_of_injective (K := ℝ) Subtype.val_injective]
  exact Submodule.finrank_mono (le_ker_funLeft_of_subset_posTangentConeAt hs hV)

/-- If `s` contains every vector whose coordinates in `T` vanish, then the positive tangent cone
of `s` at `0` contains a linear subspace of dimension `card ι - #T`, the subspace of these
vectors. -/
theorem exists_subset_posTangentConeAt_finrank_eq [Fintype ι]
    (hs : ∀ z : ι → ℝ, (∀ i ∈ T, z i = 0) → z ∈ s) :
    ∃ V : Submodule ℝ (ι → ℝ), (V : Set (ι → ℝ)) ⊆ posTangentConeAt s 0 ∧
      finrank ℝ V = Fintype.card ι - T.card := by
  refine ⟨LinearMap.ker (LinearMap.funLeft ℝ ℝ ((↑) : T → ι)),
    Submodule.coe_subset_posTangentConeAt fun z hz ↦
      hs z fun i hi ↦ LinearMap.mem_ker_funLeft.1 hz ⟨i, hi⟩, ?_⟩
  rw [LinearMap.finrank_ker_funLeft_of_injective Subtype.val_injective, Fintype.card_coe]

/-- Let `s` contain every vector whose coordinates in `T` vanish, and let the coordinates in `T'`
be nonnegative on `s'`. If an injective linear map carries the positive tangent cone of `s` at `0`
into that of `s'`, then `#T' ≤ #T`. -/
theorem card_le_of_mapsTo_posTangentConeAt [Finite ι] {s' : Set (ι → ℝ)} {T' : Finset ι}
    (hs : ∀ z : ι → ℝ, (∀ i ∈ T, z i = 0) → z ∈ s) (hs' : ∀ z ∈ s', ∀ i ∈ T', 0 ≤ z i)
    {L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hL : Function.Injective L)
    (h : MapsTo L (posTangentConeAt s 0) (posTangentConeAt s' 0)) : T'.card ≤ T.card := by
  have := Fintype.ofFinite ι
  obtain ⟨V, hV, hVd⟩ := exists_subset_posTangentConeAt_finrank_eq hs
  have hW := finrank_le_of_subset_posTangentConeAt hs' (V := V.map L) <| by
    rintro _ ⟨v, hv, rfl⟩
    exact h (hV hv)
  rw [← (Submodule.equivMapOfInjective L hL V).finrank_eq, hVd] at hW
  have := T.card_le_univ
  have := T'.card_le_univ
  omega

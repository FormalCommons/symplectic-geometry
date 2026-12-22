/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Segments in general position with respect to affine subspaces

Let `P` be an affine subspace of a real normed space `E` whose direction has finite dimension `n`,
and let `U` and `V` be nonempty subsets of `P` that are open in `P`, such as two open simplices
spanning `P`. Countably many affine subspaces `Q i` of `E` that meet `P` in codimension at least
two do not separate `U` from `V`: some segment from a point of `U` to a point of `V` meets no
`Q i`. The ambient space `E` may have infinite dimension, and the `Q i` need not lie in `P`.

This is the general-position step behind the connectedness of the top simplices of a subdivision
of a simplex through faces of codimension one.

The proof works inside `P`, seen as a normed affine space over its finite-dimensional direction.
There the `Q i` become affine subspaces of codimension at least two, and Tau Ceti's
`AffineSubspace.exists_mem_open_genericLocus` and
`AffineSubspace.exists_mem_open_lineMaps_avoid_set`
(`TauCeti/Analysis/Normed/Affine/Generic.lean`) give first an endpoint in `V` off every `Q i`, and
then an endpoint in `U` such that the whole line through the two endpoints misses every `Q i`.

## Main results

* `AffineSubspace.exists_disjoint_segment_of_finrank_inf_add_two_le`: the statement above, with
  the codimension condition on the intersections `Q i ⊓ P`.
* `AffineSubspace.exists_disjoint_segment_of_finrank_add_two_le`: the same, with the condition
  on the dimensions of the `Q i` themselves.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear
  Topology*][RourkeSanderson1972], Chapter 2 (general position)
-/

public section

open Set Topology

namespace AffineSubspace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι]

/-- **A segment between two relatively open sets avoiding countably many affine subspaces
meeting `P` in codimension two.** Let `P` be an affine subspace of a real normed space with
finite-dimensional direction, and `U`, `V` nonempty subsets of `P` that are open in `P`. If each
of countably many affine subspaces `Q i` is either disjoint from `P` or meets it in an affine
subspace of codimension at least two in `P`, then some segment from a point of `U` to a point of
`V` meets no `Q i`. -/
theorem exists_disjoint_segment_of_finrank_inf_add_two_le (P : AffineSubspace ℝ E)
    [FiniteDimensional ℝ P.direction] {U V : Set E} (hUP : U ⊆ P) (hVP : V ⊆ P)
    (hU : ∀ x ∈ U, U ∈ 𝓝[P] x) (hV : ∀ x ∈ V, V ∈ 𝓝[P] x) (hUne : U.Nonempty)
    (hVne : V.Nonempty) (Q : ι → AffineSubspace ℝ E)
    (hQ : ∀ i, ((Q i ⊓ P : AffineSubspace ℝ E) : Set E).Nonempty →
      Module.finrank ℝ (Q i ⊓ P).direction + 2 ≤ Module.finrank ℝ P.direction) :
    ∃ p ∈ U, ∃ q ∈ V, ∀ i, Disjoint (segment ℝ p q) (Q i : Set E) := by
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨v, hv⟩ := hVne
  have : Nonempty P := ⟨⟨u, hUP hu⟩⟩
  -- A subset of `P` that is a neighbourhood within `P` of each of its points is open in `P`.
  have hopen {W : Set E} (hW : ∀ x ∈ W, W ∈ 𝓝[P] x) : IsOpen (((↑) : P → E) ⁻¹' W) :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ preimage_coe_mem_nhds_subtype.2 (hW x hx)
  -- Only the `Q i` that meet `P` matter; read them as affine subspaces of `P`.
  let J := {i // ((Q i ⊓ P : AffineSubspace ℝ E) : Set E).Nonempty}
  let S : J → AffineSubspace ℝ P := fun j ↦ (Q j).comap P.subtype
  have hS (j : J) : Module.finrank ℝ (S j).direction + 1 < Module.finrank ℝ P.direction := by
    have hle : (S j).map P.subtype ≤ Q j ⊓ P := by
      refine le_inf (map_comap_le _ _) fun y hy ↦ ?_
      obtain ⟨x, -, rfl⟩ := mem_map.1 hy
      exact x.property
    have : FiniteDimensional ℝ (Q j ⊓ P).direction :=
      Submodule.finiteDimensional_of_le ((direction_inf _ _).trans inf_le_right)
    have hrank : Module.finrank ℝ (S j).direction ≤ Module.finrank ℝ (Q j ⊓ P).direction := by
      rw [(Submodule.equivMapOfInjective _ P.direction.injective_subtype _).finrank_eq,
        ← P.subtype_linear, ← map_direction]
      exact Submodule.finrank_mono (direction_le hle)
    have := hQ j j.property
    omega
  have hStop (j : J) : S j ≠ ⊤ := fun h ↦ by
    have := hS j
    rw [h, direction_top, finrank_top] at this
    omega
  -- An endpoint in `V` off every `Q i`.
  obtain ⟨q, hqV, hqS⟩ := exists_mem_open_genericLocus S hStop (hopen hV) ⟨⟨v, hVP hv⟩, hv⟩
  -- An endpoint in `U` such that the line through it and `q` misses every `Q i`.
  obtain ⟨p, hpU, -, hline⟩ := exists_mem_open_lineMaps_avoid_set S hS
    (A := (Empty.elim : Empty → AffineSubspace ℝ P)) Empty.rec (E := ⋃ j, (S j : Set P))
    subset_rfl (fun _ : Unit ↦ q) (fun _ hq ↦ (mem_iUnion.1 hq).elim hqS) (hopen hU)
    ⟨⟨u, hUP hu⟩, hu⟩
  refine ⟨p, hpU, q, hqV, fun i ↦ disjoint_left.2 fun y hy hyQ ↦ ?_⟩
  rw [segment_symm, segment_eq_image_lineMap] at hy
  obtain ⟨t, -, rfl⟩ := hy
  have hlin : AffineMap.lineMap (q : E) p t = P.subtype (AffineMap.lineMap q p t) := by
    rw [AffineMap.apply_lineMap, P.subtype_apply, P.subtype_apply]
  have hyP : AffineMap.lineMap (q : E) p t ∈ P := hlin ▸ (AffineMap.lineMap q p t).property
  have hi : ((Q i ⊓ P : AffineSubspace ℝ E) : Set E).Nonempty :=
    ⟨_, (mem_inf_iff _ _ _).2 ⟨hyQ, hyP⟩⟩
  refine hline () t (mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩)
  simp only [S, SetLike.mem_coe, mem_comap]
  rwa [← hlin]

/-- **A segment between two relatively open sets avoiding countably many affine subspaces of
codimension two.** Let `P` be an affine subspace of a real normed space whose direction has finite
dimension `n`, and `U`, `V` nonempty subsets of `P` that are open in `P`. If each of countably
many affine subspaces `Q i` with finite-dimensional directions is empty or has dimension at most
`n - 2`, then some segment from a point of `U` to a point of `V` meets no `Q i`. The `Q i` need
not lie in `P`. -/
theorem exists_disjoint_segment_of_finrank_add_two_le (P : AffineSubspace ℝ E)
    [FiniteDimensional ℝ P.direction] {U V : Set E} (hUP : U ⊆ P) (hVP : V ⊆ P)
    (hU : ∀ x ∈ U, U ∈ 𝓝[P] x) (hV : ∀ x ∈ V, V ∈ 𝓝[P] x) (hUne : U.Nonempty)
    (hVne : V.Nonempty) (Q : ι → AffineSubspace ℝ E) [∀ i, FiniteDimensional ℝ (Q i).direction]
    (hQ : ∀ i, (Q i : Set E).Nonempty →
      Module.finrank ℝ (Q i).direction + 2 ≤ Module.finrank ℝ P.direction) :
    ∃ p ∈ U, ∃ q ∈ V, ∀ i, Disjoint (segment ℝ p q) (Q i : Set E) :=
  P.exists_disjoint_segment_of_finrank_inf_add_two_le hUP hVP hU hV hUne hVne Q fun i ⟨x, hx⟩ ↦
    (Nat.add_le_add_right (Submodule.finrank_mono ((direction_inf _ _).trans inf_le_left)) 2).trans
      (hQ i ⟨x, ((mem_inf_iff _ _ _).1 hx).1⟩)

end AffineSubspace

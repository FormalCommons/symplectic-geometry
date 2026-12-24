/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Topology.PL.Map
import TauCeti.Analysis.Convex.Polyhedron.Simplex

/-!
# Gluing piecewise-linear maps along finite polyhedral covers

If finitely many convex polyhedra cover a set `s`, and a map is piecewise linear on the part of
`s` in each of them, then it is piecewise linear on `s`
(`TauCeti.isPLOn_of_isConvexPolyhedron_cover`). The same holds for the underlying spaces of
finitely many geometric simplicial complexes with finitely many simplices each
(`Geometry.SimplicialComplex.isPLOn_of_space_cover`), since such a space is the finite union of
its simplices, which are convex polyhedra.

The pieces have to be polyhedra: for arbitrary closed pieces the statement fails. In the plane,
the map that vanishes on the line `y = 0` and is `(x, y) ↦ x` on the parabola `y = x ^ 2` is
piecewise linear on each of the two curves but not on their union near the origin: a convex
polyhedron that contains the origin and points of the parabola arbitrarily close to it also
contains points of the line near the origin, and no affine map is `0` there and `x` at those
points of the parabola.

## Main results

* `TauCeti.isPiecewiseAffineOn_of_isConvexPolyhedron_cover`: the gluing of piecewise affine maps
  along a finite cover by convex polyhedra.
* `TauCeti.isPLOn_of_isConvexPolyhedron_cover`: the same for piecewise-linear maps.
* `Geometry.SimplicialComplex.isPLOn_of_space_cover`: the same for a finite cover by the spaces
  of finite geometric simplicial complexes.

## Implementation notes

The proofs generalize those of Tau Ceti's `TauCeti.isPiecewiseAffineOn_of_inter_of_inter` and
`TauCeti.isPLOn_of_inter_of_inter`, which glue along two convex polyhedra, to finitely many.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f : E → F} {s V : Set E}

/-- **Gluing along a finite polyhedral cover.** If finitely many convex polyhedra `C i` cover
`V` and `f` is piecewise affine on each part `V ∩ C i`, then it is piecewise affine on `V`: the
cells of the decompositions, cut down by the `C i`, decompose `V`. -/
theorem isPiecewiseAffineOn_of_isConvexPolyhedron_cover {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) (hV : V ⊆ ⋃ i, C i)
    (hf : ∀ i, IsPiecewiseAffineOn f (V ∩ C i)) : IsPiecewiseAffineOn f V := by
  choose n D A hD hcov heq using fun i => isPiecewiseAffineOn_iff.1 (hf i)
  refine isPiecewiseAffineOn_of_finite (ι := Σ i, Fin (n i)) (C := fun k => D k.1 k.2 ∩ C k.1)
    (A := fun k => A k.1 k.2) (fun k => (hD k.1 k.2).inter (hC k.1)) (fun x hx => ?_)
    (fun k x hx => heq k.1 k.2 ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hx)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov i ⟨hx, hi⟩)
  exact mem_iUnion.2 ⟨⟨i, k⟩, hk, hi⟩

/-- **Gluing piecewise-linear maps along a finite polyhedral cover.** If finitely many convex
polyhedra `C i` cover `s` and `f` is piecewise linear on each part `s ∩ C i`, then it is
piecewise linear on `s`. -/
theorem isPLOn_of_isConvexPolyhedron_cover {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) (hs : s ⊆ ⋃ i, C i) (hf : ∀ i, IsPLOn f (s ∩ C i)) :
    IsPLOn f s := by
  refine isPLOn_iff.2 fun x hx => ?_
  -- Near `x`, the part of `s` in each closed piece `C i` lies in a piecewise affine domain of
  -- `f`: by hypothesis when `x ∈ C i`, and because it is empty near `x` otherwise.
  have key (i : ι) : ∃ U ∈ 𝓝 x, IsPiecewiseAffineOn f (s ∩ C i ∩ U) := by
    by_cases hxC : x ∈ C i
    · obtain ⟨V, hV, hpa⟩ := isPLOn_iff.1 (hf i) x ⟨hx, hxC⟩
      obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
      exact ⟨U, hU, hpa.mono fun y hy => hUV ⟨hy.2, hy.1⟩⟩
    · refine ⟨(C i)ᶜ, (hC i).isClosed.isOpen_compl.mem_nhds hxC, ?_⟩
      exact ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (f x))
        ∅).congr fun _ h => h.elim).mono fun y hy => hy.2 hy.1.2
  choose U hU hpa using key
  refine ⟨s ∩ ⋂ i, U i, inter_mem_nhdsWithin s (iInter_mem.2 hU),
    isPiecewiseAffineOn_of_isConvexPolyhedron_cover hC (fun y hy => hs hy.1) fun i =>
      (hpa i).mono ?_⟩
  rintro y ⟨⟨hys, hyU⟩, hyC⟩
  exact ⟨⟨hys, hyC⟩, mem_iInter.1 hyU i⟩

end TauCeti

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f : E → F} {s : Set E}

/-- **Gluing piecewise-linear maps along finitely many polyhedra.** If the underlying spaces of
finitely many geometric simplicial complexes `K i`, each with finitely many simplices, cover `s`,
and `f` is piecewise linear on each part `s ∩ (K i).space`, then it is piecewise linear on
`s`. -/
theorem isPLOn_of_space_cover {ι : Type*} [Finite ι] (K : ι → SimplicialComplex ℝ E)
    (hK : ∀ i, (K i).faces.Finite) (hs : s ⊆ ⋃ i, (K i).space)
    (hf : ∀ i, TauCeti.IsPLOn f (s ∩ (K i).space)) : TauCeti.IsPLOn f s := by
  have := fun i => (hK i).to_subtype
  refine TauCeti.isPLOn_of_isConvexPolyhedron_cover (ι := Σ i, (K i).faces)
    (C := fun σ => convexHull ℝ (σ.2.val : Set E))
    (fun σ => ((K σ.1).indep σ.2.property).isConvexPolyhedron_convexHull) (fun x hx => ?_)
    fun σ => (hf σ.1).mono (inter_subset_inter_right _ (convexHull_subset_space σ.2.property))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
  obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hi
  exact mem_iUnion.2 ⟨⟨i, σ, hσ⟩, hxσ⟩

end Geometry.SimplicialComplex

end

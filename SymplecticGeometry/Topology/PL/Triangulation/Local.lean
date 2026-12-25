/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic

/-!
# Piecewise linearity from local charts

A map `f : M → N` between triangulated spaces is piecewise linear as soon as each point of `M`
has an open neighbourhood `U` that is covered by an injective piecewise-linear map `g : M' → M`
from another triangulated space, along which `f` is read by a piecewise-linear map: `f ∘ g` agrees
with a piecewise-linear map `k : M' → N` over `U`
(`SymplecticGeometry.OrderedTriangulation.isPLMap_of_forall_exists_isPLMap_comp`). The chart
`g` may be the identity, when `f` agrees over `U` with a piecewise-linear map of `M`, or a
collar, when `f` is described in the coordinates of a collar.

The proof reads the charts in barycentric coordinates: the inverse of `g` on its image is
piecewise linear there
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`),
so `f` is read near each point by the composite of that inverse with the coordinate map of `k`,
and `SymplecticGeometry.OrderedTriangulation.isPLMap_of_locally` glues these.

## Main results

* `SymplecticGeometry.OrderedTriangulation.isPLMap_of_forall_exists_isPLMap_comp`: piecewise
  linearity from local charts.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 1
-/

public section

open Set

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u v w

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- **Piecewise linearity from local charts.** A map `f` is piecewise linear from `s` to `t` if
each point of `M` has an open neighbourhood `U` contained in the image of an injective
piecewise-linear map `g : M' → M`, from a triangulated space `(M', s')`, such that `f ∘ g` agrees
over `U` with a piecewise-linear map `k : M' → N`. -/
theorem isPLMap_of_forall_exists_isPLMap_comp {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {f : M → N}
    (h : ∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (M' : Type w) (_ : TopologicalSpace M')
      (s' : OrderedTriangulation M') (g : M' → M) (k : M' → N), s'.IsPLMap s g ∧
        Function.Injective g ∧ U ⊆ range g ∧ s'.IsPLMap t k ∧ ∀ p, g p ∈ U → f (g p) = k p) :
    s.IsPLMap t f := by
  refine isPLMap_of_locally fun x => ?_
  obtain ⟨U, hU, hxU, M', _, s', g, k, hg, hginj, hUg, hk, hfk⟩ := h x
  -- `U` is cut out by an open set of the coordinate space.
  obtain ⟨V, hV, hVU⟩ := s.isClosedEmbedding_coord.isInducing.isOpen_iff.mp hU
  have hmemV (x' : M) : s.coord x' ∈ V ↔ x' ∈ U := Set.ext_iff.mp hVU x'
  obtain ⟨G, hG, hGg⟩ := hg.exists_isPLOn_leftInverse hginj
  obtain ⟨K, hK, hKk⟩ := isPLMap_iff.mp hk
  refine ⟨V, hV, (hmemV x).mpr hxU, K ∘ G, ?_, fun x' hx' => ?_⟩
  · -- A coordinate vector in `V` is that of a point `g p` of `U`.
    have hsub : range s.coord ∩ V ⊆ range (s.coord ∘ g) := by
      rintro _ ⟨⟨x', rfl⟩, hx'⟩
      obtain ⟨p, hp⟩ := hUg ((hmemV x').mp hx')
      exact ⟨p, by rw [Function.comp_apply, hp]⟩
    refine hK.comp (hG.mono hsub) fun z hz => ?_
    obtain ⟨p, rfl⟩ := hsub hz
    exact ⟨p, (hGg p).symm⟩
  · obtain ⟨p, rfl⟩ := hUg ((hmemV x').mp hx')
    rw [Function.comp_apply, hGg, hKk, hfk p ((hmemV _).mp hx')]

end OrderedTriangulation

end SymplecticGeometry

end

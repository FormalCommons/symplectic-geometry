/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic

/-!
# Maps of vertices found from relabelled coordinates

Let `s` and `t` be ordered triangulations of `M` and `N`, and `f : M → N`. Suppose that the
vertices of both are relabelled injectively in a common type `κ`, by `a : s.ι → κ` and
`b : t.ι → κ`, and that for every `x : M` the coordinates of `f x` in `t`, relabelled along `b`,
are those of `x` in `s`, relabelled along `a`. Then `a` takes values in the range of `b`, and the
map of vertices `g` with `b ∘ g = a` is injective and realizes `f`
(`SymplecticGeometry.OrderedTriangulation.exists_realizes_of_mapDomain_eq`). The values of `a`
lie in the range of `b` because the coordinates of the point of a single vertex of `s` have that
vertex as their only support.

## Main results

* `SymplecticGeometry.OrderedTriangulation.exists_realizes_of_mapDomain_eq`: maps of vertices
  that agree after injective relabellings come from an injective map of vertices that realizes
  the map of spaces.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

namespace SymplecticGeometry

namespace OrderedTriangulation

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {κ : Type*}

/-- Let `a : s.ι → κ` and `b : t.ι → κ` be injective, and suppose that, for every `x`, the
barycentric coordinates of `f x` in `t`, pushed forward along `b`, are those of `x` in `s`, pushed
forward along `a`. Then there is an injective map of vertices `g : s.ι → t.ι` with `b ∘ g = a`
that realizes `f`. -/
theorem exists_realizes_of_mapDomain_eq {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} {f : M → N} {a : s.ι → κ} {b : t.ι → κ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : ∀ x, Finsupp.mapDomain b (t.e.symm (f x)).val = Finsupp.mapDomain a (s.e.symm x).val) :
    ∃ g : s.ι → t.ι, Function.Injective g ∧ b ∘ g = a ∧ s.Realizes t g f := by
  classical
  -- At the point of a single vertex `v`, the support of the right side of `h` is `{a v}`.
  have hmem : ∀ v, ∃ u, b u = a v := fun v => by
    obtain ⟨y, hy⟩ := AbstractSimplicialComplex.exists_support_eq (s.K.singleton_mem v)
    have hs := congrArg Finsupp.support (h (s.e y))
    rw [Finsupp.mapDomain_support_of_injective ha, Homeomorph.symm_apply_apply, hy,
      Finset.image_singleton] at hs
    obtain ⟨u, -, hu⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (hs ▸ Finset.mem_singleton_self _))
    exact ⟨u, hu⟩
  choose g hg using hmem
  have hg' : b ∘ g = a := funext hg
  refine ⟨g, fun v w hvw => ha (by rw [← hg, ← hg, hvw]), hg', realizes_iff.mpr fun x => ?_⟩
  refine Finsupp.mapDomain_injective hb ?_
  rw [h, ← Finsupp.mapDomain_comp, hg']

end OrderedTriangulation

end SymplecticGeometry

end

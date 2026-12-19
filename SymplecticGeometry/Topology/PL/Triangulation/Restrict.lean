/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

/-!
# Restricting an ordered triangulation to a subcomplex

Let `s` be an ordered triangulation of `M`, let `P` be a subcomplex of its complex `s.K` (a
precomplex `P ≤ s.K`), and let `A ⊆ M` be the set of points whose barycentric coordinates are
supported on a face of `P`. Then `A` is triangulated by `P` (`OrderedTriangulation.restrict`):

* the vertices are those `v` of `s` with `{v} ∈ P`, ordered as in `s`. A subcomplex may leave out
  vertices of `s.K`, while every vertex of an `AbstractSimplicialComplex` is a face, so the vertex
  type has to shrink;
* the complex is Tau Ceti's restriction `PreAbstractSimplicialComplex.restrict` of `P` to these
  vertices, which then contains every singleton;
* the homeomorphism is Tau Ceti's `PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`
  along the inclusion of the vertices, which identifies the realization of the restricted complex
  with the polyhedron of `P` inside the realization of `s.K`, followed by `s.e`.

The set `A` is given together with the condition that characterizes it, rather than as an image
under `s.e`, so that a set described by another condition, such as a closed stratum of a cell,
can be used as it is.

In barycentric coordinates the triangulation homeomorphism of the restriction pushes the weights
forward along the inclusion of vertices (`OrderedTriangulation.restrict_e_symm_val`). So the
inclusion `A → M` and the inclusion between the restrictions to nested subcomplexes are linear in
coordinates, hence piecewise linear by `OrderedTriangulation.isPLMap_of_mapDomain`; the
restriction to the whole complex is piecewise-linearly homeomorphic to `s`.

## Main definitions

* `OrderedTriangulation.restrict`: the restriction of an ordered triangulation to a subcomplex.
* `OrderedTriangulation.restrictTopPLHomeomorph`: the restriction to the whole complex, on
  `univ`, is piecewise-linearly homeomorphic to the triangulation itself.

## Main results

* `OrderedTriangulation.mem_restrict_K_iff`: the faces of the restricted complex.
* `OrderedTriangulation.restrict_e_symm_val`: the barycentric coordinates of a point of `A` for
  the restriction are those for `s`.
* `OrderedTriangulation.isPLMap_restrict_val`: the inclusion `A → M` is piecewise linear.
* `OrderedTriangulation.isPLMap_restrict_inclusion`: the inclusion between the restrictions to
  nested subcomplexes is piecewise linear.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The **restriction of an ordered triangulation to a subcomplex**. For a subcomplex `P` of
`s.K` and the set `A` of the points of `M` whose barycentric coordinates are supported on a face
of `P`, this is the ordered triangulation of `A` whose vertices are the vertices `v` of `P`
(those with `{v} ∈ P`), ordered as in `s`, whose complex is `P` on these vertices, and whose
homeomorphism is the identification of the realization of that complex with the polyhedron of
`P` in the realization of `s.K`, followed by `s.e`. The body is exposed so that the vertex type
and the complex are these by definition. -/
@[expose] def restrict (s : OrderedTriangulation M) (P : PreAbstractSimplicialComplex s.ι)
    (hP : P ≤ s.K.toPreAbstractSimplicialComplex) (A : Set M)
    (hA : ∀ x, x ∈ A ↔ (s.e.symm x).val.support ∈ P) : OrderedTriangulation A :=
  { ι := {v : s.ι | ({v} : Finset s.ι) ∈ P}
    K := PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
      (P.restrict {v : s.ι | ({v} : Finset s.ι) ∈ P}) fun v => by
        rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_restrict_iff,
          Finset.image_singleton]
        exact v.property
    e := ((P.restrict {v : s.ι | ({v} : Finset s.ι) ∈ P}).realizationRelabelingHomeomorph
      (Function.Embedding.subtype _) (by
        rw [Function.Embedding.coe_subtype]
        exact PreAbstractSimplicialComplex.map_val_restrict fun _ hσ _ hv =>
          PreAbstractSimplicialComplex.singleton_mem_of_mem hσ hv) rfl hP).trans
      (s.e.subtype fun y => by rw [hA, Homeomorph.symm_apply_apply]) }

variable (s : OrderedTriangulation M) {P Q : PreAbstractSimplicialComplex s.ι}
  (hP : P ≤ s.K.toPreAbstractSimplicialComplex) (hQ : Q ≤ s.K.toPreAbstractSimplicialComplex)
  {A B : Set M} (hA : ∀ x, x ∈ A ↔ (s.e.symm x).val.support ∈ P)
  (hB : ∀ x, x ∈ B ↔ (s.e.symm x).val.support ∈ Q)

/-- A face of the restriction of `s` to `P` is a set of vertices of `P` that is a face of `P`. -/
theorem mem_restrict_K_iff (σ : Finset {v : s.ι | ({v} : Finset s.ι) ∈ P}) :
    σ ∈ (s.restrict P hP A hA).K ↔ σ.map (Function.Embedding.subtype _) ∈ P :=
  P.mem_restrict_iff_map _ σ

/-- The point of `M` given by a point `y` of the realization of the restricted complex has the
barycentric coordinates of `y`, pushed forward along the inclusion of vertices. -/
theorem symm_restrict_e_val (y : Realization (s.restrict P hP A hA).K) :
    (s.e.symm ((s.restrict P hP A hA).e y).val).val =
      Finsupp.mapDomain (Subtype.val : {v : s.ι | ({v} : Finset s.ι) ∈ P} → s.ι) y.val := by
  -- By definition, `(s.restrict P hP A hA).e y` is `s.e` applied to the relabeling of `y`.
  exact (congrArg Subtype.val (s.e.symm_apply_apply _)).trans
    ((P.restrict _).realizationRelabelingHomeomorph_val (Function.Embedding.subtype _) _ rfl hP y)

/-- **The barycentric coordinates of the restriction.** Pushed forward along the inclusion of
vertices, the barycentric coordinates of a point `x` of `A` for the restriction of `s` are those
of `x` for `s`. -/
theorem restrict_e_symm_val (x : A) :
    Finsupp.mapDomain (Subtype.val : {v : s.ι | ({v} : Finset s.ι) ∈ P} → s.ι)
        ((s.restrict P hP A hA).e.symm x).val = (s.e.symm x).val := by
  rw [← symm_restrict_e_val, Homeomorph.apply_symm_apply]

/-- The face that supports the barycentric coordinates of a point `x` of `A` for the restriction
of `s`, mapped into the vertices of `s`, is the face that supports those of `x` for `s`. -/
theorem map_support_restrict_e_symm (x : A) :
    ((s.restrict P hP A hA).e.symm x).val.support.map (Function.Embedding.subtype _) =
      (s.e.symm x).val.support := by
  classical
  refine (Finset.map_eq_image _ _).trans ?_
  rw [← s.restrict_e_symm_val hP hA x]
  exact (Finsupp.mapDomain_support_of_injective Subtype.val_injective _).symm

/-- The inclusion of `A` into `M` is piecewise linear from the restriction of `s` to `P`
to `s`. -/
theorem isPLMap_restrict_val : (s.restrict P hP A hA).IsPLMap s Subtype.val :=
  isPLMap_of_mapDomain Subtype.val (s.symm_restrict_e_val hP hA)

/-- For subcomplexes `P ≤ Q` of `s.K` and the sets `A ⊆ B` of points supported on them, the
inclusion of `A` into `B` is piecewise linear from the restriction of `s` to `P` to that to
`Q`. -/
theorem isPLMap_restrict_inclusion (hPQ : P ≤ Q) (hAB : A ⊆ B) :
    (s.restrict P hP A hA).IsPLMap (s.restrict Q hQ B hB) (Set.inclusion hAB) := by
  have hV : {v : s.ι | ({v} : Finset s.ι) ∈ P} ⊆ {v : s.ι | ({v} : Finset s.ι) ∈ Q} :=
    fun _ hv => hPQ hv
  refine isPLMap_of_mapDomain (Set.inclusion hV) fun y => ?_
  apply Finsupp.mapDomain_injective Subtype.val_injective
  rw [restrict_e_symm_val, Set.coe_inclusion hAB, symm_restrict_e_val]
  exact (congrArg (Finsupp.mapDomain · (y.val : {v : s.ι | ({v} : Finset s.ι) ∈ P} →₀ ℝ))
    (Set.val_comp_inclusion hV)).symm.trans Finsupp.mapDomain_comp

/-- Every point of `M` is supported on a face of `s.K`. -/
theorem mem_univ_iff_support_mem (x : M) :
    x ∈ (univ : Set M) ↔ (s.e.symm x).val.support ∈ s.K.toPreAbstractSimplicialComplex :=
  iff_of_true (mem_univ x) (s.K.support_mem _)

/-- The restriction of `s` to its whole complex, on `univ`, is piecewise-linearly homeomorphic to
`s` by the inclusion `univ → M`. -/
def restrictTopPLHomeomorph :
    PLHomeomorph (s.restrict _ le_rfl univ s.mem_univ_iff_support_mem) s where
  toHomeomorph := Homeomorph.Set.univ M
  isPLMap := s.isPLMap_restrict_val le_rfl s.mem_univ_iff_support_mem

@[simp]
theorem coe_restrictTopPLHomeomorph : ⇑s.restrictTopPLHomeomorph = Subtype.val :=
  (rfl)

end OrderedTriangulation

end SymplecticGeometry

end

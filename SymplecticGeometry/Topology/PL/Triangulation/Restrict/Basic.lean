/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices
public import SymplecticGeometry.Topology.PL.Triangulation.Basic

/-!
# Restricting an ordered triangulation to a subcomplex

Let `s` be an ordered triangulation of `M`, let `P` be a subcomplex of its complex `s.K` (a
precomplex `P ≤ s.K`), and let `A ⊆ M` be the image under `s.e` of the polyhedron
`AbstractSimplicialComplex.realizationPolyhedron s.K P` of `P`, the set of points whose
barycentric coordinates are supported on a face of `P`. Then `A` is triangulated by `P`
(`OrderedTriangulation.restrict`):

* the vertices are the vertices `P.vertices` of `P`, those `v` of `s` with `{v} ∈ P`, ordered as
  in `s`. A subcomplex may leave out vertices of `s.K`, while every vertex of an
  `AbstractSimplicialComplex` is a face, so the vertex type has to shrink;
* the complex is `P.toComplexOnVertices`, the precomplex `P` made a complex on its own vertices;
* the homeomorphism is `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`, which
  identifies the realization of `P.toComplexOnVertices` with the polyhedron of `P` inside the
  realization of `s.K`, followed by `s.e`.

The set `A` is a parameter, given with a proof that it is this image, so that a set described
in another way, such as a closed stratum of a cell, can be used as it is.

In barycentric coordinates the triangulation homeomorphism of the restriction pushes the weights
forward along the inclusion of vertices (`OrderedTriangulation.restrict_e_symm_val`). So the
inclusion `A → M` and the inclusion between the restrictions to nested subcomplexes are linear in
coordinates, hence piecewise linear by `OrderedTriangulation.isPLMap_of_mapDomain`; the
restriction to the whole complex is piecewise-linearly homeomorphic to `s`.

## Main definitions

* `OrderedTriangulation.restrict`: the restriction of an ordered triangulation to a subcomplex.
* `OrderedTriangulation.restrictTopPLHomeomorph`: the restriction to the whole complex, on
  `univ`, is piecewise-linearly homeomorphic to the triangulation itself.
* `OrderedTriangulation.PLHomeomorph.restrict`: a piecewise-linear homeomorphism that maps one
  restricted set onto another restricts to a piecewise-linear homeomorphism between the
  restrictions.

## Main results

* `OrderedTriangulation.mem_restrict_K_iff`: the faces of the restricted complex.
* `OrderedTriangulation.restrict_e_symm_val`: the barycentric coordinates of a point of `A` for
  the restriction are those for `s`.
* `OrderedTriangulation.isPLMap_restrict_val`: the inclusion `A → M` is piecewise linear.
* `OrderedTriangulation.isPLMap_restrict_inclusion`: the inclusion between the restrictions to
  nested subcomplexes is piecewise linear.
* `OrderedTriangulation.isPLMap_restrict_right_iff`: a map into `A` is piecewise linear into the
  restriction exactly when its composite with the inclusion `A → M` is piecewise linear into `s`.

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
`s.K` and the image `A` under `s.e` of the polyhedron of `P`, the set of the points of `M`
whose barycentric coordinates are supported on a face of `P`, this is the ordered triangulation
of `A` whose vertices are the vertices `v` of `P` (those with `{v} ∈ P`), ordered as in `s`,
whose complex is `P` on these vertices, and whose homeomorphism is the identification of the
realization of that complex with the polyhedron of `P` in the realization of `s.K`, followed by
`s.e`. The body is exposed so that the vertex type and the complex are these by definition, and
the definition is reducible so that, in a goal, `simp` and `rw` see its vertex type as
`P.vertices`. This does not reach the index of a `@[simp]` lemma: where its left side mentions
`(s.restrict P hP A hA).ι` with `s`, `P`, … as variables of the lemma, the key that `simp` stores
keeps the projection `ι` of the unfolded structure, which does not match the same term in a
goal, so `simp` never tries the lemma. Such a lemma states its left side with `P.vertices` (or
`P.toComplexOnVertices` for the complex) in place of `restrict`. -/
@[expose, reducible]
def restrict (s : OrderedTriangulation M) (P : PreAbstractSimplicialComplex s.ι)
    (hP : P ≤ s.K.toPreAbstractSimplicialComplex) (A : Set M)
    (hA : A = s.e '' realizationPolyhedron s.K P) : OrderedTriangulation A :=
  { ι := P.vertices
    K := P.toComplexOnVertices
    e := (PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron hP).trans
      (s.e.subtype fun y => by rw [hA, s.e.injective.mem_set_image]) }

variable (s : OrderedTriangulation M) {P Q : PreAbstractSimplicialComplex s.ι}
  (hP : P ≤ s.K.toPreAbstractSimplicialComplex) (hQ : Q ≤ s.K.toPreAbstractSimplicialComplex)
  {A B : Set M} (hA : A = s.e '' realizationPolyhedron s.K P)
  (hB : B = s.e '' realizationPolyhedron s.K Q)

/-- A point `x` of `M` lies in the image under `s.e` of the polyhedron of `P` exactly when the
support of the barycentric coordinates of `s.e.symm x` is a face of `P`. -/
theorem mem_image_e_realizationPolyhedron {x : M} :
    x ∈ s.e '' realizationPolyhedron s.K P ↔ (s.e.symm x).val.support ∈ P := by
  rw [s.e.image_eq_preimage_symm, mem_preimage, mem_realizationPolyhedron]

/-- A face of the restriction of `s` to `P` is a set of vertices of `P` that is a face of `P`. -/
theorem mem_restrict_K_iff (σ : Finset P.vertices) :
    σ ∈ (s.restrict P hP A hA).K ↔ σ.map (Function.Embedding.subtype _) ∈ P :=
  PreAbstractSimplicialComplex.mem_toComplexOnVertices_iff

/-- The triangulation homeomorphism of the restriction of `s` to `P` sends a point `y` to the
image under `s.e` of the point of the polyhedron of `P` that corresponds to `y`. -/
theorem coe_restrict_e_apply (y : Realization (s.restrict P hP A hA).K) :
    ((s.restrict P hP A hA).e y : M) =
      s.e (PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron hP y) :=
  (rfl)

/-- The point of `M` given by a point `y` of the realization of the restricted complex has the
barycentric coordinates of `y`, pushed forward along the inclusion of vertices. -/
theorem symm_restrict_e_val (y : Realization (s.restrict P hP A hA).K) :
    (s.e.symm ((s.restrict P hP A hA).e y).val).val =
      Finsupp.mapDomain (Subtype.val : P.vertices → s.ι) y.val := by
  rw [coe_restrict_e_apply, Homeomorph.symm_apply_apply]
  exact PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron_val hP y

/-- **The barycentric coordinates of the restriction.** Pushed forward along the inclusion of
vertices, the barycentric coordinates of a point `x` of `A` for the restriction of `s` are those
of `x` for `s`. -/
theorem restrict_e_symm_val (x : A) :
    Finsupp.mapDomain (Subtype.val : P.vertices → s.ι)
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
  have hV := PreAbstractSimplicialComplex.vertices_mono hPQ
  refine isPLMap_of_mapDomain (Set.inclusion hV) fun y => ?_
  apply Finsupp.mapDomain_injective Subtype.val_injective
  rw [restrict_e_symm_val, Set.coe_inclusion hAB, symm_restrict_e_val]
  exact (congrArg (Finsupp.mapDomain · (y.val : P.vertices →₀ ℝ))
    (Set.val_comp_inclusion hV)).symm.trans Finsupp.mapDomain_comp

/-- The barycentric coordinates of a point `x` of `A` for the restriction of `s` to `P` are those
of `x` for `s`, at the vertices of `P`. -/
theorem restrict_e_symm_apply (x : A) (v : P.vertices) :
    ((s.restrict P hP A hA).e.symm x).val v = (s.e.symm x).val v.val := by
  rw [← s.restrict_e_symm_val hP hA x]
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v).symm

/-- A map `f` into `A` is piecewise linear into the restriction of `s` to `P` exactly when its
composite with the inclusion `A → M` is piecewise linear into `s`. In barycentric coordinates,
a witness for the composite gives one for `f` by restricting functions on the vertices of `s` to
the vertices of `P`. -/
theorem isPLMap_restrict_right_iff {N : Type*} [TopologicalSpace N] {r : OrderedTriangulation N}
    {f : N → A} : r.IsPLMap (s.restrict P hP A hA) f ↔ r.IsPLMap s (Subtype.val ∘ f) := by
  refine ⟨(s.isPLMap_restrict_val hP hA).comp, fun h => ?_⟩
  obtain ⟨F, hF, hFf⟩ := isPLMap_iff.mp h
  -- Restricting functions to the vertices of `P` is a continuous linear map.
  let L : (s.ι → ℝ) →L[ℝ] (P.vertices → ℝ) :=
    ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj v.val
  refine isPLMap_iff.mpr ⟨L ∘ F,
    (TauCeti.isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp hF
      (fun _ _ => mem_univ _), fun y => funext fun v => ?_⟩
  -- The vertex `v` of the restriction is a vertex of `P`, at which `L` evaluates.
  exact (congrArg (· v.val) (hFf y)).trans
    (s.restrict_e_symm_apply hP hA (f (r.e y)) (v : P.vertices)).symm

/-- The restriction of `s` to its whole complex, on `univ`, is piecewise-linearly homeomorphic to
`s` by the inclusion `univ → M`. -/
def restrictTopPLHomeomorph :
    PLHomeomorph (s.restrict _ le_rfl univ (by simp)) s where
  toHomeomorph := Homeomorph.Set.univ M
  isPLMap := s.isPLMap_restrict_val le_rfl (by simp)

@[simp]
theorem coe_restrictTopPLHomeomorph : ⇑s.restrictTopPLHomeomorph = Subtype.val :=
  (rfl)

namespace PLHomeomorph

variable {s} {N : Type*} [TopologicalSpace N] {t : OrderedTriangulation N}
  {R : PreAbstractSimplicialComplex t.ι} (hR : R ≤ t.K.toPreAbstractSimplicialComplex)
  {C : Set N} (hC : C = t.e '' realizationPolyhedron t.K R)

/-- The **restriction of a piecewise-linear homeomorphism** `f` from `s` to `t` to sets `A ⊆ M`
and `C ⊆ N` triangulated by the restrictions of `s` and `t` to subcomplexes, when `f` maps `A`
onto `C`: the piecewise-linear homeomorphism between these restrictions that maps a point as `f`
does. -/
def restrict (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) :
    PLHomeomorph (s.restrict P hP A hA) (t.restrict R hR C hC) where
  toHomeomorph := f.toHomeomorph.subtype fun x => by rw [coe_toHomeomorph, h]
  isPLMap := (t.isPLMap_restrict_right_iff hR hC).mpr
    (f.isPLMap_coe.comp (s.isPLMap_restrict_val hP hA))

/-- The restriction of a piecewise-linear homeomorphism maps a point as the homeomorphism
does. -/
@[simp]
theorem coe_restrict_apply (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) (x : A) :
    (f.restrict hP hA hR hC h x : N) = f x :=
  (rfl)

@[simp]
theorem restrict_toHomeomorph (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) :
    (f.restrict hP hA hR hC h).toHomeomorph =
      f.toHomeomorph.subtype fun x => by rw [coe_toHomeomorph, h] :=
  (rfl)

/-- The inverse of the restriction of a piecewise-linear homeomorphism maps a point as the
inverse of the homeomorphism does. -/
@[simp]
theorem coe_restrict_symm_apply (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) (y : C) :
    ((f.restrict hP hA hR hC h).symm y : M) = f.symm y := by
  rw [← coe_toHomeomorph, symm_toHomeomorph, restrict_toHomeomorph,
    Homeomorph.subtype_symm_apply_coe, coe_toHomeomorph_symm]

/-- The inverse of the restriction of a piecewise-linear homeomorphism `f` is the restriction of
the inverse of `f`. -/
theorem restrict_symm (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) :
    (f.restrict hP hA hR hC h).symm =
      f.symm.restrict hR hC hP hA fun y => by rw [← h, apply_symm_apply] :=
  ext fun y => Subtype.ext <| by rw [coe_restrict_symm_apply, coe_restrict_apply]

end PLHomeomorph

end OrderedTriangulation

end SymplecticGeometry

end

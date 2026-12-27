/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices
public import SymplecticGeometry.Topology.PL.Triangulation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import SymplecticGeometry.Topology.PL.Cover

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
forward along the inclusion of vertices (`OrderedTriangulation.restrict_e_symm_val`): the
inclusion of vertices realizes the inclusion `A → M`
(`OrderedTriangulation.realizes_restrict_val`). So the inclusion `A → M` and the inclusion
between the restrictions to nested subcomplexes are linear in coordinates, hence piecewise linear
by `OrderedTriangulation.Realizes.isPLMap`; the
restriction to the whole complex is piecewise-linearly homeomorphic to `s`.

Conversely, piecewise linearity can be checked on the restrictions to finitely many subcomplexes
whose polyhedra cover `M` (`OrderedTriangulation.isPLMap_of_forall_restrict`). In barycentric
coordinates the polyhedron of each subcomplex is the space of its coordinate subcomplex
(`AbstractSimplicialComplex.space_coordSubcomplex`), a finite union of simplices, and maps
glue along such pieces (`Geometry.SimplicialComplex.isPLOn_of_space_cover`).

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
* `OrderedTriangulation.realizes_restrict_val`: the inclusion of vertices realizes the inclusion
  `A → M`.
* `OrderedTriangulation.isPLMap_restrict_val`: the inclusion `A → M` is piecewise linear.
* `OrderedTriangulation.realizes_restrict_inclusion`: the inclusion of vertices realizes the
  inclusion between the restrictions to nested subcomplexes.
* `OrderedTriangulation.isPLMap_restrict_inclusion`: the inclusion between the restrictions to
  nested subcomplexes is piecewise linear.
* `OrderedTriangulation.isPLMap_restrict_right_iff`: a map into `A` is piecewise linear into the
  restriction exactly when its composite with the inclusion `A → M` is piecewise linear into `s`.
* `OrderedTriangulation.isPLMap_of_forall_restrict`,
  `OrderedTriangulation.isPLMap_of_restrict_of_restrict`: a map out of `M` is piecewise linear
  when its restrictions to the polyhedra of finitely many (or two) subcomplexes that cover `M`
  are.
* `OrderedTriangulation.map_restrict`: restricting to a subcomplex and then pushing forward along
  a homeomorphism is restricting the push-forward to the same subcomplex.
* `OrderedTriangulation.image_map_e_realizationPolyhedron`,
  `OrderedTriangulation.ofVertexEquiv_map_restrict_apply`: the polyhedron of a subcomplex in the
  push-forward is the image of the polyhedron, and a piecewise-linear homeomorphism out of the
  restricted push-forward given by vertices acts as the one out of the restriction, after `f.symm`.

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

/-- **The inclusion of vertices realizes the inclusion of the restricted set.** The inclusion
`Subtype.val` of the vertices of `P` into those of `s` realizes the inclusion of `A` into `M`, for
the restriction of `s` to `P` and `s`. -/
theorem realizes_restrict_val : (s.restrict P hP A hA).Realizes s Subtype.val Subtype.val :=
  realizes_iff_forall_realization.mpr (s.symm_restrict_e_val hP hA)

/-- **The barycentric coordinates of the restriction.** Pushed forward along the inclusion of
vertices, the barycentric coordinates of a point `x` of `A` for the restriction of `s` are those
of `x` for `s`. -/
theorem restrict_e_symm_val (x : A) :
    Finsupp.mapDomain (Subtype.val : P.vertices → s.ι)
        ((s.restrict P hP A hA).e.symm x).val = (s.e.symm x).val :=
  (realizes_iff.mp (s.realizes_restrict_val hP hA) x).symm

/-- The face that supports the barycentric coordinates of a point `x` of `A` for the restriction
of `s`, mapped into the vertices of `s`, is the face that supports those of `x` for `s`. -/
theorem map_support_restrict_e_symm (x : A) :
    ((s.restrict P hP A hA).e.symm x).val.support.map (Function.Embedding.subtype _) =
      (s.e.symm x).val.support :=
  (Finset.map_eq_image _ _).trans ((s.realizes_restrict_val hP hA).support_e_symm_val x).symm

/-- The inclusion of `A` into `M` is piecewise linear from the restriction of `s` to `P`
to `s`. -/
theorem isPLMap_restrict_val : (s.restrict P hP A hA).IsPLMap s Subtype.val :=
  (s.realizes_restrict_val hP hA).isPLMap

/-- **The inclusion of vertices realizes the inclusion between nested restrictions.** For
subcomplexes `P` and `Q` of `s.K` such that every vertex of `P` is a vertex of `Q`, and sets
`A ⊆ B` of points supported on them, the inclusion of the vertices of `P` into those of `Q`
realizes the inclusion of `A` into `B`, for the restrictions of `s` to `P` and to `Q`. -/
theorem realizes_restrict_inclusion (hV : P.vertices ⊆ Q.vertices) (hAB : A ⊆ B) :
    (s.restrict P hP A hA).Realizes (s.restrict Q hQ B hB) (Set.inclusion hV)
      (Set.inclusion hAB) :=
  Realizes.of_comp Subtype.val_injective (s.realizes_restrict_val hQ hB) <| by
    rw [Set.val_comp_inclusion, Set.val_comp_inclusion]
    exact s.realizes_restrict_val hP hA

/-- For subcomplexes `P` and `Q` of `s.K` such that every vertex of `P` is a vertex of `Q`, and
sets `A ⊆ B` of points supported on them, the inclusion of `A` into `B` is piecewise linear from
the restriction of `s` to `P` to that to `Q`. -/
theorem isPLMap_restrict_inclusion (hV : P.vertices ⊆ Q.vertices) (hAB : A ⊆ B) :
    (s.restrict P hP A hA).IsPLMap (s.restrict Q hQ B hB) (Set.inclusion hAB) :=
  (s.realizes_restrict_inclusion hP hQ hA hB hV hAB).isPLMap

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
      (fun _ _ => mem_univ _), fun x => funext fun v => ?_⟩
  -- The vertex `v` of the restriction is a vertex of `P`, at which `L` evaluates.
  rw [coord_apply (s.restrict P hP A hA)]
  exact (congrArg (· v.val) ((hFf x).trans (s.coord_apply _))).trans
    (s.restrict_e_symm_apply hP hA (f x) (v : P.vertices)).symm

/-- **Gluing piecewise-linear maps along subcomplexes.** Let finitely many subcomplexes `P j` of
`s.K` be given, and let `A j ⊆ M` be the image under `s.e` of the polyhedron of `P j`. If the sets
`A j` cover `M` and the restriction of `f` to each `A j` is piecewise linear from the restriction
of `s` to `P j` to `t`, then `f` is piecewise linear from `s` to `t`. -/
theorem isPLMap_of_forall_restrict {N : Type*} [TopologicalSpace N] {t : OrderedTriangulation N}
    {f : M → N} {J : Type*} [Finite J] (P : J → PreAbstractSimplicialComplex s.ι)
    (hP : ∀ j, P j ≤ s.K.toPreAbstractSimplicialComplex) (A : J → Set M)
    (hA : ∀ j, A j = s.e '' realizationPolyhedron s.K (P j)) (hcov : ⋃ j, A j = univ)
    (hf : ∀ j, (s.restrict (P j) (hP j) (A j) (hA j)).IsPLMap t (f ∘ Subtype.val)) :
    s.IsPLMap t f := by
  classical
  -- In coordinates, on the space of the coordinate subcomplex spanned by `P j`, `f` is read by
  -- a witness for its restriction composed with the restriction of functions to the vertices of
  -- `P j`.
  have key (j : J) : ∃ G : (s.ι → ℝ) → (t.ι → ℝ),
      TauCeti.IsPLOn G (s.K.coordSubcomplex (P j)).space ∧
        ∀ y : Realization s.K, y ∈ realizationPolyhedron s.K (P j) →
          G y.val = t.coord (f (s.e y)) := by
    obtain ⟨F, hF, hFf⟩ := isPLMap_iff.mp (hf j)
    let L : (s.ι → ℝ) →L[ℝ] ((P j).vertices → ℝ) :=
      ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj v.val
    have hmem (y : Realization s.K) (hy : y ∈ realizationPolyhedron s.K (P j)) : s.e y ∈ A j :=
      hA j ▸ mem_image_of_mem _ hy
    have hL (y : Realization s.K) (hy : y ∈ realizationPolyhedron s.K (P j)) :
        L y.val = (s.restrict (P j) (hP j) (A j) (hA j)).coord ⟨s.e y, hmem y hy⟩ :=
      funext fun v => by
        rw [coord_apply, restrict_e_symm_apply]
        simp [L]
    refine ⟨F ∘ L, hF.comp (TauCeti.isPLOn_continuousAffineMap L.toContinuousAffineMap _)
      fun z hz => ?_, fun y hy => ?_⟩
    · rw [space_coordSubcomplex] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨s.e y, hmem y hy⟩, (hL y hy).symm⟩
    · rw [Function.comp_apply, hL y hy, hFf, Function.comp_apply]
  choose G hG hGf using key
  -- The map read in coordinates, extended by `0` off the barycentric coordinates of the points
  -- of `M`.
  rw [isPLMap_iff_isPLOn_extend, range_coord, space_coordComplex]
  refine Geometry.SimplicialComplex.isPLOn_of_space_cover (fun j => s.K.coordSubcomplex (P j))
    (fun j => s.K.finite_faces_coordComplex.subset (coordSubcomplex_le _)) ?_ fun j => ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (s.e y) : s.e y ∈ ⋃ j, A j)
    rw [hA j, s.e.injective.mem_set_image] at hj
    exact mem_iUnion.2 ⟨j, (coe_mem_space_coordSubcomplex_iff y).2 hj⟩
  · refine ((hG j).mono inter_subset_right).congr ?_
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    dsimp only
    rw [hGf j y ((coe_mem_space_coordSubcomplex_iff y).1 hy), ← coord_e_apply,
      s.coord_injective.extend_apply, Function.comp_apply]

/-- **Gluing piecewise-linear maps along two subcomplexes.** If the images `A` and `B` under
`s.e` of the polyhedra of two subcomplexes `P` and `Q` of `s.K` cover `M`, and the restrictions of
`f` to `A` and to `B` are piecewise linear from the restrictions of `s` to `P` and to `Q` to `t`,
then `f` is piecewise linear from `s` to `t`. -/
theorem isPLMap_of_restrict_of_restrict {N : Type*} [TopologicalSpace N]
    {t : OrderedTriangulation N} {f : M → N} (hAB : A ∪ B = univ)
    (hfA : (s.restrict P hP A hA).IsPLMap t (f ∘ Subtype.val))
    (hfB : (s.restrict Q hQ B hB).IsPLMap t (f ∘ Subtype.val)) : s.IsPLMap t f :=
  s.isPLMap_of_forall_restrict (fun b => cond b P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
    (fun b => cond b A B) (Bool.forall_bool.2 ⟨hB, hA⟩) (by rwa [← union_eq_iUnion])
    (Bool.forall_bool.2 ⟨hfB, hfA⟩)

/-- The restriction of `s` to its whole complex, on `univ`, is piecewise-linearly homeomorphic to
`s` by the inclusion `univ → M`. -/
def restrictTopPLHomeomorph :
    PLHomeomorph (s.restrict _ le_rfl univ (by simp)) s where
  toHomeomorph := Homeomorph.Set.univ M
  isPLMap := s.isPLMap_restrict_val le_rfl (by simp)

@[simp]
theorem coe_restrictTopPLHomeomorph : ⇑s.restrictTopPLHomeomorph = Subtype.val :=
  (rfl)

include hA in
/-- A homeomorphism `f : M ≃ₜ N` maps the image `A` under `s.e` of the polyhedron of `P` onto
the image `C` of the same polyhedron under the triangulation homeomorphism of the push-forward
`s.map f`. -/
theorem mem_iff_map_mem {N : Type u} [TopologicalSpace N] (f : M ≃ₜ N) {C : Set N}
    (hC : C = (s.map f).e '' realizationPolyhedron (s.map f).K P) (x : M) :
    x ∈ A ↔ f x ∈ C := by
  subst hA hC
  rw [mem_image_e_realizationPolyhedron, mem_image_e_realizationPolyhedron, map_e]
  simp

/-- **Restriction commutes with transport.** Let `f : M ≃ₜ N` be a homeomorphism and let
`g : A ≃ₜ C` map each point of `A` as `f` does, where `C` is the image of the polyhedron of `P`
in the transport `s.map f`. Then transporting the restriction of `s` to `P` along `g` gives the
restriction of `s.map f` to `P`. -/
theorem map_restrict {N : Type u} [TopologicalSpace N] (f : M ≃ₜ N) {C : Set N}
    (hC : C = (s.map f).e '' realizationPolyhedron (s.map f).K P) (g : A ≃ₜ C)
    (hg : ∀ x, (g x : N) = f x) :
    (s.restrict P hP A hA).map g = (s.map f).restrict P hP C hC := by
  have he : ((s.restrict P hP A hA).map g).e = ((s.map f).restrict P hP C hC).e :=
    Homeomorph.ext fun y => Subtype.ext <| by simp [hg]
  -- Both sides have the vertices `P.vertices` and the complex `P.toComplexOnVertices` by the
  -- exposed definitions of `map` and `restrict`, so they differ at most in the homeomorphism.
  exact congrArg (fun e => ({ ι := P.vertices, K := P.toComplexOnVertices, e := e } :
    OrderedTriangulation C)) he

/-- The image of the polyhedron of `P` under the triangulation homeomorphism of the push-forward
`s.map f` is the image under `f` of its image under `s.e`. -/
theorem image_map_e_realizationPolyhedron {N : Type u} [TopologicalSpace N] (f : M ≃ₜ N) :
    (s.map f).e '' realizationPolyhedron (s.map f).K P =
      f '' (s.e '' realizationPolyhedron s.K P) := by
  rw [map_e, Set.image_image]
  -- `(s.map f).K` is `s.K`, and `s.e.trans f` applies as `f ∘ s.e`, by the definitions.
  rfl

/-- A piecewise-linear homeomorphism `ofVertexEquiv g hK` out of the restriction of the
push-forward `s.map f` to `P` sends a point `z` where the one out of the restriction of `s` to `P`,
given by the same equivalence of vertices, sends `f.symm z`. -/
theorem ofVertexEquiv_map_restrict_apply {N : Type u} [TopologicalSpace N] (f : M ≃ₜ N)
    {C : Set N} (hC : C = (s.map f).e '' realizationPolyhedron (s.map f).K P)
    {L : Type*} [TopologicalSpace L] {t : OrderedTriangulation L}
    (g : (s.restrict P hP A hA).ι ≃ t.ι)
    (hK : (s.restrict P hP A hA).K.toPreAbstractSimplicialComplex.map g.toEmbedding =
      t.K.toPreAbstractSimplicialComplex) (z : C) :
    PLHomeomorph.ofVertexEquiv (s := (s.map f).restrict P hP C hC) g hK z =
      PLHomeomorph.ofVertexEquiv (s := s.restrict P hP A hA) g hK
        ⟨f.symm z, (s.mem_iff_map_mem hA f hC _).mpr (by simp)⟩ := by
  refine t.e.symm.injective (Subtype.ext ?_)
  rw [PLHomeomorph.e_symm_ofVertexEquiv_apply_val, PLHomeomorph.e_symm_ofVertexEquiv_apply_val]
  refine congrArg _ (Finsupp.mapDomain_injective Subtype.val_injective
    ((restrict_e_symm_val (s.map f) hP hC z).trans ((?_ : _ = (s.e.symm (f.symm z)).val).trans
      (s.restrict_e_symm_val hP hA ⟨f.symm z, (s.mem_iff_map_mem hA f hC _).mpr (by simp)⟩).symm)))
  rw [map_e, Homeomorph.symm_trans_apply]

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
  simp [← coe_toHomeomorph_symm]

/-- The inverse of the restriction of a piecewise-linear homeomorphism `f` is the restriction of
the inverse of `f`. -/
theorem restrict_symm (f : PLHomeomorph s t) (h : ∀ x, f x ∈ C ↔ x ∈ A) :
    (f.restrict hP hA hR hC h).symm =
      f.symm.restrict hR hC hP hA fun y => by rw [← h, apply_symm_apply] := by
  ext; simp

end PLHomeomorph

end OrderedTriangulation

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.LowerSet
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.GlueStratum

/-!
# The vertices of the boundary of a triangulated face, identified by points

Let `X` be a cell, `D` a lower set of its strata, `s` a stratum, `T` a PL triangulation of the
face of `X` at `s` and `S` a PL triangulation of the union of the closed strata over `D`. Suppose
that for each proper stratum `t < ⊤` of the face we are given an equivalence `ρ t ht` from the
vertices of the subcomplex of `t` in `T` to those of the subcomplex of `t` in `S` which keeps
points: barycentric coordinates `w` on the vertices of the subcomplex of `t` in `T`, pushed
forward into `T` by the inclusion and into `S` along `ρ t ht`, give the same point of `X`.

Since a vertex of a triangulation is determined by the point of `X` that it gives, these
equivalences agree wherever two of them are defined, and so they assemble to one equivalence
`SymplecticGeometry.PLCell.PLTriangulation.glueVertexEquiv` from the vertices of the subcomplex of
`T` over the strata below the top of the face (the boundary of the face) to those of the
subcomplex of `S` over the strata below `s`. This is the identification of vertices along which
`SymplecticGeometry.PLCell.PLTriangulation.glue` glues `T` to `S`, in the step of Pardon's
induction that adds the closed stratum of `s`.

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.glueVertexEquiv`: the equivalence of vertices
  assembled from the `ρ t ht`.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.coe_glueVertexEquiv_apply`: on a vertex of the
  subcomplex of a proper stratum `t`, `glueVertexEquiv` is `ρ t ht`, whichever such `t` is taken.
* `SymplecticGeometry.PLCell.PLTriangulation.coe_e_vertex_glueVertexEquiv_apply`: a vertex and its
  image under `glueVertexEquiv` give the same point of `X`.
* `SymplecticGeometry.PLCell.PLTriangulation.coe_glueVertexEquiv_symm_apply`,
  `SymplecticGeometry.PLCell.PLTriangulation.coe_e_vertex_glueVertexEquiv_symm_apply`: the same
  for the inverse of `glueVertexEquiv` and the inverses `(ρ t ht).symm`.
* `SymplecticGeometry.PLCell.PLTriangulation.map_glueVertexEquiv_le`: when each `ρ t ht` carries
  faces to faces, so does `glueVertexEquiv`.
* `SymplecticGeometry.PLCell.PLTriangulation.e_eq_e_glueVertexEquiv`: when `T` is
  chain-stratified, barycentric coordinates that correspond under `glueVertexEquiv` give the same
  point of `X`.

These two are the hypotheses `hφ` and `he` of `SymplecticGeometry.PLCell.PLTriangulation.glueData`,
so that `glue` can be formed along `glueVertexEquiv`, as the `example` at the end of the file does.
The second needs `T` chain-stratified, as `glueData` does: then the subcomplex of the boundary of
the face is full, so a face of `T` spanned by vertices of the boundary lies in the subcomplex of a
single proper stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

namespace PLTriangulation

universe u

variable {X : PLCell.{u}} {D : LowerSet X.Idx} {s : X.Idx} {T : (X.face s).PLTriangulation}
  {S : X.LowerSetPLTriangulation D}

variable (ρ : ∀ t : (X.face s).Idx, t < ⊤ →
    ((T.subcomplex t).vertices ≃ (S.subcomplex t.val).vertices))
  (hρ : ∀ t ht (w : (T.subcomplex t).vertices →₀ ℝ) (x : Realization T.triangulation.K)
    (y : Realization S.triangulation.K),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v => (ρ t ht v : S.triangulation.ι)) w →
        (T.triangulation.e x).val = (S.triangulation.e y).val)

include hρ in
/-- A point-keeping equivalence `ρ t ht` sends a vertex to a vertex that gives the same point of
`X`. -/
theorem coe_e_vertex_eq_coe_e_vertex_apply {t : (X.face s).Idx} (ht : t < ⊤)
    (v : (T.subcomplex t).vertices) :
    (T.triangulation.e (vertex _ (v : T.triangulation.ι))).val =
      (S.triangulation.e (vertex _ (ρ t ht v : S.triangulation.ι))).val :=
  hρ t ht (Finsupp.single v 1) _ _ (by rw [vertex_val, Finsupp.mapDomain_single])
    (by rw [vertex_val, Finsupp.mapDomain_single])

include hρ in
/-- A point-keeping equivalence `(ρ t ht).symm` sends a vertex to a vertex that gives the same
point of `X`. -/
theorem coe_e_vertex_symm_apply_eq_coe_e_vertex {t : (X.face s).Idx} (ht : t < ⊤)
    (v : (S.subcomplex t.val).vertices) :
    (T.triangulation.e (vertex _ ((ρ t ht).symm v : T.triangulation.ι))).val =
      (S.triangulation.e (vertex _ (v : S.triangulation.ι))).val := by
  rw [coe_e_vertex_eq_coe_e_vertex_apply ρ hρ ht, Equiv.apply_symm_apply]

/-- The vertex of `S` that `ρ` assigns to a vertex of the boundary of the face, through the
subcomplex of a proper stratum chosen to contain it. -/
private def glueVertexEquivFun (v : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices) :
    (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices :=
  have h := T.mem_vertices_lowerSetSubcomplex_iff.mp v.property
  have ht := LowerSet.mem_Iio_iff.mp h.choose_spec.1
  let u := ρ h.choose ht ⟨v, h.choose_spec.2⟩
  ⟨u, S.mem_vertices_lowerSetSubcomplex_iff.mpr
    ⟨_, LowerSet.mem_Iio_iff.mpr (Subtype.coe_lt_coe.mpr ht), u.property⟩⟩

/-- The vertex of `T` that the inverses of `ρ` assign to a vertex of `S` over the strata below
`s`, through the subcomplex of a stratum below `s` chosen to contain it. -/
private def glueVertexEquivInvFun (v : (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices) :
    (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices :=
  have h := S.mem_vertices_lowerSetSubcomplex_iff.mp v.property
  have ht : (⟨h.choose, (LowerSet.mem_Iio_iff.mp h.choose_spec.1).le⟩ : (X.face s).Idx) < ⊤ :=
    Subtype.coe_lt_coe.mp (LowerSet.mem_Iio_iff.mp h.choose_spec.1)
  let u := (ρ _ ht).symm ⟨v, h.choose_spec.2⟩
  ⟨u, T.mem_vertices_lowerSetSubcomplex_iff.mpr ⟨_, LowerSet.mem_Iio_iff.mpr ht, u.property⟩⟩

include hρ in
/-- `glueVertexEquivFun` keeps points. -/
private theorem coe_e_vertex_glueVertexEquivFun
    (v : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices) :
    (S.triangulation.e (vertex _ (glueVertexEquivFun ρ v : S.triangulation.ι))).val =
      (T.triangulation.e (vertex _ (v : T.triangulation.ι))).val :=
  (coe_e_vertex_eq_coe_e_vertex_apply ρ hρ _ _).symm

include hρ in
/-- `glueVertexEquivInvFun` keeps points. -/
private theorem coe_e_vertex_glueVertexEquivInvFun
    (v : (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices) :
    (T.triangulation.e (vertex _ (glueVertexEquivInvFun ρ v : T.triangulation.ι))).val =
      (S.triangulation.e (vertex _ (v : S.triangulation.ι))).val :=
  coe_e_vertex_symm_apply_eq_coe_e_vertex ρ hρ _ _

/-- The **equivalence of vertices from the boundary of a triangulated face to a triangulated lower
set of strata, defined by points.** Given, for each proper stratum `t` of the face of `X` at `s`,
an equivalence `ρ t ht` from the vertices of the subcomplex of `t` in `T` to those of the
subcomplex of `t` in `S` that keeps points (`hρ`), this is the equivalence from the vertices of
the subcomplex of `T` over the strata below the top of the face to those of the subcomplex of `S`
over the strata below `s` that agrees with every `ρ t ht` (`coe_glueVertexEquiv_apply`). Two
vertices of a triangulation that give the same point are equal, so it is well defined. -/
def glueVertexEquiv :
    (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices ≃
      (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices where
  toFun := glueVertexEquivFun ρ
  invFun := glueVertexEquivInvFun ρ
  left_inv v := Subtype.ext <| T.triangulation.e_vertex_injective <| Subtype.val_injective <|
    (coe_e_vertex_glueVertexEquivInvFun ρ hρ _).trans (coe_e_vertex_glueVertexEquivFun ρ hρ v)
  right_inv v := Subtype.ext <| S.triangulation.e_vertex_injective <| Subtype.val_injective <|
    (coe_e_vertex_glueVertexEquivFun ρ hρ _).trans (coe_e_vertex_glueVertexEquivInvFun ρ hρ v)

/-- **A vertex and its image under `glueVertexEquiv` give the same point of `X`.** -/
theorem coe_e_vertex_glueVertexEquiv_apply
    (v : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices) :
    (S.triangulation.e (vertex _ (glueVertexEquiv ρ hρ v : S.triangulation.ι))).val =
      (T.triangulation.e (vertex _ (v : T.triangulation.ι))).val := by
  rw [glueVertexEquiv, Equiv.coe_fn_mk]
  exact coe_e_vertex_glueVertexEquivFun ρ hρ v

/-- **A vertex and its image under the inverse of `glueVertexEquiv` give the same point of
`X`.** -/
theorem coe_e_vertex_glueVertexEquiv_symm_apply
    (v : (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices) :
    (T.triangulation.e (vertex _ ((glueVertexEquiv ρ hρ).symm v : T.triangulation.ι))).val =
      (S.triangulation.e (vertex _ (v : S.triangulation.ι))).val := by
  rw [← coe_e_vertex_glueVertexEquiv_apply ρ hρ, Equiv.apply_symm_apply]

/-- **`glueVertexEquiv` agrees with each `ρ t ht`.** On a vertex `v` of the boundary of the face
that is a vertex of the subcomplex of a proper stratum `t`, `glueVertexEquiv` is `ρ t ht`, for
every such `t`: both give vertices of `S` at the point of `X` that `v` gives. -/
theorem coe_glueVertexEquiv_apply (v : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices)
    {t : (X.face s).Idx} (ht : t < ⊤) (hv : (v : T.triangulation.ι) ∈ (T.subcomplex t).vertices) :
    (glueVertexEquiv ρ hρ v : S.triangulation.ι) = ρ t ht ⟨v, hv⟩ :=
  S.triangulation.e_vertex_injective <| Subtype.val_injective <|
    (coe_e_vertex_glueVertexEquiv_apply ρ hρ v).trans <|
      coe_e_vertex_eq_coe_e_vertex_apply ρ hρ ht ⟨v, hv⟩

/-- **The inverse of `glueVertexEquiv` agrees with the inverse of each `ρ t ht`.** On a vertex `v`
of `S` over the strata below `s` that is a vertex of the subcomplex of a proper stratum `t` of the
face, the inverse of `glueVertexEquiv` is `(ρ t ht).symm`, for every such `t`. -/
theorem coe_glueVertexEquiv_symm_apply (v : (S.lowerSetSubcomplex (LowerSet.Iio s)).vertices)
    {t : (X.face s).Idx} (ht : t < ⊤)
    (hv : (v : S.triangulation.ι) ∈ (S.subcomplex t.val).vertices) :
    ((glueVertexEquiv ρ hρ).symm v : T.triangulation.ι) = (ρ t ht).symm ⟨v, hv⟩ :=
  T.triangulation.e_vertex_injective <| Subtype.val_injective <|
    (coe_e_vertex_glueVertexEquiv_symm_apply ρ hρ v).trans <|
      (coe_e_vertex_symm_apply_eq_coe_e_vertex ρ hρ ht ⟨v, hv⟩).symm

/-! ### The hypotheses of `glueData` -/

/-- **`glueVertexEquiv` carries faces to faces**, when each `ρ t ht` does: a face of the subcomplex
of `T` over the strata below the top of the face lies in the subcomplex of one proper stratum `t`,
where `glueVertexEquiv` is `ρ t ht`, so its image is a face of the subcomplex of `t` in `S`, which
lies in the subcomplex of `S` over the strata below `s`. This is the hypothesis `hφ` of
`glueData`. -/
theorem map_glueVertexEquiv_le
    (hρs : ∀ t ht, (T.subcomplex t).toComplexOnVertices.toPreAbstractSimplicialComplex.map
      (ρ t ht) ≤ (S.subcomplex t.val).toComplexOnVertices.toPreAbstractSimplicialComplex) :
    ((T.lowerSetSubcomplex (LowerSet.Iio ⊤)).toComplexOnVertices
        |>.toPreAbstractSimplicialComplex |>.map (glueVertexEquiv ρ hρ)) ≤
      ((S.lowerSetSubcomplex (LowerSet.Iio s)).toComplexOnVertices
        |>.toPreAbstractSimplicialComplex) := by
  rintro _ ⟨τ, hτ, rfl⟩
  rw [mem_faces, mem_toPreAbstractSimplicialComplex, mem_toComplexOnVertices_iff_image_mem,
    T.mem_lowerSetSubcomplex_iff] at hτ
  obtain ⟨t, ht, hτt⟩ := hτ
  have ht' : t < ⊤ := LowerSet.mem_Iio_iff.mp ht
  obtain ⟨τ', hτ', hτ'τ⟩ := exists_mem_toComplexOnVertices_map_eq hτt
  have hincl : (T.subcomplex t).vertices ⊆ (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices :=
    fun v hv => T.mem_vertices_lowerSetSubcomplex_iff.mpr ⟨t, ht, hv⟩
  -- `τ` is the image of `τ'`, as a set of vertices of the subcomplex over the strata below `⊤`.
  have hτ'' : τ'.image (Set.inclusion hincl) = τ := Finset.image_injective Subtype.val_injective <|
    by rw [Finset.image_image, Set.val_comp_inclusion, ← hτ'τ, Finset.map_eq_image,
      Function.Embedding.coe_subtype]
  have hmem := hρs t ht' ⟨τ', hτ', rfl⟩
  rw [mem_faces, mem_toPreAbstractSimplicialComplex, mem_toComplexOnVertices_iff_image_mem] at hmem
  rw [mem_faces, mem_toPreAbstractSimplicialComplex, mem_toComplexOnVertices_iff_image_mem,
    S.mem_lowerSetSubcomplex_iff]
  refine ⟨t.val, LowerSet.mem_Iio_iff.mpr (Subtype.coe_lt_coe.mpr ht'), ?_⟩
  rw [← hτ'', Finset.image_image, Finset.image_image]
  rw [Finset.image_image] at hmem
  convert hmem using 2
  exact funext fun v => coe_glueVertexEquiv_apply ρ hρ _ ht' v.property

/-- **Barycentric coordinates that correspond under `glueVertexEquiv` give the same point of `X`**,
when `T` is chain-stratified. The support of a point `x` of the realization of `T` with
coordinates `w` on the vertices of the boundary of the face is a face of `T` with all its vertices
in the subcomplex over the strata below `⊤`, which is full since `T` is chain-stratified; so it is
a face of the subcomplex of one proper stratum `t`. Then `w` comes from coordinates on the
vertices of that subcomplex, where `glueVertexEquiv` is `ρ t ht`, and `hρ` applies. This is the
hypothesis `he` of `glueData`. -/
theorem e_eq_e_glueVertexEquiv (hT : T.IsChainStratified)
    (w : (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices →₀ ℝ)
    (x : Realization T.triangulation.K) (y : Realization S.triangulation.K)
    (hx : x.val = Finsupp.mapDomain Subtype.val w)
    (hy : y.val = Finsupp.mapDomain (fun v => (glueVertexEquiv ρ hρ v : S.triangulation.ι)) w) :
    (T.triangulation.e x).val = (S.triangulation.e y).val := by
  have hsupp : x.val.support = w.support.image Subtype.val := by
    rw [hx, Finsupp.mapDomain_support_of_injective Subtype.val_injective]
  obtain ⟨t, ht, hxt⟩ := T.mem_lowerSetSubcomplex_iff.mp <|
    (hT.isFull_lowerSetSubcomplex _).mem (support_mem _ x) <| by
      rw [hsupp, Finset.coe_image]
      rintro _ ⟨v, -, rfl⟩
      exact v.property
  have ht' : t < ⊤ := LowerSet.mem_Iio_iff.mp ht
  have hincl : (T.subcomplex t).vertices ⊆ (T.lowerSetSubcomplex (LowerSet.Iio ⊤)).vertices :=
    fun v hv => T.mem_vertices_lowerSetSubcomplex_iff.mpr ⟨t, ht, hv⟩
  -- The coordinates `w` are supported on the vertices of the subcomplex of `t`.
  have hw := Finsupp.mapDomain_comapDomain _ (Set.inclusion_injective hincl) w fun v hv =>
    ⟨⟨v, coe_subset_vertices hxt (by rw [hsupp]; exact Finset.mem_image_of_mem _ hv)⟩,
      Subtype.ext (Set.coe_inclusion hincl _)⟩
  refine hρ t ht' (Finsupp.comapDomain _ w (Set.inclusion_injective hincl).injOn) x y ?_ ?_
  · rw [hx]
    conv_lhs => rw [← hw]
    rw [← Finsupp.mapDomain_comp, Set.val_comp_inclusion]
  · rw [hy]
    conv_lhs => rw [← hw]
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _)
      (funext fun v => coe_glueVertexEquiv_apply ρ hρ _ ht' v.property)

/-- The PL triangulation of the union of the closed strata over `LowerSet.Iic s ⊔ D` glued from a
chain-stratified `T` and `S` along `glueVertexEquiv`. -/
example (hs : s ∉ D) (hD : ∀ t < s, t ∈ D) (hT : T.IsChainStratified)
    (hρs : ∀ t ht, (T.subcomplex t).toComplexOnVertices.toPreAbstractSimplicialComplex.map
      (ρ t ht) ≤ (S.subcomplex t.val).toComplexOnVertices.toPreAbstractSimplicialComplex) :
    X.LowerSetPLTriangulation (LowerSet.Iic s ⊔ D) :=
  glue hs hD hT (map_glueVertexEquiv_le ρ hρ hρs) (e_eq_e_glueVertexEquiv ρ hρ hT)

end PLTriangulation

end PLCell

end SymplecticGeometry

end

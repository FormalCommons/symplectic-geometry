/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.LowerSet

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

end PLTriangulation

end PLCell

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.Topology.Homeomorph.Cast
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
import SymplecticGeometry.Topology.Homeomorph.SubtypeUniv

/-!
# Realizations of a complex relabelled along an equivalence of vertices

For the image `AbstractSimplicialComplex.mapEquiv K e` of an abstract simplicial complex `K` on
`ι` under an equivalence `e : ι ≃ κ`,
the homeomorphism `AbstractSimplicialComplex.realizationMapEquiv K e` of realizations pushes
barycentric coordinates forward along `e`, and its inverse pulls them back.

## Main definitions

* `AbstractSimplicialComplex.realizationMapEquiv`: the homeomorphism of realizations that pushes
  barycentric coordinates forward along the equivalence.
* `AbstractSimplicialComplex.realizationEquivOfMapEq`: the same homeomorphism onto the realization
  of a complex `L` that is only known to be equal to the image of `K`.

## Implementation notes

`realizationMapEquiv` is Tau Ceti's `PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`
for an equivalence, followed by the identification of the polyhedron of the whole image complex
with its realization, as in the proof of Tau Ceti's `TauCeti.IsTriangulable.lift_of_compactSpace`.
`realizationEquivOfMapEq` is built in the same way, with `Homeomorph.subtypeUnivEquiv` for that
identification.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq κ] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ)

/-- The homeomorphism from the realization of `K` onto that of its image under an equivalence `e`
of vertices: it pushes barycentric coordinates forward along `e`
(`AbstractSimplicialComplex.realizationMapEquiv_apply_val`), and its inverse pulls them back
(`AbstractSimplicialComplex.realizationMapEquiv_symm_apply_val`). -/
def realizationMapEquiv : Realization K ≃ₜ Realization (K.mapEquiv e) :=
  (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (L := K.mapEquiv e)
    (R := (K.mapEquiv e).toPreAbstractSimplicialComplex) e.toEmbedding
    (K.toPreAbstractSimplicialComplex_mapEquiv e).symm rfl le_rfl).trans
    ((Homeomorph.setCongr (s := {y : Realization (K.mapEquiv e) |
        y.val.support ∈ (K.mapEquiv e).toPreAbstractSimplicialComplex}) (t := univ)
      (Set.eq_univ_of_forall (support_mem (K.mapEquiv e)))).trans (Homeomorph.Set.univ _))

/-- The homeomorphism `realizationMapEquiv K e` pushes barycentric coordinates forward
along `e`. -/
@[simp]
theorem realizationMapEquiv_apply_val (x : Realization K) :
    (K.realizationMapEquiv e x).val = Finsupp.mapDomain e x.val := by
  -- The set-congruence transports do not move the underlying point.
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
    (L := K.mapEquiv e) e.toEmbedding (K.toPreAbstractSimplicialComplex_mapEquiv e).symm rfl
    le_rfl x

/-- The inverse of `realizationMapEquiv K e` pulls barycentric coordinates back along `e`. -/
@[simp]
theorem realizationMapEquiv_symm_apply_val (y : Realization (K.mapEquiv e)) :
    ((K.realizationMapEquiv e).symm y).val =
      Finsupp.comapDomain e y.val e.injective.injOn := by
  -- The set-congruence transports do not move the underlying point.
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val
    (L := K.mapEquiv e) e.toEmbedding (K.toPreAbstractSimplicialComplex_mapEquiv e).symm rfl
    le_rfl _

/-- Tau Ceti's `Homeomorph.cast` between the realizations of two equal complexes on the same
vertex type keeps barycentric coordinates. -/
@[simp]
theorem realization_cast_apply_val {K K' : AbstractSimplicialComplex ι} (h : K = K')
    (x : Realization K) : (Homeomorph.cast (fun K => Realization K) h x).val = x.val := by
  subst h
  simp

variable {K e} {L : AbstractSimplicialComplex κ}

/-- The homeomorphism from the realization of `K` onto that of a complex `L` on `κ` whose
underlying precomplex is the image of that of `K` under an equivalence `e` of vertices: it pushes
barycentric coordinates forward along `e`
(`AbstractSimplicialComplex.realizationEquivOfMapEq_apply_val`), and its inverse pulls them back
(`AbstractSimplicialComplex.realizationEquivOfMapEq_symm_apply_val`). -/
def realizationEquivOfMapEq
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex) :
    Realization K ≃ₜ Realization L :=
  (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph e.toEmbedding h rfl
    le_rfl).trans (Homeomorph.subtypeUnivEquiv (support_mem L))

/-- The homeomorphism `realizationEquivOfMapEq h` pushes barycentric coordinates forward
along `e`. -/
@[simp]
theorem realizationEquivOfMapEq_apply_val
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex)
    (x : Realization K) :
    (realizationEquivOfMapEq h x).val = Finsupp.mapDomain e x.val := by
  rw [realizationEquivOfMapEq, Homeomorph.trans_apply, Homeomorph.subtypeUnivEquiv_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val e.toEmbedding h rfl
    le_rfl x

/-- The inverse of `realizationEquivOfMapEq h` pulls barycentric coordinates back along `e`. -/
@[simp]
theorem realizationEquivOfMapEq_symm_apply_val
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex)
    (y : Realization L) :
    ((realizationEquivOfMapEq h).symm y).val = Finsupp.comapDomain e y.val e.injective.injOn := by
  rw [realizationEquivOfMapEq, Homeomorph.symm_trans_apply,
    Homeomorph.subtypeUnivEquiv_symm_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val e.toEmbedding h
    rfl le_rfl _

end AbstractSimplicialComplex

end

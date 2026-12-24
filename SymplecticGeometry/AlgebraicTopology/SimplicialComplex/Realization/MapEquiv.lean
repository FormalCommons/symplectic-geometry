/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.Topology.Homeomorph.Cast
import SymplecticGeometry.Topology.Homeomorph.SubtypeUniv

/-!
# Relabelling an abstract simplicial complex along an equivalence of vertices

The image `AbstractSimplicialComplex.mapEquiv K e` of an abstract simplicial complex `K` on `ι`
under an equivalence `e : ι ≃ κ` is an abstract simplicial complex on `κ`: its faces are the
images of the faces of `K`, and every singleton of `κ` is the image of a singleton of `ι`. The
homeomorphism `AbstractSimplicialComplex.realizationMapEquiv K e` of realizations pushes
barycentric coordinates forward along `e`, and its inverse pulls them back.

## Main definitions

* `AbstractSimplicialComplex.mapEquiv`: the image of a complex under an equivalence of vertices.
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

/-- The image of an abstract simplicial complex `K` on `ι` under an equivalence `e : ι ≃ κ`: its
faces are the images under `e` of the faces of `K`. -/
def mapEquiv : AbstractSimplicialComplex κ :=
  { K.toPreAbstractSimplicialComplex.map e with
    singleton_mem v := PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨{e.symm v}, K.singleton_mem _, by simp⟩ }

/-- The underlying precomplex of the image of `K` under `e` is the image of that of `K`. -/
theorem toPreAbstractSimplicialComplex_mapEquiv :
    (K.mapEquiv e).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.map e :=
  (rfl)

/-- A finite set is a face of the image of `K` under `e` exactly when it is the image of a face
of `K`. -/
theorem mem_mapEquiv_iff {σ : Finset κ} : σ ∈ K.mapEquiv e ↔ ∃ τ ∈ K, τ.image e = σ :=
  Iff.rfl

/-- The image under `e` of a finite set is a face of the image of `K` under `e` exactly when the
set is a face of `K`. -/
@[simp]
theorem image_mem_mapEquiv_iff {τ : Finset ι} : τ.image e ∈ K.mapEquiv e ↔ τ ∈ K :=
  PreAbstractSimplicialComplex.image_mem_map_iff e.injective

/-- The homeomorphism from the realization of `K` onto that of its image under an equivalence `e`
of vertices: it pushes barycentric coordinates forward along `e`
(`AbstractSimplicialComplex.realizationMapEquiv_apply_val`), and its inverse pulls them back
(`AbstractSimplicialComplex.realizationMapEquiv_symm_apply_val`). -/
def realizationMapEquiv : Realization K ≃ₜ Realization (K.mapEquiv e) :=
  (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (L := K.mapEquiv e)
    (R := (K.mapEquiv e).toPreAbstractSimplicialComplex) e.toEmbedding rfl rfl le_rfl).trans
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
    (L := K.mapEquiv e) e.toEmbedding rfl rfl le_rfl x

/-- The inverse of `realizationMapEquiv K e` pulls barycentric coordinates back along `e`. -/
@[simp]
theorem realizationMapEquiv_symm_apply_val (y : Realization (K.mapEquiv e)) :
    ((K.realizationMapEquiv e).symm y).val =
      Finsupp.comapDomain e y.val e.injective.injOn := by
  -- The set-congruence transports do not move the underlying point.
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val
    (L := K.mapEquiv e) e.toEmbedding rfl rfl le_rfl _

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

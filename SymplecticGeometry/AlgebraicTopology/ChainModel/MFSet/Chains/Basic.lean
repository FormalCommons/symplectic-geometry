/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family

/-!
# Chains of an MF-set on a space

For an MF-set `Y` and a topological space `X`, the chains of `Y` on `X` in degree `n` are generated
by the pairs `(i, σ)` of an index `i` of `Y` whose cell has a greatest stratum of dimension `n` and
a continuous map `σ : Y.cell i → X` [Pardon2016, §8.7.1]. The summand of such a generator is the
orientation module of the greatest stratum of `Y.cell i`, a free `ℤ`-module of rank one, and there
is no quotient by isomorphisms of cells: an isomorphism that reverses the orientation and fixes a
generator would make it a torsion element.

The face of a generator `(i, σ)` at a stratum `t` of `Y.cell i` is the generator with index
`Y.faceIdx i t` and with the map `σ` read on the face at `t`, through the inverse of the face
identification `Y.faceIso i t`. So the continuous maps from the cells of `Y` to `X` form a family
over `Y`, `SymplecticGeometry.MFSet.cellMapFamily`: its two laws are the two axioms of the face
identifications on points, `SymplecticGeometry.MFSet.inv_faceIso_top_apply_coe` and
`SymplecticGeometry.MFSet.inv_faceIso_inv_faceIso_apply_coe_of_eq`. The complex of chains of `Y` on
`X` with coefficients in a commutative ring `R`, `SymplecticGeometry.MFSet.chains`, is the complex
of chains of that family, `SymplecticGeometry.MFSet.Family.chains`: its generators, its
differential, the proof that the differential squares to zero, and the complex over `ℤ` of which
it is the base change are those of
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family`.

The functoriality of the chains in continuous maps of the space is in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`, and their functoriality in
morphisms of MF-sets in `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward`.

## Main definitions

* `SymplecticGeometry.MFSet.cellMapFamily`: the family of continuous maps from the cells of an
  MF-set to a space.
* `SymplecticGeometry.MFSet.chains`: the complex of chains of an MF-set on a space, with
  coefficients in a commutative ring `R`.

## Main results

* `SymplecticGeometry.MFSet.cellMapFamily_res_apply`: the restriction of a map to a face, on
  points.
* `SymplecticGeometry.MFSet.CellMapFamily.generator_ext`: generators are equal when their indices
  agree and their maps agree through the isomorphism `eqToHom` of cells along that equality.
* `SymplecticGeometry.MFSet.CellMapFamily.faceAt_val_apply`,
  `SymplecticGeometry.MFSet.CellMapFamily.face_val_apply`,
  `SymplecticGeometry.MFSet.CellMapFamily.face_face_val_apply`: the maps of the faces of a
  generator, and of a face of a face, on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v w

namespace MFSet

variable {Y : MFSet.{u}} {X : Type v} [TopologicalSpace X]

/-- A continuous map from the cell of `i` to `X`, cast along an equality `i = j` of indices, is
`τ` when it agrees with `τ` through the isomorphism `eqToHom` of cells along that equality. -/
theorem cast_continuousMap_eq_iff {i j : Y.ι} (h : i = j) (σ : C(Y.cell i, X))
    (τ : C(Y.cell j, X)) :
    cast (congrArg (fun k => C(Y.cell k, X)) h) σ = τ ↔
      ∀ x, σ x = τ (ConcreteCategory.hom (eqToHom (congrArg Y.cell h)) x) := by
  subst h
  simp only [cast_eq, eqToHom_refl, CategoryTheory.id_apply, ContinuousMap.ext_iff]

variable (Y X) in
/-- The **family of continuous maps** from the cells of an MF-set `Y` to a space `X`: over an
index `i`, the continuous maps `Y.cell i → X`, restricted to the face at a stratum `t` through the
inverse of the face identification `Y.faceIso i t`. Its complex of chains is the complex of chains
of `Y` on `X`, `SymplecticGeometry.MFSet.chains`.

It is reducible, so that an element of the family over an index is a continuous map from its cell
when instances are found and implicit arguments are unified. -/
@[expose, reducible]
def cellMapFamily : Y.Family where
  obj i := C(Y.cell i, X)
  res i t σ := ⟨fun x => σ (inv (Y.faceIso i t) x).val,
    σ.continuous.comp (continuous_subtypeVal.comp
      (map_continuous (ConcreteCategory.hom (inv (Y.faceIso i t)))))⟩
  cast_res_top i σ := (cast_continuousMap_eq_iff (Y.faceIdx_top i) _ σ).mpr fun x =>
    congrArg σ (Y.inv_faceIso_top_apply_coe i x)
  cast_res_res i s u σ := (cast_continuousMap_eq_iff (Y.faceIdx_faceIdx i s u) _ _).mpr fun x =>
    congrArg σ (Y.inv_faceIso_inv_faceIso_apply_coe_of_eq rfl rfl (Y.faceIdx_faceIdx i s u) x)

/-- The type of the family of continuous maps over an index is that of the continuous maps from
its cell. -/
theorem cellMapFamily_obj (i : Y.ι) : (Y.cellMapFamily X).obj i = C(Y.cell i, X) :=
  (rfl)

/-- The restriction of a map of the family of continuous maps to the face at `t`, on points: the
map, read through the inverse of the face identification `Y.faceIso i t`. -/
@[simp]
theorem cellMapFamily_res_apply (i : Y.ι) (t : (Y.cell i).Idx) (σ : C(Y.cell i, X))
    (x : Y.cell (Y.faceIdx i t)) :
    (Y.cellMapFamily X).res i t σ x = σ (inv (Y.faceIso i t) x).val :=
  (rfl)

namespace CellMapFamily

/-- Two generators of the chains of an MF-set on a space are equal when their indices agree and
their maps agree through the isomorphism `eqToHom` of cells along that equality. -/
theorem generator_ext {n : ℕ} {g g' : (Y.cellMapFamily X).Generator n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.val x = g'.val (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x)) :
    g = g' :=
  Family.Generator.ext hidx ((cast_continuousMap_eq_iff hidx _ _).mpr hmap)

/-- The inclusions of the summands of two generators of the chains of an MF-set on a space whose
indices agree and whose maps agree through the isomorphism `eqToHom` of cells along that equality
differ by the transport of orientations along that isomorphism. -/
theorem intChainsLof_eq_of_idx_eq {n : ℕ} {g g' : (Y.cellMapFamily X).Generator n}
    (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.val x = g'.val (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x))
    (z : (Y.cell g.idx).orientation ⊤) :
    Family.intChainsLof g z =
      Family.intChainsLof g'
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hidx) : Y.cell g.idx ⟶ _)
          (PLCell.Iso.idxIso _).map_top z) :=
  Family.intChainsLof_eq_of_idx_eq hidx ((cast_continuousMap_eq_iff hidx _ _).mpr hmap) z

/-- The inclusions over `R` of the summands of two generators of the chains of an MF-set on a
space whose indices agree and whose maps agree through the isomorphism `eqToHom` of cells along
that equality differ by the base change of the transport of orientations along that
isomorphism. -/
theorem chainsLof_eq_of_idx_eq {R : Type w} [CommRing R] {n : ℕ}
    {g g' : (Y.cellMapFamily X).Generator n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.val x = g'.val (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x)) :
    Family.chainsLof R g = Family.chainsLof R g' ∘ₗ
      (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hidx) : Y.cell g.idx ⟶ _)
        (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R :=
  Family.chainsLof_eq_of_idx_eq hidx ((cast_continuousMap_eq_iff hidx _ _).mpr hmap)

/-- The map of the face of a generator at `t`, on points: the map of the generator, read through
the inverse of the face identification at `t`.

It is a `simp` lemma that applies before `simp` visits the face, since
`SymplecticGeometry.MFSet.Family.Generator.faceAt_val` would otherwise rewrite its element first. -/
@[simp↓]
theorem faceAt_val_apply {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (t : (Y.cell g.idx).Idx) (ht : (Y.cell g.idx).dim t = n) (x : Y.cell (Y.faceIdx g.idx t)) :
    (g.faceAt t ht).val x = g.val (inv (Y.faceIso g.idx t) x).val :=
  (rfl)

/-- The map of the face of a generator at a stratum `s` of codimension one, on points: the map of
the generator, read through the inverse of the face identification at `s`. Like
`SymplecticGeometry.MFSet.CellMapFamily.faceAt_val_apply`, it applies before `simp` visits the
face. -/
@[simp↓]
theorem face_val_apply {n : ℕ} (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (x : Y.cell (Y.faceIdx g.idx s)) :
    (g.face s hs).val x = g.val (inv (Y.faceIso g.idx s) x).val :=
  (rfl)

/-- The map of a face of a face of a generator: for a stratum `u` of the face at `s` of the cell
of `g`, the map of the face of `g.face s hs` at the image of `u` under `Y.faceIso g.idx s` is
that of the face of `g` at `u.val`, through the isomorphism `eqToHom` of cells along
`SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
theorem face_face_val_apply {n : ℕ} (g : (Y.cellMapFamily X).Generator (n + 2))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (u : ((Y.cell g.idx).face s).Idx)
    (hu : (Y.cell (Y.faceIdx g.idx s)).dim ⊤ =
      (Y.cell (Y.faceIdx g.idx s)).dim ((Y.faceIso g.idx s).idxIso u) + 1)
    (ht : (Y.cell g.idx).dim u.val = n) (x : Y.cell (Y.faceIdx _ ((Y.faceIso g.idx s).idxIso u))) :
    ((g.face s hs).face ((Y.faceIso g.idx s).idxIso u) hu).val x =
      (g.faceAt u.val ht).val
        (ConcreteCategory.hom (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx g.idx s u))) x) :=
  (cast_continuousMap_eq_iff (Y.faceIdx_faceIdx g.idx s u) _ _).mp
    (g.cast_face_face_val s hs u hu ht) x

end CellMapFamily

variable (Y X) in
/-- The **complex of chains** of an MF-set `Y` on a space `X`, with coefficients in a commutative
ring `R`: the complex of chains `SymplecticGeometry.MFSet.Family.chains` of the family of continuous
maps `SymplecticGeometry.MFSet.cellMapFamily`. In degree `n` it is `R ⊗[ℤ]` the direct sum, over
the generators of degree `n`, of the orientation modules of the greatest strata of their cells,
and its differential sends a generator to the sum of its faces at the strata of codimension one of
its cell, through the coefficients `SymplecticGeometry.MFSet.faceCoeff`.

It is reducible, so that the API of `SymplecticGeometry.MFSet.Family.chains` applies to it. -/
abbrev chains (R : Type w) [CommRing R] : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  (Y.cellMapFamily X).chains R

end MFSet

end SymplecticGeometry

end

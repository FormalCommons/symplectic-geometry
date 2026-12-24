/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex

/-!
# A small family of cells representing every cell

The cells of a universe `u` form a type `PLCell.{u} : Type (u + 1)`, but up to isomorphism there
are only a set of them, indexed by a type in `Type u`. A cell has finitely many vertices and
finitely many strata, so numbering them by `Fin n` and `Fin m` turns the order of the strata and
the subcomplexes of the strata into data on `Fin m` and `Finset (Fin n)`: the
**combinatorial type** of the cell (`SymplecticGeometry.PLCell.combinatorialType`), an element of
a type in `Type`. Two cells with the same combinatorial type are isomorphic: the numberings give
an equivalence of the vertices and an order isomorphism of the strata that match the
subcomplexes, and these give an isomorphism of cells
(`SymplecticGeometry.PLCell.Iso.ofVertexEquiv`). The triangulating complex need not be recorded,
since it is the subcomplex of the greatest stratum.

Choosing one cell of each combinatorial type that occurs gives a family
`SymplecticGeometry.PLCell.representative` of cells, indexed by
`SymplecticGeometry.PLCell.Representative.{u} : Type u`, such that every cell of `PLCell.{u}` is
isomorphic to one of its members (`SymplecticGeometry.PLCell.exists_nonempty_iso_representative`).
This is what lets saturation, which asks for an extension along every cell, be reached by
attaching cells from a family indexed by a type in `Type u`.

## Main definitions

* `SymplecticGeometry.PLCell.CombinatorialType`: the type of combinatorial types of cells.
* `SymplecticGeometry.PLCell.combinatorialTypeOfEquiv`: the combinatorial type of a cell read
  through given numberings of its vertices and strata.
* `SymplecticGeometry.PLCell.combinatorialType`: the combinatorial type of a cell, read through
  chosen numberings.
* `SymplecticGeometry.PLCell.Representative`, `SymplecticGeometry.PLCell.representative`: the
  family of cells, one of each combinatorial type that occurs.

## Main results

* `SymplecticGeometry.PLCell.nonempty_iso_of_combinatorialType_eq`: cells with the same
  combinatorial type are isomorphic.
* `SymplecticGeometry.PLCell.exists_nonempty_iso_representative`: every cell is isomorphic to a
  member of the family.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

namespace SymplecticGeometry

namespace PLCell

universe u

open CategoryTheory

/-- The type of **combinatorial types** of cells: numbers `n` of vertices and `m` of strata, a
relation on `Fin m`, read as the order of the strata, and for each `i : Fin m` a predicate on
finite sets of vertices `Finset (Fin n)`, read as the subcomplex of the stratum `i`. -/
abbrev CombinatorialType : Type :=
  Σ n m : ℕ, (Fin m → Fin m → Prop) × (Fin m → Finset (Fin n) → Prop)

variable (X : PLCell.{u})

/-- The combinatorial type of a cell `X` read through a numbering `e` of its vertices and a
numbering `f` of its strata: the order of the strata and their subcomplexes, carried to `Fin m`
and `Finset (Fin n)`. -/
def combinatorialTypeOfEquiv {n m : ℕ} (e : X.triangulation.ι ≃ Fin n) (f : X.Idx ≃ Fin m) :
    CombinatorialType :=
  ⟨n, m, fun i j => f.symm i ≤ f.symm j,
    fun i σ => σ.map e.symm.toEmbedding ∈ X.subcomplex (f.symm i)⟩

theorem combinatorialTypeOfEquiv_def {n m : ℕ} (e : X.triangulation.ι ≃ Fin n)
    (f : X.Idx ≃ Fin m) :
    X.combinatorialTypeOfEquiv e f = ⟨n, m, fun i j => f.symm i ≤ f.symm j,
      fun i σ => σ.map e.symm.toEmbedding ∈ X.subcomplex (f.symm i)⟩ :=
  (rfl)

variable {X} {Y : PLCell.{u}}

/-- Two cells whose combinatorial types, read through some numberings of their vertices and
strata, agree are isomorphic. -/
theorem nonempty_iso_of_combinatorialTypeOfEquiv_eq {n m n' m' : ℕ}
    (e : X.triangulation.ι ≃ Fin n) (f : X.Idx ≃ Fin m) (e' : Y.triangulation.ι ≃ Fin n')
    (f' : Y.Idx ≃ Fin m')
    (hXY : X.combinatorialTypeOfEquiv e f = Y.combinatorialTypeOfEquiv e' f') :
    Nonempty (X ≅ Y) := by
  rw [combinatorialTypeOfEquiv_def, combinatorialTypeOfEquiv_def] at hXY
  obtain ⟨rfl, hXY⟩ := Sigma.mk.inj_iff.mp hXY
  obtain ⟨rfl, hXY⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hXY)
  obtain ⟨hle, hsub⟩ := Prod.mk.inj (eq_of_heq hXY)
  let h : X.Idx ≃o Y.Idx :=
    { toEquiv := f.trans f'.symm
      map_rel_iff' := fun {a b} => by
        simpa using (congrFun (congrFun hle (f a)) (f b)).symm.to_iff }
  refine ⟨asIso (Iso.ofVertexEquiv (e.trans e'.symm) h fun s σ => ?_)⟩
  have := (congrFun (congrFun hsub (f s)) (σ.map e.toEmbedding)).to_iff
  rw [Equiv.trans_toEmbedding, ← Finset.map_map]
  simpa [h, Finset.map_map] using this.symm

/-- The **combinatorial type** of a cell: the order of its strata and their subcomplexes, carried
to `Fin m` and `Finset (Fin n)` through chosen numberings of its `n` vertices and `m` strata. -/
def combinatorialType (X : PLCell.{u}) : CombinatorialType :=
  X.combinatorialTypeOfEquiv (Finite.equivFin _) (Finite.equivFin _)

theorem combinatorialType_def (X : PLCell.{u}) :
    X.combinatorialType = X.combinatorialTypeOfEquiv (Finite.equivFin _) (Finite.equivFin _) :=
  (rfl)

/-- Cells with the same combinatorial type are isomorphic. -/
theorem nonempty_iso_of_combinatorialType_eq (hXY : X.combinatorialType = Y.combinatorialType) :
    Nonempty (X ≅ Y) :=
  nonempty_iso_of_combinatorialTypeOfEquiv_eq _ _ _ _ hXY

/-- The index type of the representing family of cells of `PLCell.{u}`: the combinatorial types
of cells of `PLCell.{u}`, lifted to `Type u`. -/
abbrev Representative : Type u :=
  ULift.{u} (Set.range combinatorialType.{u})

/-- The member of the representing family at `s`: a cell of `PLCell.{u}` with the combinatorial
type `s`, chosen among those that have it. -/
def representative (s : Representative.{u}) : PLCell.{u} :=
  s.down.property.choose

/-- The member of the representing family at `s` has the combinatorial type `s`. -/
theorem combinatorialType_representative (s : Representative.{u}) :
    (representative s).combinatorialType = s.down.val :=
  s.down.property.choose_spec

/-- Every cell of `PLCell.{u}` is isomorphic to a member of the representing family, the one at
its own combinatorial type. -/
theorem exists_nonempty_iso_representative (X : PLCell.{u}) :
    ∃ s : Representative.{u}, Nonempty (X ≅ representative s) :=
  ⟨⟨X.combinatorialType, X, rfl⟩, nonempty_iso_of_combinatorialType_eq
    (combinatorialType_representative ⟨X.combinatorialType, X, rfl⟩).symm⟩

end PLCell

end SymplecticGeometry

end

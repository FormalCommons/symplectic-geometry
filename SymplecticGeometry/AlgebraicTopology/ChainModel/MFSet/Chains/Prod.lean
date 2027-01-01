/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Prod

/-!
# Products of generators of the chains of MF-sets

The continuous maps from the cells of an MF-set `Y` to a space `X` and from those of `Y'` to `X'`
have a pairing `SymplecticGeometry.MFSet.cellMapPairing` into the continuous maps from the cells of
the product of MF-sets `Y.prod Y'` to `X × X'`: it sends `σ` and `τ` to `σ.prodMap τ`, since the
points of a product cell are the pairs of points of the two cells. Its restriction to a face is the
product of the restrictions, since the face identification of `Y.prod Y'` is `PLCell.faceProdIso`
followed by the product of the face identifications.

For generators `g` of degree `m` of the chains of `Y` on `X` and `g'` of degree `n` of the chains
of `Y'` on `X'`, the product `SymplecticGeometry.MFSet.CellMapFamily.prod g g'` is their product
under this pairing (`SymplecticGeometry.MFSet.Family.Pairing.prod`): the generator of degree
`m + n` of the chains of `Y.prod Y'` on `X × X'` with index `(g.idx, g'.idx)` and map
`Prod.map g.val g'.val` on the product cell [Pardon2016, §8.7.1]. This is the generator-level part
of the cross product of chains. Its faces and the Leibniz rule for its differential are the cases
of this pairing of `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod` and
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`.

## Main definitions

* `SymplecticGeometry.MFSet.cellMapPairing`: the pairing of the families of continuous maps.
* `SymplecticGeometry.MFSet.CellMapFamily.prod`: the product of generators.

## Main results

* `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod`,
  `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod_left`,
  `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod_right`: the faces of a product of
  generators.
* `SymplecticGeometry.MFSet.intDifferential_intChainsLof_cast_prod`: the Leibniz rule for the
  differential of a product of generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

variable {Y Y' : MFSet.{u}} {X : Type v} {X' : Type w} [TopologicalSpace X] [TopologicalSpace X']

variable (Y Y' X X') in
/-- The **pairing of the families of continuous maps** from the cells of `Y` to `X` and from those
of `Y'` to `X'` into the family of continuous maps from the cells of `Y.prod Y'` to `X × X'`: it
sends `σ` and `τ` to the map `(x, x') ↦ (σ x, τ x')` on the product cell.

The body is exposed, so that the map of a product of generators is `ContinuousMap.prodMap` by
definition. -/
@[expose]
def cellMapPairing :
    (Y.cellMapFamily X).Pairing (Y'.cellMapFamily X') ((Y.prod Y').cellMapFamily (X × X')) where
  pair σ τ := σ.prodMap τ
  res_pair i j s t σ τ := ContinuousMap.ext fun x => by
    -- The points of the cell of the face index of `(i, j)` are pairs by definition.
    rw [cellMapFamily_res_apply, prod_faceIso, IsIso.inv_comp, ConcreteCategory.comp_apply,
      PLCell.inv_faceProdIso_apply_coe, PLCell.Iso.inv_prod, PLCell.Iso.hom_prod_apply]
    exact congrArg₂ Prod.mk (congrArg σ (Y.cellFaceMap_apply i s x.1).symm)
      (congrArg τ (Y'.cellFaceMap_apply j t x.2).symm)

/-- The pairing of the families of continuous maps sends `σ` and `τ` to `σ.prodMap τ`. -/
@[simp]
theorem cellMapPairing_pair {i : Y.ι} {j : Y'.ι} (σ : (Y.cellMapFamily X).obj i)
    (τ : (Y'.cellMapFamily X').obj j) :
    (cellMapPairing Y Y' X X').pair σ τ = σ.prodMap τ :=
  (rfl)

namespace CellMapFamily

/-- The **product of generators** `g` of degree `m` of the chains of `Y` on `X` and `g'` of degree
`n` of the chains of `Y'` on `X'`: their product under `SymplecticGeometry.MFSet.cellMapPairing`,
the generator of degree `m + n` of the chains of the product of MF-sets `Y.prod Y'` on `X × X'`
with index `(g.idx, g'.idx)`, whose map sends a point `(x, x')` of the product cell to
`(g.val x, g'.val x')`.

The body is exposed and `implicit_reducible`, as for `SymplecticGeometry.MFSet.Family.Pairing.prod`,
so that the cell of its index is the product cell when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prod {m n : ℕ} (g : (Y.cellMapFamily X).Generator m) (g' : (Y'.cellMapFamily X').Generator n) :
    ((Y.prod Y').cellMapFamily (X × X')).Generator (m + n) :=
  (cellMapPairing Y Y' X X').prod g g'

/-- The product of generators is their product under the pairing of the families of continuous
maps. -/
theorem prod_def {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n) :
    prod g g' = (cellMapPairing Y Y' X X').prod g g' :=
  (rfl)

/-- The index of a product of generators is the pair of their indices. -/
@[simp]
theorem prod_idx {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n) :
    (prod g g').idx = (g.idx, g'.idx) :=
  (rfl)

/-- The map of a product of generators sends a point of the product cell to the pair of the
images of its coordinates. -/
-- The coercion is stated at `C((Y.prod Y').cell (prod g g').idx, X × X')`, the form to which
-- `simp` puts the type `((Y.prod Y').cellMapFamily (X × X')).obj (prod g g').idx` (see
-- `SymplecticGeometry.MFSet.cellMapFamily`), and the point is typed there too. So
-- `simp only [prod_val_apply]` closes its own statement and also fires on `(prod g g').val x` as
-- written, also for `x : (Y.cell g.idx).prod (Y'.cell g'.idx)`.
@[simp]
theorem prod_val_apply {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n) (x : (Y.prod Y').cell (prod g g').idx) :
    DFunLike.coe (F := C((Y.prod Y').cell (prod g g').idx, X × X')) (prod g g').val x =
      (g.val x.1, g'.val x.2) :=
  (rfl)

example {m n : ℕ} (g : (Y.cellMapFamily X).Generator m) (g' : (Y'.cellMapFamily X').Generator n)
    (x : (Y.cell g.idx).prod (Y'.cell g'.idx)) :
    (prod g g').val x = (g.val x.1, g'.val x.2) := by
  simp only [prod_val_apply]

/-- The face of a product of generators at a stratum `(s, t)` of the product cell is the product
of the faces of the generators at `s` and at `t`. -/
theorem faceAt_prod {m n k l : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n)
    (s : (Y.cell g.idx).Idx) (t : (Y'.cell g'.idx).Idx) (hs : (Y.cell g.idx).dim s = k)
    (ht : (Y'.cell g'.idx).dim t = l) :
    (prod g g').faceAt ((s, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) hs ht) =
      prod (g.faceAt s hs) (g'.faceAt t ht) :=
  (cellMapPairing Y Y' X X').faceAt_prod g g' s t hs ht

/-- The face of a product of generators at a stratum `(s, ⊤)` of the product cell, with `s` of
codimension one, is the product of the face of the first generator at `s` with the second. -/
theorem faceAt_prod_left {m n : ℕ} (g : (Y.cellMapFamily X).Generator (m + 1))
    (g' : (Y'.cellMapFamily X').Generator n)
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (prod g g').faceAt ((s, ⊤) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) (by have := g.dim_top; omega : (Y.cell g.idx).dim s = m)
          g'.dim_top) =
      prod (g.face s hs) g' :=
  (cellMapPairing Y Y' X X').faceAt_prod_left g g' s hs

/-- The face of a product of generators at a stratum `(⊤, t)` of the product cell, with `t` of
codimension one, is the product of the first generator with the face of the second at `t`. -/
theorem faceAt_prod_right {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator (n + 1))
    (t : (Y'.cell g'.idx).Idx) (ht : (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1) :
    (prod g g').faceAt ((⊤, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) g.dim_top
          (by have := g'.dim_top; omega : (Y'.cell g'.idx).dim t = n)) =
      prod g (g'.face t ht) :=
  (cellMapPairing Y Y' X X').faceAt_prod_right g g' t ht

end CellMapFamily

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The **Leibniz rule** for the differential of a product of generators: for generators `g` of
degree `p` of the chains of `Y` on `X` and `g'` of degree `q` of the chains of `Y'` on `X'`, with
`p + q = n + 1`, the differential of the product of generators, read in degree `n + 1`, on the
product orientation `z ⊗ w` is the sum over the strata `s` of codimension one of the cell of `g`
of the products of the faces of `g` at `s` with `g'`, on the product orientations of the face
coefficients of `z` and of `w`, plus `(-1) ^ p` times the sum over the strata `t` of codimension
one of the cell of `g'` of the products of `g` with the faces of `g'` at `t`, on the product
orientations of `z` and of the face coefficients of `w`. A sum is empty when its factor has
degree zero.

This is `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod` for
`SymplecticGeometry.MFSet.cellMapPairing`. -/
theorem intDifferential_intChainsLof_cast_prod {p q n : ℕ} (g : (Y.cellMapFamily X).Generator p)
    (g' : (Y'.cellMapFamily X').Generator q) (h : p + q = n + 1) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').cellMapFamily (X × X')).intDifferential n
        (Family.intChainsLof ((CellMapFamily.prod g g').cast h)
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
          Family.intChainsLof
            ((CellMapFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)) g').cast
              (g.sub_one_add_eq_of_codimOne s.property h))
            ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
              (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) +
        (-1 : ℤ) ^ p •
          ∑ᶠ t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1},
            Family.intChainsLof
              ((CellMapFamily.prod g
                  (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
                (g'.add_sub_one_eq_of_codimOne t.property h))
              ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
                (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) :=
  (cellMapPairing Y Y' X X').intDifferential_intChainsLof_cast_prod g g' h z w

end MFSet

end SymplecticGeometry

end

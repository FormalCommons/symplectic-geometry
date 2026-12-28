/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Prod

/-!
# Products of equivariant generators with generators of MF-set chains

Let `Y` be a circle MF-set, `X` a space with an action of `Circle`, `M` an MF-set and `X'` a
space. For a generator `g = (i, σ)` of degree `m` of the equivariant chains of `Y` on `X` and a
generator `g' = (j, τ)` of degree `n` of the chains of `M` on `X'`, the product
`SymplecticGeometry.CircleMFSet.EquivariantFamily.prodMFSet g g'` is the generator of degree
`m + n` of the equivariant chains of the product `Y.prodMFSet M` on `X × X'` with index `(i, j)`.
Its map sends a point `x` of the total cell of `(i, j)`, whose image under the interchange of
factors `CircleCell.prodCellTotalIso` is `((p, u), q)`, to `(((σ (p, u)).1, τ q), (σ (p, u)).2)`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet`). This is the generator-level part
of the cross product of an equivariant chain with an MF-set chain [Pardon2016, §8.7].

As `SymplecticGeometry.MFSet.CellMapFamily.prod` of `MFSet/Chains/Prod.lean`, the product is
built as a product of generators under a pairing of families
(`SymplecticGeometry.MFSet.Family.Pairing.prod`): the family of equivariant maps of
`Y.prodMFSet M` lives over its MF-set of bases, which is `Y.base.prod M` by definition
(`prodMFSet_base`), and `SymplecticGeometry.CircleMFSet.prodMFSetPairing` pairs into it the family
of equivariant maps of `Y` to `X` and that of continuous maps from the cells of `M` to `X'`.

**The action on `X × X'`.** The circle acts on `X × X'` through the first factor. We express this
by Mathlib's product action `Prod.mulAction` together with a hypothesis `hX'` that the action of
`Circle` on `X'` is trivial, rather than by a type synonym with an action on the first factor
only. The product of two equivariant chains is taken for the diagonal action, which is this
product action, so both products land in equivariant chains on the same type `X × X'`; and the
hypothesis is only needed where the product is built, to see that the product map is equivariant.

**Faces.** A stratum of the base cell `(Y.base.cell i).prod (M.cell j)` of `(i, j)` is a pair
`(s, t)`, and the face identification of the MF-set of total cells of `Y.prodMFSet M` at
`((s, t), ⊤)` is, on points, that of `Y` at `(s, ⊤)` on the first factor and the circle, and that
of `M` at `t` on the second factor
(`SymplecticGeometry.CircleMFSet.inv_toMFSet_faceIso_prodMFSet_apply_coe`). So the restriction of
`EquivariantCellMap.prodMFSet` to that face is the product of the restrictions, which makes
`prodMFSetPairing` a pairing. The faces of a product of generators at `(s, t)`
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prodMFSet`) and at the strata of
codimension one (`faceAt_prodMFSet_left`, `faceAt_prodMFSet_right`) are then the cases of this
pairing of `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod`, `faceAt_prod_left` and
`faceAt_prod_right`. The Leibniz rule for the differential of a product of generators is
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod` for this pairing.

The coefficients of the faces of the equivariant chains of `Y.prodMFSet M` are those of its MF-set
of bases `(Y.prodMFSet M).base`, which is `Y.base.prod M` (`prodMFSet_base`, by definition). So
they are given on product orientations by `SymplecticGeometry.MFSet.faceCoeff_prod_left` and
`SymplecticGeometry.MFSet.faceCoeff_prod_right`, with the Koszul sign `(-1) ^ m` at the strata
`(⊤, t)`, which apply to `(Y.prodMFSet M).base` as they are.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet`: the product of an equivariant
  map over an index of `Y` with a map from a cell of `M`.
* `SymplecticGeometry.CircleMFSet.prodMFSetPairing`: the pairing of the families of equivariant
  maps of `Y` and of continuous maps from the cells of `M`.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.prodMFSet`: the product of generators.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prodMFSet`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prodMFSet_left`,
  `SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prodMFSet_right`: the faces of a product
  of generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v w w'

/-- The product `φ × ψ` of a map `φ` that commutes with the action of `G` and any map `ψ` between
spaces on which `G` acts trivially commutes with the action of `G`. -/
theorem _root_.ContinuousMap.prodMap_smul_of_smul_eq_self {G X X₁ X' X₁' : Type*}
    [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X'] [TopologicalSpace X₁']
    [SMul G X] [SMul G X₁] [SMul G X'] [SMul G X₁'] (φ : C(X, X₁))
    (hφ : ∀ (c : G) (x : X), φ (c • x) = c • φ x) (ψ : C(X', X₁'))
    (hX' : ∀ (c : G) (x : X'), c • x = x) (hX₁' : ∀ (c : G) (x : X₁'), c • x = x) (c : G)
    (x : X × X') : φ.prodMap ψ (c • x) = c • φ.prodMap ψ x :=
  Prod.ext (hφ c x.1) ((congrArg ψ (hX' c x.2)).trans (hX₁' c (ψ x.2)).symm)

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {M : MFSet.{0}} {X : Type w} [TopologicalSpace X]
  [MulAction Circle X] {X' : Type w'} [TopologicalSpace X'] [MulAction Circle X']

namespace EquivariantCellMap

/-- The **product of an equivariant map with a map from a cell**: for an equivariant map `σ` over
the index `i` of a circle MF-set `Y` to `X`, and a continuous map `τ` from the cell of the index
`j` of an MF-set `M` to a space `X'` on which `Circle` acts trivially, the equivariant map over
`(i, j)` of `Y.prodMFSet M` to `X × X'` that sends a point `x` of the total cell, with
`CircleCell.prodCellTotalIso x = ((p, u), q)`, to `(((σ (p, u)).1, τ q), (σ (p, u)).2)`. -/
def prodMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) {i : Y.base.ι} {j : M.ι}
    (σ : Y.EquivariantCellMap X i) (τ : C(M.cell j, X')) :
    (Y.prodMFSet M).EquivariantCellMap (X × X') (i, j) where
  map :=
    { toFun x :=
        let y := (Y.circleCell i).prodCellTotalIso (M.cell j) x
        (((σ.map y.1).1, τ y.2), (σ.map y.1).2)
      continuous_toFun := by
        have hc := map_continuous
          (ConcreteCategory.hom ((Y.circleCell i).prodCellTotalIso (M.cell j)))
        have h1 := σ.map.continuous.comp (continuous_fst.comp hc)
        exact ((continuous_fst.comp h1).prodMk (τ.continuous.comp (continuous_snd.comp hc))).prodMk
          (continuous_snd.comp h1) }
  map_add p a b := by
    simp only [ContinuousMap.coe_mk, CircleCell.prodCellTotalIso_apply]
    rw [σ.map_add]
    exact Prod.ext (Prod.ext rfl (hX' _ _).symm) rfl
  snd_map p := by
    simp only [ContinuousMap.coe_mk]
    rw [σ.snd_map, CircleCell.totalMap_prodCellTotalIso_apply]
    rfl

/-- The map of the product of an equivariant map with a map from a cell, on a point `x` of the
total cell, read through `CircleCell.prodCellTotalIso`. -/
theorem prodMFSet_map_apply (hX' : ∀ (c : Circle) (x : X'), c • x = x) {i : Y.base.ι} {j : M.ι}
    (σ : Y.EquivariantCellMap X i) (τ : C(M.cell j, X'))
    (x : ((Y.prodMFSet M).circleCell (i, j)).total) :
    (prodMFSet hX' σ τ).map x =
      (((σ.map ((Y.circleCell i).prodCellTotalIso (M.cell j) x).1).1,
        τ ((Y.circleCell i).prodCellTotalIso (M.cell j) x).2),
        (σ.map ((Y.circleCell i).prodCellTotalIso (M.cell j) x).1).2) :=
  (rfl)

/-- The map of the product of an equivariant map with a map from a cell sends `((p, q), u)` to
`(((σ (p, u)).1, τ q), (σ (p, u)).2)`. -/
@[simp]
theorem prodMFSet_map_apply_mk (hX' : ∀ (c : Circle) (x : X'), c • x = x) {i : Y.base.ι}
    {j : M.ι} (σ : Y.EquivariantCellMap X i) (τ : C(M.cell j, X')) (p : Y.base.cell i)
    (q : M.cell j) (u : AddCircle (1 : ℝ)) :
    (prodMFSet hX' σ τ).map ((((p, q) : (Y.base.cell i).prod (M.cell j)), u) :
        ((Y.prodMFSet M).circleCell (i, j)).total) =
      (((σ.map ((p, u) : (Y.circleCell i).total)).1, τ q),
        (σ.map ((p, u) : (Y.circleCell i).total)).2) := by
  rw [prodMFSet_map_apply, CircleCell.prodCellTotalIso_apply]

end EquivariantCellMap

variable (Y M X X') in
/-- The **pairing of the equivariant maps with the maps from the cells of an MF-set**: for a space
`X'` on which `Circle` acts trivially, the pairing of the family of equivariant maps of a circle
MF-set `Y` to `X` and the family of continuous maps from the cells of an MF-set `M` to `X'` into
the family of equivariant maps of `Y.prodMFSet M` to `X × X'`, which is a family over
`Y.base.prod M` by definition. It sends `σ` and `τ` to
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet hX' σ τ`.

The body is exposed, so that the element of a product of generators is
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet` by definition. -/
@[expose]
def prodMFSetPairing (hX' : ∀ (c : Circle) (x : X'), c • x = x) :
    (Y.equivariantFamily X).Pairing (M.cellMapFamily X')
      ((Y.prodMFSet M).equivariantFamily (X × X')) where
  pair σ τ := EquivariantCellMap.prodMFSet hX' σ τ
  res_pair i j s t σ τ := by
    refine EquivariantCellMap.ext fun x => ?_
    obtain ⟨⟨p, q⟩, u⟩ := x
    refine (equivariantFamily_res_map_apply (Y := Y.prodMFSet M) (i, j)
      ((s, t) : ((Y.base.cell i).prod (M.cell j)).Idx) _ _).trans ?_
    refine (congrArg (EquivariantCellMap.map (EquivariantCellMap.prodMFSet hX' σ τ))
      (inv_toMFSet_faceIso_prodMFSet_apply_coe i j s t _)).trans ?_
    refine (EquivariantCellMap.prodMFSet_map_apply_mk hX' σ τ _ _ _).trans ?_
    refine Eq.trans ?_ (EquivariantCellMap.prodMFSet_map_apply_mk hX' _ _ p q u).symm
    rw [equivariantFamily_res_map_apply, MFSet.cellMapFamily_res_apply]
    -- The two sides differ by the eta rule for the pairs `((p, q), u)` and the point of the face.
    rfl

/-- The pairing of the equivariant maps with the maps from the cells of an MF-set sends `σ` and
`τ` to `SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet hX' σ τ`. -/
@[simp]
theorem prodMFSetPairing_pair (hX' : ∀ (c : Circle) (x : X'), c • x = x) {i : Y.base.ι}
    {j : M.ι} (σ : (Y.equivariantFamily X).obj i) (τ : (M.cellMapFamily X').obj j) :
    (prodMFSetPairing Y M X X' hX').pair σ τ = EquivariantCellMap.prodMFSet hX' σ τ :=
  (rfl)

namespace EquivariantFamily

/-- The **product of generators** `g` of degree `m` of the equivariant chains of a circle MF-set
`Y` on `X` and `g'` of degree `n` of the chains of an MF-set `M` on a space `X'` on which `Circle`
acts trivially: their product under `SymplecticGeometry.CircleMFSet.prodMFSetPairing`, the
generator of degree `m + n` of the equivariant chains of `Y.prodMFSet M` on `X × X'` with index
`(g.idx, g'.idx)` and map `SymplecticGeometry.CircleMFSet.EquivariantCellMap.prodMFSet` of the
maps of `g` and `g'`.

The body is exposed and `implicit_reducible`, as for `SymplecticGeometry.MFSet.Family.Pairing.prod`,
so that the base cell of its index is the product cell when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prodMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n) :
    ((Y.prodMFSet M).equivariantFamily (X × X')).Generator (m + n) :=
  (prodMFSetPairing Y M X X' hX').prod g g'

/-- The product of generators is their product under the pairing of the equivariant maps with the
maps from the cells of an MF-set. -/
theorem prodMFSet_def (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n) :
    prodMFSet hX' g g' = (prodMFSetPairing Y M X X' hX').prod g g' :=
  (rfl)

/-- The index of a product of generators is the pair of their indices. -/
@[simp]
theorem prodMFSet_idx (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n) :
    (prodMFSet hX' g g').idx = (g.idx, g'.idx) :=
  (rfl)

/-- The element of a product of generators is the product of their elements. -/
theorem prodMFSet_val (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n) :
    (prodMFSet hX' g g').val = EquivariantCellMap.prodMFSet hX' g.val g'.val :=
  (rfl)

/-- The map of a product of generators sends `((p, q), u)` to
`(((g (p, u)).1, g' q), (g (p, u)).2)`. -/
@[simp]
theorem prodMFSet_val_map_apply_mk (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n)
    (p : Y.base.cell g.idx) (q : M.cell g'.idx) (u : AddCircle (1 : ℝ)) :
    EquivariantCellMap.map (X := X × X') (prodMFSet hX' g g').val
        ((((p, q) : (Y.base.cell g.idx).prod (M.cell g'.idx)), u) :
          ((Y.prodMFSet M).circleCell (g.idx, g'.idx)).total) =
      (((EquivariantCellMap.map (X := X) g.val ((p, u) : (Y.circleCell g.idx).total)).1,
        g'.val q),
        (EquivariantCellMap.map (X := X) g.val ((p, u) : (Y.circleCell g.idx).total)).2) :=
  EquivariantCellMap.prodMFSet_map_apply_mk hX' g.val g'.val p q u

/-- The face of a product of generators at a stratum `(s, t)` of the base cell
`(Y.base.cell g.idx).prod (M.cell g'.idx)` is the product of the faces of the generators at `s`
and at `t`. -/
theorem faceAt_prodMFSet (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n k l : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator n)
    (s : (Y.base.cell g.idx).Idx) (t : (M.cell g'.idx).Idx) (hs : (Y.base.cell g.idx).dim s = k)
    (ht : (M.cell g'.idx).dim t = l) :
    (prodMFSet hX' g g').faceAt ((s, t) : ((Y.base.cell g.idx).prod (M.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) hs ht) =
      prodMFSet hX' (g.faceAt s hs) (g'.faceAt t ht) :=
  (prodMFSetPairing Y M X X' hX').faceAt_prod g g' s t hs ht

/-- The face of a product of generators at a stratum `(s, ⊤)`, with `s` of codimension one in the
base cell of the first generator, is the product of the face of the first generator at `s` with
the second. -/
theorem faceAt_prodMFSet_left (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator (m + 1)) (g' : (M.cellMapFamily X').Generator n)
    (s : (Y.base.cell g.idx).Idx)
    (hs : (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1) :
    (prodMFSet hX' g g').faceAt ((s, ⊤) : ((Y.base.cell g.idx).prod (M.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) (by have := g.dim_top; omega : (Y.base.cell g.idx).dim s = m)
          g'.dim_top) =
      prodMFSet hX' (g.face s hs) g' :=
  (prodMFSetPairing Y M X X' hX').faceAt_prod_left g g' s hs

/-- The face of a product of generators at a stratum `(⊤, t)`, with `t` of codimension one in the
cell of the second generator, is the product of the first generator with the face of the second
at `t`. -/
theorem faceAt_prodMFSet_right (hX' : ∀ (c : Circle) (x : X'), c • x = x) {m n : ℕ}
    (g : (Y.equivariantFamily X).Generator m) (g' : (M.cellMapFamily X').Generator (n + 1))
    (t : (M.cell g'.idx).Idx) (ht : (M.cell g'.idx).dim ⊤ = (M.cell g'.idx).dim t + 1) :
    (prodMFSet hX' g g').faceAt ((⊤, t) : ((Y.base.cell g.idx).prod (M.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) g.dim_top
          (by have := g'.dim_top; omega : (M.cell g'.idx).dim t = n)) =
      prodMFSet hX' g (g'.face t ht) :=
  (prodMFSetPairing Y M X X' hX').faceAt_prod_right g g' t ht

end EquivariantFamily

end CircleMFSet

end SymplecticGeometry

end

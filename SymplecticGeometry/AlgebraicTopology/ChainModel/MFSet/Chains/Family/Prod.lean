/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Products of generators of the chains of families

For families `F` over an MF-set `Y`, `F'` over `Y'` and `G` over the product of MF-sets
`Y.prod Y'`, a **pairing** `P : F.Pairing F' G` (`SymplecticGeometry.MFSet.Family.Pairing`) is a
product `P.pair x y : G.obj (i, j)` of elements `x : F.obj i` and `y : F'.obj j`, whose restriction
to the face at a stratum `(s, t)` of the product cell is the product of the restrictions at `s` and
at `t`. The continuous maps from the cells of MF-sets to two spaces have such a pairing into the
continuous maps to the product space, given by `ContinuousMap.prodMap`
(`SymplecticGeometry.MFSet.cellMapPairing`, in `MFSet/Chains/Prod.lean`).

A pairing gives the product `P.prod g g'` of generators `g` of degree `m` of the chains of `F` and
`g'` of degree `n` of those of `F'`: the generator of degree `m + n` of the chains of `G` with index
`(g.idx, g'.idx)` and element `P.pair g.val g'.val` [Pardon2016, §8.7.1]. Its face at a stratum
`(s, t)` of the product cell is the product of the faces of `g` at `s` and of `g'` at `t`
(`SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod`).

The strata of codimension one of a product cell are the strata `(s, ⊤)` with `s` of codimension one
in the first factor and `(⊤, t)` with `t` of codimension one in the second
(`SymplecticGeometry.PLCell.prod_dim_top_eq_dim_add_one_iff`). The transport of orientations
`SymplecticGeometry.MFSet.faceOrientationEquiv` of `Y.prod Y'` at `(s, t)` is the product of those
of `Y` at `s` and of `Y'` at `t`, read through the product orientations `PLCell.orientationProd`,
since the face identification of `Y.prod Y'` is `PLCell.faceProdIso` followed by the product of the
face identifications. With the incidence maps of product cells
(`PLCell.incidence_orientationProd_tmul_left`, `PLCell.incidence_orientationProd_tmul_right`),
this gives the face coefficients of `Y.prod Y'`: at `(s, ⊤)` the coefficient of `z ⊗ w` is the
coefficient of `z` times `w`, and at `(⊤, t)` it is `(-1) ^ m` times `z` times the coefficient of
`w`, where `m` is the dimension of the greatest stratum of the first cell, with `w` transported to
the cell of `Y'.faceIdx j ⊤` in the first case and `z` to that of `Y.faceIdx i ⊤` in the second.
These depend only on the MF-sets, not on the families.

Splitting the sum over the strata of codimension one of the product cell into these two kinds
(`SymplecticGeometry.PLCell.finsum_codimOne_prod`) gives the Leibniz rule for the differential of a
product of generators of degrees `p` and `q` [Pardon2016, §8.7]: the faces of the first factor with
the second, plus `(-1) ^ p` times the first factor with the faces of the second. As `p + q` is not
`n + 1` by definition, the product is read in degree `n + 1` through
`SymplecticGeometry.MFSet.Family.Generator.cast`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.Pairing`: a pairing of families over two MF-sets into a family
  over their product.
* `SymplecticGeometry.MFSet.Family.Pairing.prod`: the product of generators.

## Main results

* `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod`,
  `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod_left`,
  `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod_right`: the faces of a product of
  generators.
* `SymplecticGeometry.MFSet.faceOrientationEquiv_prod_orientationProd_tmul`: the transport of
  orientations of the product of MF-sets on product orientations.
* `SymplecticGeometry.MFSet.faceCoeff_prod_left`, `SymplecticGeometry.MFSet.faceCoeff_prod_right`:
  the face coefficients of the product of MF-sets on product orientations.
* `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`: the Leibniz
  rule for the differential of a product of generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe u v v' w

namespace MFSet

variable {Y Y' : MFSet.{u}}

/-! ### Face coefficients of the product of MF-sets -/

/-- The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` of the product
of MF-sets at a stratum `(s, t)` of the cell of `(i, j)` sends the product orientation `z ⊗ w`
(`PLCell.orientationProd`) to the product orientation of the transports of `z` by `Y` at `s` and
of `w` by `Y'` at `t`. -/
theorem faceOrientationEquiv_prod_orientationProd_tmul (i : Y.ι) (j : Y'.ι)
    (s : (Y.cell i).Idx) (t : (Y'.cell j).Idx) (z : (Y.cell i).orientation s)
    (w : (Y'.cell j).orientation t) :
    (Y.prod Y').faceOrientationEquiv (i, j) ((s, t) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((Y.cell i).orientationProd (Y'.cell j) s t (z ⊗ₜ w)) =
      (Y.cell (Y.faceIdx i s)).orientationProd (Y'.cell (Y'.faceIdx j t)) ⊤ ⊤
        (Y.faceOrientationEquiv i s z ⊗ₜ Y'.faceOrientationEquiv j t w) := by
  rw [faceOrientationEquiv_apply, PLCell.Iso.orientationEquiv_congr
      (prod_faceIso Y Y' (i, j) (s, t)) _ (OrderIso.map_top _)]
  refine (PLCell.orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul
    _ _ _ _ _ (OrderIso.map_top _) _ z w).trans ?_
  exact (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul (Y.faceIso i s)
    (Y'.faceIso j t) (OrderIso.map_top _) (OrderIso.map_top _) _ _).trans
    (by rw [faceOrientationEquiv_apply, faceOrientationEquiv_apply])

/-- The **face coefficient** of the product of MF-sets at a stratum `(s, ⊤)` of the cell of
`(i, j)`, with `s` of codimension one: on the product orientation `z ⊗ w`, it is the product
orientation of the face coefficient of `Y` at `s` applied to `z` and of `w`, transported to the
cell of `Y'.faceIdx j ⊤`. -/
theorem faceCoeff_prod_left (i : Y.ι) (j : Y'.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤)
    (w : (Y'.cell j).orientation ⊤) :
    (Y.prod Y').faceCoeff (i, j) ((s, ⊤) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff s ⊤).mpr (Or.inl ⟨hs, rfl⟩))
        ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (Y.cell (Y.faceIdx i s)).orientationProd (Y'.cell (Y'.faceIdx j ⊤)) ⊤ ⊤
        (Y.faceCoeff i s hs z ⊗ₜ Y'.faceOrientationEquiv j ⊤ w) := by
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  refine (LinearEquiv.congr_fun (faceCoeff_def _ _ _) _).trans ?_
  refine (congrArg _ (PLCell.incidence_orientationProd_tmul_left hsl hs ⊤ z w)).trans ?_
  refine (faceOrientationEquiv_prod_orientationProd_tmul _ _ _ _ _ _).trans ?_
  rw [faceCoeff_def, LinearEquiv.trans_apply]

/-- The **face coefficient** of the product of MF-sets at a stratum `(⊤, t)` of the cell of
`(i, j)`, with `t` of codimension one: on the product orientation `z ⊗ w`, it is `(-1) ^ m`
times the product orientation of `z`, transported to the cell of `Y.faceIdx i ⊤`, and of the face
coefficient of `Y'` at `t` applied to `w`, where `m` is the dimension of the greatest stratum of
the cell of `i`. -/
theorem faceCoeff_prod_right (i : Y.ι) (j : Y'.ι) (t : (Y'.cell j).Idx)
    (ht : (Y'.cell j).dim ⊤ = (Y'.cell j).dim t + 1) (z : (Y.cell i).orientation ⊤)
    (w : (Y'.cell j).orientation ⊤) :
    (Y.prod Y').faceCoeff (i, j) ((⊤, t) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ t).mpr (Or.inr ⟨rfl, ht⟩))
        ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (-1 : ℤ) ^ (Y.cell i).dim ⊤ •
        (Y.cell (Y.faceIdx i ⊤)).orientationProd (Y'.cell (Y'.faceIdx j t)) ⊤ ⊤
          (Y.faceOrientationEquiv i ⊤ z ⊗ₜ Y'.faceCoeff j t ht w) := by
  have htl : t < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  refine (LinearEquiv.congr_fun (faceCoeff_def _ _ _) _).trans ?_
  refine (congrArg _ (PLCell.incidence_orientationProd_tmul_right ⊤ htl ht z w)).trans ?_
  refine (map_zsmul ((Y.prod Y').faceOrientationEquiv (i, j)
    ((⊤, t) : ((Y.cell i).prod (Y'.cell j)).Idx)) _ _).trans (congrArg _ ?_)
  refine (faceOrientationEquiv_prod_orientationProd_tmul _ _ _ _ _ _).trans ?_
  rw [faceCoeff_def, LinearEquiv.trans_apply]

/-- The transport of orientations along the isomorphism `eqToHom` of cells of the product of
MF-sets along an equality `(i, j) = (i', j')` sends the product orientation `z ⊗ w` to the
product orientation of the transports of `z` and `w` along the isomorphisms `eqToHom` of cells of
`Y` and of `Y'`. -/
theorem orientationEquiv_eqToHom_prod_orientationProd_tmul {i i' : Y.ι} {j j' : Y'.ι}
    (hi : i = i') (hj : j = j') (z : (Y.cell i).orientation ⊤) (w : (Y'.cell j).orientation ⊤) :
    PLCell.Iso.orientationEquiv
        (eqToHom (congrArg (Y.prod Y').cell (Prod.ext hi hj : (i, j) = (i', j'))))
        (PLCell.Iso.idxIso _).map_top ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (Y.cell i').orientationProd (Y'.cell j') ⊤ ⊤
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hi))
            (PLCell.Iso.idxIso _).map_top z ⊗ₜ
          PLCell.Iso.orientationEquiv (eqToHom (congrArg Y'.cell hj))
            (PLCell.Iso.idxIso _).map_top w) := by
  subst hi hj
  simp only [eqToHom_refl, PLCell.Iso.orientationEquiv_id]
  -- `simp` does not close this: the identity is on the orientation module of `⊤`, and the product
  -- orientation lies in that of `(⊤, ⊤)`, which agree only by definition (`PLCell.prod_top`).
  exact LinearEquiv.refl_apply _

namespace Family

/-! ### Pairings of families and products of generators -/

/-- A **pairing** of a family `F` over an MF-set `Y` and a family `F'` over `Y'` into a family `G`
over the product of MF-sets `Y.prod Y'`: a product `pair x y : G.obj (i, j)` of elements
`x : F.obj i` and `y : F'.obj j`, whose restriction to the face at a stratum `(s, t)` of the
product cell is the product of the restrictions of `x` at `s` and of `y` at `t`. -/
structure Pairing (F : Family.{u, v} Y) (F' : Family.{u, v'} Y') (G : Family.{u, w} (Y.prod Y'))
    where
  /-- The product of an element of `F` over `i` and an element of `F'` over `j`. -/
  pair {i : Y.ι} {j : Y'.ι} : F.obj i → F'.obj j → G.obj (i, j)
  /-- The restriction of a product to the face at a stratum `(s, t)` of the product cell is the
  product of the restrictions at `s` and at `t`. -/
  res_pair (i : Y.ι) (j : Y'.ι) (s : (Y.cell i).Idx) (t : (Y'.cell j).Idx) (x : F.obj i)
    (y : F'.obj j) :
    G.res (i, j) ((s, t) : ((Y.cell i).prod (Y'.cell j)).Idx) (pair x y) =
      pair (F.res i s x) (F'.res j t y)

namespace Pairing

variable {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {G : Family.{u, w} (Y.prod Y')}
  (P : F.Pairing F' G)

/-- The **product of generators** `g` of degree `m` of the chains of `F` and `g'` of degree `n` of
the chains of `F'` under a pairing `P`: the generator of degree `m + n` of the chains of `G` with
index `(g.idx, g'.idx)` and element `P.pair g.val g'.val`.

The body is exposed and `implicit_reducible`, as for `SymplecticGeometry.MFSet.prod`, so that the
cell of its index is the product cell when implicit arguments are unified, as when the orientation
module of a product of generators is read through `PLCell.orientationProd`. -/
@[expose, implicit_reducible]
def prod {m n : ℕ} (g : F.Generator m) (g' : F'.Generator n) : G.Generator (m + n) where
  idx := (g.idx, g'.idx)
  dim_top := congrArg₂ (· + ·) g.dim_top g'.dim_top
  val := P.pair g.val g'.val

/-- The index of a product of generators is the pair of their indices. -/
@[simp]
theorem prod_idx {m n : ℕ} (g : F.Generator m) (g' : F'.Generator n) :
    (P.prod g g').idx = (g.idx, g'.idx) :=
  (rfl)

/-- The element of a product of generators is the product of their elements. -/
@[simp]
theorem prod_val {m n : ℕ} (g : F.Generator m) (g' : F'.Generator n) :
    (P.prod g g').val = P.pair g.val g'.val :=
  (rfl)

/-- The face of a product of generators at a stratum `(s, t)` of the product cell is the product
of the faces of the generators at `s` and at `t`. -/
theorem faceAt_prod {m n k l : ℕ} (g : F.Generator m) (g' : F'.Generator n)
    (s : (Y.cell g.idx).Idx) (t : (Y'.cell g'.idx).Idx) (hs : (Y.cell g.idx).dim s = k)
    (ht : (Y'.cell g'.idx).dim t = l) :
    (P.prod g g').faceAt ((s, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) hs ht) =
      P.prod (g.faceAt s hs) (g'.faceAt t ht) :=
  Generator.ext rfl ((cast_eq _ _).trans (P.res_pair g.idx g'.idx s t g.val g'.val))

/-- The face of a product of generators at a stratum `(s, ⊤)` of the product cell, with `s` of
codimension one, is the product of the face of the first generator at `s` with the second. -/
theorem faceAt_prod_left {m n : ℕ} (g : F.Generator (m + 1)) (g' : F'.Generator n)
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (P.prod g g').faceAt ((s, ⊤) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) (by have := g.dim_top; omega : (Y.cell g.idx).dim s = m)
          g'.dim_top) =
      P.prod (g.face s hs) g' :=
  (P.faceAt_prod g g' s ⊤ (by have := g.dim_top; omega) g'.dim_top).trans (by
    rw [Generator.faceAt_top, Generator.face_eq_faceAt])

/-- The face of a product of generators at a stratum `(⊤, t)` of the product cell, with `t` of
codimension one, is the product of the first generator with the face of the second at `t`. -/
theorem faceAt_prod_right {m n : ℕ} (g : F.Generator m) (g' : F'.Generator (n + 1))
    (t : (Y'.cell g'.idx).Idx) (ht : (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1) :
    (P.prod g g').faceAt ((⊤, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) g.dim_top
          (by have := g'.dim_top; omega : (Y'.cell g'.idx).dim t = n)) =
      P.prod g (g'.face t ht) :=
  (P.faceAt_prod g g' ⊤ t g.dim_top (by have := g'.dim_top; omega)).trans (by
    rw [Generator.faceAt_top, Generator.face_eq_faceAt])

/-! ### The Leibniz rule -/

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The term of the differential of the product of generators `g` and `g'` at a stratum `(s, ⊤)`
of the product cell, with `s` of codimension one: the product of the face of `g` at `s` with `g'`,
on the product orientation of the face coefficient of `z` and of `w`. -/
private theorem intChainsLof_faceAt_prod_left {p q n : ℕ} (g : F.Generator p)
    (g' : F'.Generator q) (h : p + q = n + 1)
    (s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1})
    (hu : ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ⊤ =
      ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ((s.val, ⊤) : (Y.cell g.idx).Idx × _) + 1)
    (z : (Y.cell g.idx).orientation ⊤) (w : (Y'.cell g'.idx).orientation ⊤) :
    Family.intChainsLof (((P.prod g g').cast h).face ((s.val, ⊤) : _ × _) hu)
        ((Y.prod Y').faceCoeff (g.idx, g'.idx) ((s.val, ⊤) : _ × _) hu
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      Family.intChainsLof
        ((P.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)) g').cast
          (g.sub_one_add_eq_of_codimOne s.property h))
        ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
          (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) := by
  have hs := g.dim_eq_sub_one_of_codimOne s.property
  have he : ((P.prod g g').cast h).face ((s.val, ⊤) : _ × _) hu =
      (P.prod (g.faceAt s.val hs) g').cast
        (g.sub_one_add_eq_of_codimOne s.property h) := by
    rw [Family.Generator.face_eq_faceAt, Family.Generator.faceAt_cast, ←
        Family.Generator.cast_faceAt _ _
      (congrArg₂ (· + ·) hs g'.dim_top), P.faceAt_prod g g' s.val ⊤ hs g'.dim_top,
      Family.Generator.faceAt_top]
  rw [faceCoeff_prod_left _ _ _ s.property]
  refine (Family.intChainsLof_eq_of_eq he _).trans ?_
  refine (congrArg _ (orientationEquiv_eqToHom_prod_orientationProd_tmul
    (i := Y.faceIdx g.idx s.val) rfl (Y'.faceIdx_top g'.idx) _ _)).trans ?_
  simp

/-- The term of the differential of the product of generators `g` and `g'` at a stratum `(⊤, t)`
of the product cell, with `t` of codimension one: `(-1) ^ p` times the product of `g` with the
face of `g'` at `t`, on the product orientation of `z` and of the face coefficient of `w`. -/
private theorem intChainsLof_faceAt_prod_right {p q n : ℕ} (g : F.Generator p)
    (g' : F'.Generator q) (h : p + q = n + 1)
    (t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1})
    (hu : ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ⊤ =
      ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ((⊤, t.val) : _ × (Y'.cell g'.idx).Idx) + 1)
    (z : (Y.cell g.idx).orientation ⊤) (w : (Y'.cell g'.idx).orientation ⊤) :
    Family.intChainsLof (((P.prod g g').cast h).face ((⊤, t.val) : _ × _) hu)
        ((Y.prod Y').faceCoeff (g.idx, g'.idx) ((⊤, t.val) : _ × _) hu
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      (-1 : ℤ) ^ p • Family.intChainsLof
        ((P.prod g (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
          (g'.add_sub_one_eq_of_codimOne t.property h))
        ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
          (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  have ht := g'.dim_eq_sub_one_of_codimOne t.property
  have he : ((P.prod g g').cast h).face ((⊤, t.val) : _ × _) hu =
      (P.prod g (g'.faceAt t.val ht)).cast
        (g'.add_sub_one_eq_of_codimOne t.property h) := by
    rw [Family.Generator.face_eq_faceAt, Family.Generator.faceAt_cast, ←
        Family.Generator.cast_faceAt _ _
      (congrArg₂ (· + ·) g.dim_top ht), P.faceAt_prod g g' ⊤ t.val g.dim_top ht,
      Family.Generator.faceAt_top]
  have hp : (-1 : ℤ) ^ (Y.cell g.idx).dim ⊤ = (-1) ^ p := by rw [g.dim_top]
  rw [faceCoeff_prod_right _ _ _ t.property, hp]
  refine (LinearMap.map_smul _ _ _).trans
    (congrArg _ ((Family.intChainsLof_eq_of_eq he _).trans ?_))
  refine (congrArg _ (orientationEquiv_eqToHom_prod_orientationProd_tmul
    (j := Y'.faceIdx g'.idx t.val) (Y.faceIdx_top g.idx) rfl _ _)).trans ?_
  simp

/-- The **Leibniz rule** for the differential of a product of generators: for generators `g` of
degree `p` of the chains of `F` and `g'` of degree `q` of the chains of `F'`, with
`p + q = n + 1`, the differential of their product under `P`, read in degree `n + 1`, on the
product orientation `z ⊗ w` is the sum over the strata `s` of codimension one of the cell of `g`
of the products of the faces of `g` at `s` with `g'`, on the product orientations of the face
coefficients of `z` and of `w`, plus `(-1) ^ p` times the sum over the strata `t` of codimension
one of the cell of `g'` of the products of `g` with the faces of `g'` at `t`, on the product
orientations of `z` and of the face coefficients of `w`. A sum is empty when its factor has
degree zero. -/
theorem intDifferential_intChainsLof_cast_prod {p q n : ℕ} (g : F.Generator p)
    (g' : F'.Generator q) (h : p + q = n + 1) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    G.intDifferential n
        (Family.intChainsLof ((P.prod g g').cast h)
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
          Family.intChainsLof
            ((P.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)) g').cast
              (g.sub_one_add_eq_of_codimOne s.property h))
            ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
              (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) +
        (-1 : ℤ) ^ p •
          ∑ᶠ t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1},
            Family.intChainsLof
              ((P.prod g
                  (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
                (g'.add_sub_one_eq_of_codimOne t.property h))
              ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
                (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  refine (Family.intDifferential_intChainsLof _ _).trans
    ((PLCell.finsum_codimOne_prod (X := Y.cell g.idx) (Y := Y'.cell g'.idx) _).trans ?_)
  -- `HasFiniteSupport` is the finiteness of the support, which holds as the strata are finite.
  rw [smul_finsum' _ (Set.toFinite _)]
  exact congrArg₂ (· + ·)
    (finsum_congr fun s => intChainsLof_faceAt_prod_left P g g' h s _ z w)
    (finsum_congr fun t => intChainsLof_faceAt_prod_right P g g' h t _ z w)

end Pairing

end Family

end MFSet

end SymplecticGeometry

end

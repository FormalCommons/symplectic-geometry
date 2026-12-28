/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Products of generators of the chains of MF-sets

For generators `g` of degree `m` of the chains of an MF-set `Y` on a space `X` and `g'` of degree
`n` of the chains of `Y'` on `X'`, the product `SymplecticGeometry.MFSet.CellMapFamily.prod g g'`
is the generator of degree `m + n` of the chains of the product of MF-sets `Y.prod Y'` on `X × X'`
with index `(g.idx, g'.idx)` and map `Prod.map g.val g'.val` on the product cell, whose points are
the pairs of points of the two cells [Pardon2016, §8.7.1]. This is the generator-level part of the
cross product of chains.

The strata of codimension one of a product cell are the strata `(s, ⊤)` with `s` of codimension one
in the first factor and `(⊤, t)` with `t` of codimension one in the second
(`SymplecticGeometry.PLCell.prod_dim_top_eq_dim_add_one_iff`). The face of a product of generators
at a stratum `(s, t)` is the product of their faces at `s` and at `t`
(`SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod`), since the face identification of
`Y.prod Y'` is `PLCell.faceProdIso` followed by the product of the face identifications; at `(s, ⊤)`
and at `(⊤, t)` it is the product of a face of one generator with the other generator.

The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` of `Y.prod Y'` at
`(s, t)` is the product of those of `Y` at `s` and of `Y'` at `t`, read through the product
orientations `PLCell.orientationProd`. With the incidence maps of product cells
(`PLCell.incidence_orientationProd_tmul_left`, `PLCell.incidence_orientationProd_tmul_right`),
this gives the face coefficients of `Y.prod Y'`: at `(s, ⊤)` the coefficient of `z ⊗ w` is the
coefficient of `z` times `w`, and at `(⊤, t)` it is `(-1) ^ m` times `z` times the coefficient of
`w`, where `m` is the dimension of the greatest stratum of the first cell, with `w` transported to
the cell of `Y'.faceIdx j ⊤` in the first case and `z` to that of `Y.faceIdx i ⊤` in the second.

Splitting the sum over the strata of codimension one of the product cell into these two kinds
(`SymplecticGeometry.PLCell.finsum_codimOne_prod`), and taking the transported orientation back to
the generator by `Family.intChainsLof_faceAt_top`, gives the Leibniz rule for the differential of a
product of generators of degrees `p` and `q` [Pardon2016, §8.7]: the faces of the first factor with
the second, plus `(-1) ^ p` times the first factor with the faces of the second. As `p + q` is not
`n + 1` by definition, the product is read in degree `n + 1` through
`SymplecticGeometry.MFSet.Family.Generator.cast`.

## Main definitions

* `SymplecticGeometry.MFSet.CellMapFamily.prod`: the product of generators.

## Main results

* `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod`,
  `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod_left`,
  `SymplecticGeometry.MFSet.CellMapFamily.faceAt_prod_right`: the faces of a product of
  generators.
* `SymplecticGeometry.MFSet.faceOrientationEquiv_prod_orientationProd_tmul`: the transport of
  orientations of the product of MF-sets on product orientations.
* `SymplecticGeometry.MFSet.faceCoeff_prod_left`, `SymplecticGeometry.MFSet.faceCoeff_prod_right`:
  the face coefficients of the product of MF-sets on product orientations.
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

namespace CellMapFamily

/-- The **product of generators** `g` of degree `m` of the chains of `Y` on `X` and `g'` of degree
`n` of the chains of `Y'` on `X'`: the generator of degree `m + n` of the chains of the product of
MF-sets `Y.prod Y'` on `X × X'` with index `(g.idx, g'.idx)`, whose map sends a point `(x, x')` of
the product cell to `(g.val x, g'.val x')`.

The body is exposed and `implicit_reducible`, as for `SymplecticGeometry.MFSet.prod`, so that the
cell of its index is the product cell when implicit arguments are unified, as when the orientation
module of a product of generators is read through `PLCell.orientationProd`. -/
@[expose, implicit_reducible]
def prod {m n : ℕ} (g : (Y.cellMapFamily X).Generator m) (g' : (Y'.cellMapFamily X').Generator n) :
    ((Y.prod Y').cellMapFamily (X × X')).Generator (m + n) where
  idx := (g.idx, g'.idx)
  dim_top := congrArg₂ (· + ·) g.dim_top g'.dim_top
  val := g.val.prodMap g'.val

/-- The index of a product of generators is the pair of their indices. -/
@[simp]
theorem prod_idx {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n) :
    (prod g g').idx = (g.idx, g'.idx) :=
  (rfl)

/-- The map of a product of generators sends a point of the product cell to the pair of the
images of its coordinates. -/
@[simp]
theorem prod_val_apply {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n)
    (x : (Y.cell g.idx).prod (Y'.cell g'.idx)) :
    (prod g g').val x = (g.val x.1, g'.val x.2) :=
  (rfl)

/-- The face of a product of generators at a stratum `(s, t)` of the product cell is the product
of the faces of the generators at `s` and at `t`. -/
theorem faceAt_prod {m n k l : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator n)
    (s : (Y.cell g.idx).Idx) (t : (Y'.cell g'.idx).Idx) (hs : (Y.cell g.idx).dim s = k)
    (ht : (Y'.cell g'.idx).dim t = l) :
    (prod g g').faceAt ((s, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) hs ht) =
      prod (g.faceAt s hs) (g'.faceAt t ht) := by
  -- The points of the cell of the face index of `(g.idx, g'.idx)` are pairs by definition.
  have h (x : (Y.cell (Y.faceIdx g.idx s)).prod (Y'.cell (Y'.faceIdx g'.idx t))) :
      (inv ((Y.prod Y').faceIso (g.idx, g'.idx) ((s, t) : ((Y.cell g.idx).prod
        (Y'.cell g'.idx)).Idx)) x).val =
        ((inv (Y.faceIso g.idx s) x.1).val, (inv (Y'.faceIso g'.idx t) x.2).val) := by
    rw [prod_faceIso, IsIso.inv_comp, ConcreteCategory.comp_apply, PLCell.inv_faceProdIso_apply_coe,
      PLCell.Iso.inv_prod, PLCell.Iso.hom_prod_apply]
  have h' (x : (Y.cell (Y.faceIdx g.idx s)).prod (Y'.cell (Y'.faceIdx g'.idx t))) :
      (prod g g').val (inv ((Y.prod Y').faceIso (g.idx, g'.idx)
        ((s, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)) x).val =
        (prod (g.faceAt s hs) (g'.faceAt t ht)).val (ConcreteCategory.hom
          (eqToHom (congrArg (Y.prod Y').cell
            (rfl : (Y.faceIdx g.idx s, Y'.faceIdx g'.idx t) = _))) x) := by
    rw [eqToHom_refl, ConcreteCategory.id_apply, h x]
    rfl
  exact CellMapFamily.generator_ext rfl h'

/-- The face of a product of generators at a stratum `(s, ⊤)` of the product cell, with `s` of
codimension one, is the product of the face of the first generator at `s` with the second. -/
theorem faceAt_prod_left {m n : ℕ} (g : (Y.cellMapFamily X).Generator (m + 1))
    (g' : (Y'.cellMapFamily X').Generator n)
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (prod g g').faceAt ((s, ⊤) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) (by have := g.dim_top; omega : (Y.cell g.idx).dim s = m)
          g'.dim_top) =
      prod (g.face s hs) g' :=
  (faceAt_prod g g' s ⊤ (by have := g.dim_top; omega) g'.dim_top).trans (by
    rw [Family.Generator.faceAt_top, Family.Generator.face_eq_faceAt])

/-- The face of a product of generators at a stratum `(⊤, t)` of the product cell, with `t` of
codimension one, is the product of the first generator with the face of the second at `t`. -/
theorem faceAt_prod_right {m n : ℕ} (g : (Y.cellMapFamily X).Generator m)
    (g' : (Y'.cellMapFamily X').Generator (n + 1))
    (t : (Y'.cell g'.idx).Idx) (ht : (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1) :
    (prod g g').faceAt ((⊤, t) : ((Y.cell g.idx).prod (Y'.cell g'.idx)).Idx)
        (congrArg₂ (· + ·) g.dim_top
          (by have := g'.dim_top; omega : (Y'.cell g'.idx).dim t = n)) =
      prod g (g'.face t ht) :=
  (faceAt_prod g g' ⊤ t g.dim_top (by have := g'.dim_top; omega)).trans (by
    rw [Family.Generator.faceAt_top, Family.Generator.face_eq_faceAt])

end CellMapFamily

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
  set z' := ((Y.cell i).faceOrientationEquiv s ⊤).symm z
  set w' := ((Y'.cell j).faceOrientationEquiv t ⊤).symm w
  -- The product orientation of `z'` and `w'`, read on the face of the product cell.
  have h : ((Y.cell i).prod (Y'.cell j)).faceOrientationEquiv
      ((s, t) : ((Y.cell i).prod (Y'.cell j)).Idx) ⊤
        (((PLCell.faceProdIso (Y.cell i) (Y'.cell j) s t).orientationEquiv
          (OrderIso.map_top _)).symm
          (((Y.cell i).face s).orientationProd ((Y'.cell j).face t) ⊤ ⊤ (z' ⊗ₜ w'))) =
        (Y.cell i).orientationProd (Y'.cell j) s t (z ⊗ₜ w) := by
    refine (PLCell.faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul
      _ _ s t ⊤ ⊤ z' w').trans ?_
    exact congrArg₂ (fun a b => (Y.cell i).orientationProd (Y'.cell j) s t (a ⊗ₜ b))
      (LinearEquiv.apply_symm_apply _ z) (LinearEquiv.apply_symm_apply _ w)
  refine ((faceOrientationEquiv_apply _ _ _).trans
    (congrArg _ ((LinearEquiv.symm_apply_eq _).mpr h.symm))).trans ?_
  rw [PLCell.Iso.orientationEquiv_congr (prod_faceIso Y Y' (i, j) (s, t)) _ (OrderIso.map_top _),
    PLCell.Iso.orientationEquiv_comp _ _ (OrderIso.map_top _) (OrderIso.map_top _),
    LinearEquiv.trans_apply]
  -- `rw [LinearEquiv.apply_symm_apply]` fails here: the inverse is applied to a product
  -- orientation, which lies in the orientation module of `(⊤, ⊤)` rather than `⊤`, and the
  -- equivalence is stated at `(i, j).1` rather than `i`. Both agree only by definition
  -- (`PLCell.prod_top`), so `rw` sees an ill-typed goal, and `congrArg` cancels the pair instead.
  refine (congrArg (PLCell.Iso.orientationEquiv (PLCell.Iso.prod (Y.faceIso i s) (Y'.faceIso j t))
    (OrderIso.map_top _)) (LinearEquiv.apply_symm_apply _ _)).trans ?_
  exact (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul (Y.faceIso i s)
    (Y'.faceIso j t) (OrderIso.map_top _) (OrderIso.map_top _) z' w').trans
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

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The term of the differential of the product of generators `g` and `g'` at a stratum `(s, ⊤)`
of the product cell, with `s` of codimension one: the product of the face of `g` at `s` with `g'`,
on the product orientation of the face coefficient of `z` and of `w`. -/
private theorem intChainsLof_faceAt_prod_left {p q n : ℕ} (g : (Y.cellMapFamily X).Generator p)
    (g' : (Y'.cellMapFamily X').Generator q) (h : p + q = n + 1)
    (s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1})
    (hu : ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ⊤ =
      ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ((s.val, ⊤) : (Y.cell g.idx).Idx × _) + 1)
    (z : (Y.cell g.idx).orientation ⊤) (w : (Y'.cell g'.idx).orientation ⊤) :
    Family.intChainsLof (((CellMapFamily.prod g g').cast h).face ((s.val, ⊤) : _ × _) hu)
        ((Y.prod Y').faceCoeff (g.idx, g'.idx) ((s.val, ⊤) : _ × _) hu
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      Family.intChainsLof
        ((CellMapFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)) g').cast
          (g.sub_one_add_eq_of_codimOne s.property h))
        ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
          (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) := by
  have hs := g.dim_eq_sub_one_of_codimOne s.property
  have he : ((CellMapFamily.prod g g').cast h).face ((s.val, ⊤) : _ × _) hu =
      (CellMapFamily.prod (g.faceAt s.val hs) g').cast
        (g.sub_one_add_eq_of_codimOne s.property h) := by
    rw [Family.Generator.face_eq_faceAt, Family.Generator.faceAt_cast, ←
        Family.Generator.cast_faceAt _ _
      (congrArg₂ (· + ·) hs g'.dim_top), CellMapFamily.faceAt_prod g g' s.val ⊤ hs g'.dim_top,
      Family.Generator.faceAt_top]
  rw [faceCoeff_prod_left _ _ _ s.property]
  refine (Family.intChainsLof_eq_of_eq he _).trans ?_
  refine (congrArg _ (orientationEquiv_eqToHom_prod_orientationProd_tmul
    (i := Y.faceIdx g.idx s.val) rfl (Y'.faceIdx_top g'.idx) _ _)).trans ?_
  simp

/-- The term of the differential of the product of generators `g` and `g'` at a stratum `(⊤, t)`
of the product cell, with `t` of codimension one: `(-1) ^ p` times the product of `g` with the
face of `g'` at `t`, on the product orientation of `z` and of the face coefficient of `w`. -/
private theorem intChainsLof_faceAt_prod_right {p q n : ℕ} (g : (Y.cellMapFamily X).Generator p)
    (g' : (Y'.cellMapFamily X').Generator q) (h : p + q = n + 1)
    (t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1})
    (hu : ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ⊤ =
      ((Y.cell g.idx).prod (Y'.cell g'.idx)).dim ((⊤, t.val) : _ × (Y'.cell g'.idx).Idx) + 1)
    (z : (Y.cell g.idx).orientation ⊤) (w : (Y'.cell g'.idx).orientation ⊤) :
    Family.intChainsLof (((CellMapFamily.prod g g').cast h).face ((⊤, t.val) : _ × _) hu)
        ((Y.prod Y').faceCoeff (g.idx, g'.idx) ((⊤, t.val) : _ × _) hu
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w))) =
      (-1 : ℤ) ^ p • Family.intChainsLof
        ((CellMapFamily.prod g (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
          (g'.add_sub_one_eq_of_codimOne t.property h))
        ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
          (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  have ht := g'.dim_eq_sub_one_of_codimOne t.property
  have he : ((CellMapFamily.prod g g').cast h).face ((⊤, t.val) : _ × _) hu =
      (CellMapFamily.prod g (g'.faceAt t.val ht)).cast
        (g'.add_sub_one_eq_of_codimOne t.property h) := by
    rw [Family.Generator.face_eq_faceAt, Family.Generator.faceAt_cast, ←
        Family.Generator.cast_faceAt _ _
      (congrArg₂ (· + ·) g.dim_top ht), CellMapFamily.faceAt_prod g g' ⊤ t.val g.dim_top ht,
      Family.Generator.faceAt_top]
  have hp : (-1 : ℤ) ^ (Y.cell g.idx).dim ⊤ = (-1) ^ p := by rw [g.dim_top]
  rw [faceCoeff_prod_right _ _ _ t.property, hp]
  refine (LinearMap.map_smul _ _ _).trans
    (congrArg _ ((Family.intChainsLof_eq_of_eq he _).trans ?_))
  refine (congrArg _ (orientationEquiv_eqToHom_prod_orientationProd_tmul
    (j := Y'.faceIdx g'.idx t.val) (Y.faceIdx_top g.idx) rfl _ _)).trans ?_
  simp

/-- The **Leibniz rule** for the differential of a product of generators: for generators `g` of
degree `p` of the chains of `Y` on `X` and `g'` of degree `q` of the chains of `Y'` on `X'`, with
`p + q = n + 1`, the differential of the product of generators, read in degree `n + 1`, on the
product orientation `z ⊗ w` is the sum over the strata `s` of codimension one of the cell of `g`
of the products of the faces of `g` at `s` with `g'`, on the product orientations of the face
coefficients of `z` and of `w`, plus `(-1) ^ p` times the sum over the strata `t` of codimension
one of the cell of `g'` of the products of `g` with the faces of `g'` at `t`, on the product
orientations of `z` and of the face coefficients of `w`. A sum is empty when its factor has
degree zero. -/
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
                (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  refine (Family.intDifferential_intChainsLof _ _).trans
    ((PLCell.finsum_codimOne_prod (X := Y.cell g.idx) (Y := Y'.cell g'.idx) _).trans ?_)
  -- `HasFiniteSupport` is the finiteness of the support, which holds as the strata are finite.
  rw [smul_finsum' _ (Set.toFinite _)]
  exact congrArg₂ (· + ·)
    (finsum_congr fun s => intChainsLof_faceAt_prod_left g g' h s _ z w)
    (finsum_congr fun t => intChainsLof_faceAt_prod_right g g' h t _ z w)

end MFSet

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Prod.Basic
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The Leibniz rule for products of equivariant chains

Let `Y` and `Y'` be circle MF-sets and `X`, `X'` spaces with actions of `Circle`. For generators
`g` of degree `p` of the equivariant chains of `Y` on `X` and `g'` of degree `q` of those of `Y'`
on `X'`, the product `SymplecticGeometry.CircleMFSet.EquivariantFamily.prod g g'` has degree
`p + q + 1`, since the base cell of its index is `(N × N') × S¹`. Its summand is the orientation
module of that cell; for an orientation `w` of the model circle, the orientations `z` of `N` and
`z'` of `N'` give the orientation `(z ⊗ z') ⊗ w` (`PLCell.orientationProd` twice).

This file proves the Leibniz rule for the differential of such a product of generators, read in
degree `n + 1` for `p + q = n` through `SymplecticGeometry.MFSet.Family.Generator.cast`
(`SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`) [Pardon2016, §8.7]. The
model circle has no stratum of codimension one, so the strata of codimension one of the base
cell are the `((s, ⊤), ⊤)` and the `((⊤, t), ⊤)` (`PLCell.finsum_codimOne_prod`, used twice). The
faces there are products of a face of one generator with the other
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_left`,
`SymplecticGeometry.CircleMFSet.EquivariantFamily.faceAt_prod_right`), and the face coefficients
are those of `SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_left` and
`SymplecticGeometry.CircleMFSet.prodBase_faceCoeff_right`. As the circle coordinate comes last,
the sign on the second sum is `(-1) ^ p`, as for MF-sets.

The proof follows that of `SymplecticGeometry.MFSet.intDifferential_intChainsLof_cast_prod` for
products of generators of the chains of MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul`: the
  transport of orientations along `eqToHom` of cells of `Y.prod Y'`, on product orientations.
* `SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`: the Leibniz rule for
  the differential of a product of generators.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v v' w w'

namespace CircleMFSet

open MFSet.Family

variable {Y : CircleMFSet.{v}} {Y' : CircleMFSet.{v'}} {X : Type w} {X' : Type w'}
  [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace X'] [MulAction Circle X']

/-- The transport of orientations along the isomorphism `eqToHom` of cells of `Y.prod Y'` along an
equality `(i, j) = (i', j')` sends `(z ⊗ z') ⊗ w` to the product orientation of the transports of
`z` and `z'` along the isomorphisms `eqToHom` of cells of `Y.base` and of `Y'.base`, and of `w`. -/
theorem orientationEquiv_eqToHom_prod_orientationProd_tmul {i i' : Y.base.ι}
    {j j' : Y'.base.ι} (hi : i = i') (hj : j = j') (z : (Y.base.cell i).orientation ⊤)
    (z' : (Y'.base.cell j).orientation ⊤) (w : PLCell.circle.orientation ⊤) :
    PLCell.Iso.orientationEquiv
        (eqToHom (congrArg (Y.prod Y').base.cell (Prod.ext hi hj : (i, j) = (i', j'))))
        (PLCell.Iso.idxIso _).map_top
        (((Y.base.cell i).prod (Y'.base.cell j)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell i).orientationProd (Y'.base.cell j) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) =
      ((Y.base.cell i').prod (Y'.base.cell j')).orientationProd PLCell.circle ⊤ ⊤
        ((Y.base.cell i').orientationProd (Y'.base.cell j') ⊤ ⊤
          (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.base.cell hi))
              (PLCell.Iso.idxIso _).map_top z ⊗ₜ
            PLCell.Iso.orientationEquiv (eqToHom (congrArg Y'.base.cell hj))
              (PLCell.Iso.idxIso _).map_top z') ⊗ₜ w) := by
  subst hi hj
  simp only [eqToHom_refl, PLCell.Iso.orientationEquiv_id]
  exact LinearEquiv.refl_apply _
-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The term of the differential of a product of generators at a stratum `((s, ⊤), ⊤)`. -/
private theorem intChainsLof_faceAt_prod_left (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n)
    (s : {s : (Y.base.cell g.idx).Idx // (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1})
    (hu : ((Y.prod Y').base.cell (g.idx, g'.idx)).dim ⊤ =
      ((Y.prod Y').base.cell (g.idx, g'.idx)).dim
        ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
          ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) + 1)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        (((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
          ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
            ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu)
        ((Y.prod Y').base.faceCoeff (g.idx, g'.idx) (((s.val, ⊤), ⊤)) hu
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
          g').cast (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
            (congrArg (fun k : ℕ => k + 1) h)))
        (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
          PLCell.circle ⊤ ⊤
          ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
            (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) := by
  have hs := g.dim_eq_sub_one_of_codimOne s.property
  have he : ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
      ((((s.val, ⊤) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu =
      (EquivariantFamily.prod (g.faceAt s.val hs) g').cast
        (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
          (congrArg (fun k : ℕ => k + 1) h)) := by
    rw [Generator.face_eq_faceAt, Generator.faceAt_cast,
      ← Generator.cast_faceAt _ _ (congrArg₂ (· + ·) (congrArg₂ (· + ·) hs g'.dim_top)
        (PLCell.circle_dim ⊤)),
      EquivariantFamily.faceAt_prod g g' s.val ⊤ hs g'.dim_top, Generator.faceAt_top]
  rw [prodBase_faceCoeff_left Y Y' g.idx g'.idx s.val s.property z z' w]
  refine (intChainsLof_eq_of_eq he _).trans ?_
  rw [orientationEquiv_eqToHom_prod_orientationProd_tmul (i := Y.base.faceIdx g.idx s.val) rfl
    (Y'.base.faceIdx_top g'.idx)]
  simp

/-- The term of the differential of a product of generators at a stratum `((⊤, t), ⊤)`. -/
private theorem intChainsLof_faceAt_prod_right (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n)
    (t : {t : (Y'.base.cell g'.idx).Idx //
      (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1})
    (hu : ((Y.prod Y').base.cell (g.idx, g'.idx)).dim ⊤ =
      ((Y.prod Y').base.cell (g.idx, g'.idx)).dim
        ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
          ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) + 1)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        (((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
          ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
            ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu)
        ((Y.prod Y').base.faceCoeff (g.idx, g'.idx) (((⊤, t.val), ⊤)) hu
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      (-1 : ℤ) ^ p • ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g
          (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
          ((Nat.add_right_comm p (q - 1) 1).trans (g'.add_sub_one_eq_of_codimOne (p := p + 1)
            t.property ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))))
        (((Y.base.cell g.idx).prod (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
          PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val)) ⊤ ⊤
            (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  have ht := g'.dim_eq_sub_one_of_codimOne t.property
  have he : ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h)).face
      ((((⊤, t.val) : ((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).Idx), ⊤) :
        ((Y.prod Y').base.cell (g.idx, g'.idx)).Idx) hu =
      (EquivariantFamily.prod g (g'.faceAt t.val ht)).cast
        ((Nat.add_right_comm p (q - 1) 1).trans (g'.add_sub_one_eq_of_codimOne (p := p + 1)
          t.property ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))) := by
    rw [Generator.face_eq_faceAt, Generator.faceAt_cast,
      ← Generator.cast_faceAt _ _ (congrArg₂ (· + ·) (congrArg₂ (· + ·) g.dim_top ht)
        (PLCell.circle_dim ⊤)),
      EquivariantFamily.faceAt_prod g g' ⊤ t.val g.dim_top ht, Generator.faceAt_top]
  have hp : (-1 : ℤ) ^ (Y.base.cell g.idx).dim ⊤ = (-1) ^ p := by rw [g.dim_top]
  rw [prodBase_faceCoeff_right Y Y' g.idx g'.idx t.val t.property z z' w, hp]
  refine (LinearMap.map_smul (((Y.prod Y').equivariantFamily (X × X')).intChainsLof _) _ _).trans ?_
  refine congrArg (fun x => (-1 : ℤ) ^ p • x) ((intChainsLof_eq_of_eq he _).trans ?_)
  rw [orientationEquiv_eqToHom_prod_orientationProd_tmul (j := Y'.base.faceIdx g'.idx t.val)
    (Y.base.faceIdx_top g.idx) rfl]
  simp

/-- The **Leibniz rule** for the differential of a product of equivariant generators `g` of
degree `p` and `g'` of degree `q`, with `p + q = n`, read in degree `n + 1`, on the orientation
`(z ⊗ z') ⊗ w`: the sum over the strata `s` of codimension one of the base cell of `g` of the
products of the faces of `g` at `s` with `g'`, plus `(-1) ^ p` times the sum over the strata `t` of
codimension one of the base cell of `g'` of the products of `g` with the faces of `g'` at `t`. -/
theorem intDifferential_intChainsLof_cast_prod (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (h : p + q = n) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential n
        (((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
          (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w))) =
      ∑ᶠ s : {s : (Y.base.cell g.idx).Idx //
          (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
            g').cast (g.sub_one_add_eq_of_codimOne (q := q + 1) s.property
              (congrArg (fun k : ℕ => k + 1) h)))
          (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
              (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) +
        (-1 : ℤ) ^ p •
          ∑ᶠ t : {t : (Y'.base.cell g'.idx).Idx //
              (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1},
            ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
              ((EquivariantFamily.prod g
                (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
                ((Nat.add_right_comm p (q - 1) 1).trans
                  (g'.add_sub_one_eq_of_codimOne (p := p + 1) t.property
                    ((Nat.add_right_comm p 1 q).trans (congrArg (fun k : ℕ => k + 1) h)))))
              (((Y.base.cell g.idx).prod
                  (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
                PLCell.circle ⊤ ⊤
                ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))
                  ⊤ ⊤ (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  refine (intDifferential_intChainsLof _ _).trans ?_
  have : IsEmpty {t : PLCell.circle.Idx // PLCell.circle.dim ⊤ = PLCell.circle.dim t + 1} :=
    ⟨fun t => by simpa using t.property⟩
  refine (PLCell.finsum_codimOne_prod
    (X := (Y.base.cell g.idx).prod (Y'.base.cell g'.idx)) (Y := PLCell.circle) _).trans
    ((add_eq_left.mpr (finsum_of_isEmpty _)).trans ?_)
  refine (PLCell.finsum_codimOne_prod (X := Y.base.cell g.idx) (Y := Y'.base.cell g'.idx) _).trans
    ?_
  rw [smul_finsum' _ (Set.toFinite _)]
  refine congrArg₂ (· + ·) (finsum_congr fun s => ?_) (finsum_congr fun t => ?_)
  · -- The face coefficient in the goal is indexed by the cast product, which is `(g.idx, g'.idx)`
    -- by definition; `congr 1` closes that equation much faster than `exact` or `rfl`.
    convert intChainsLof_faceAt_prod_left w g g' h s
      ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr
        (Or.inl ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff s.val ⊤).mpr (Or.inl ⟨s.property, rfl⟩),
          rfl⟩)) z z' using 2
    congr 1
  · -- The face coefficient in the goal is indexed by the cast product, which is `(g.idx, g'.idx)`
    -- by definition; `congr 1` closes that equation much faster than `exact` or `rfl`.
    convert intChainsLof_faceAt_prod_right w g g' h t
      ((PLCell.prod_dim_top_eq_dim_add_one_iff _ ⊤).mpr
        (Or.inl ⟨(PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ t.val).mpr (Or.inr ⟨rfl, t.property⟩),
          rfl⟩)) z z' using 2
    congr 1

end CircleMFSet

end SymplecticGeometry

end

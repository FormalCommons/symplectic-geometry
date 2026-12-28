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

The product of equivariant chains `SymplecticGeometry.CircleMFSet.intChainsCross w p q n h`, for
`p + q = n`, is the linear map from the tensor product of the equivariant chains of degrees `p` and
`q` to those of degree `n + 1` of `Y.prod Y'` on `X × X'` that sends `[g, z] ⊗ [g', z']` to the
product of generators at `(z ⊗ z') ⊗ w`. Like `SymplecticGeometry.CircleMFSet.intTransfer`, it
takes the orientation `w` of the model circle as an argument. Its Leibniz rule, degree by degree
(`SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross` and its cases where a degree
is zero), follows from the Leibniz rule on generators. The sign `(-1) ^ p` of that rule is the
sign of the differential of a tensor product of complexes on the summand of degrees `(p, q)`, so
the map on generators needs no sign. The definition and these proofs follow
`SymplecticGeometry.MFSet.intChainsCross` and
`SymplecticGeometry.MFSet.intDifferential_comp_intChainsCross` for MF-sets.

## Main definitions

* `SymplecticGeometry.CircleMFSet.intChainsCross`: the product of equivariant chains of degrees
  `p` and `q`.

## Main results

* `SymplecticGeometry.CircleMFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul`: the
  transport of orientations along `eqToHom` of cells of `Y.prod Y'`, on product orientations.
* `SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`: the Leibniz rule for
  the differential of a product of generators.
* `SymplecticGeometry.CircleMFSet.intChains_tensor_hom_ext`: linear maps out of the tensor product
  of two modules of equivariant chains are determined on generators.
* `SymplecticGeometry.CircleMFSet.intChainsCross_tmul`: the product of chains on two generators.
* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross`,
  `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_left`,
  `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsCross_zero_right`: the Leibniz
  rule for the product of equivariant chains.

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
  -- `simp` does not close this: the identity is on the orientation module of `⊤`, and the product
  -- orientation lies in that of `(⊤, ⊤)`, which agree only by definition (`PLCell.prod_top`).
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


/-! ### The product as a linear map -/

/-- Two linear maps out of the tensor product of the equivariant chains of degree `p` of `Y` on
`X` and of degree `q` of `Y'` on `X'` agree when they agree on the tensor products of elements of
the summands of generators. -/
theorem intChains_tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module ℤ M] {p q : ℕ}
    {f f' : (Y.equivariantFamily X).intChains p ⊗[ℤ] (Y'.equivariantFamily X').intChains q →ₗ[ℤ] M}
    (h : ∀ (g : (Y.equivariantFamily X).Generator p) (z : (Y.base.cell g.idx).orientation ⊤)
        (g' : (Y'.equivariantFamily X').Generator q) (z' : (Y'.base.cell g'.idx).orientation ⊤),
      f ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ (Y'.equivariantFamily X').intChainsLof g' z') =
        f' ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
          (Y'.equivariantFamily X').intChainsLof g' z')) :
    f = f' := by
  classical
  refine TensorProduct.ext' fun x y => ?_
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_tmul, map_add, map_add, hx, hx']
  | of g z =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [tmul_add, map_add, map_add, hy, hy']
    | of g' z' => simpa [intChainsLof_def, DirectSum.lof_eq_of] using h g z g' z'

variable (Y Y' X X') in
open scoped Classical in
/-- The **product of equivariant chains** of degree `p` of `Y` on `X` and of degree `q` of `Y'`
on `X'`, with values in the equivariant chains of degree `n + 1` of `Y.prod Y'` on `X × X'`, for
`p + q = n` and an orientation `w` of the model circle: it sends `[g, z] ⊗ [g', z']` to the
summand of the product of generators `EquivariantFamily.prod g g'`, read in degree `n + 1`, at the
orientation `(z ⊗ z') ⊗ w`. -/
def intChainsCross (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    (Y.equivariantFamily X).intChains p ⊗[ℤ] (Y'.equivariantFamily X').intChains q →ₗ[ℤ]
      ((Y.prod Y').equivariantFamily (X × X')).intChains (n + 1) :=
  DirectSum.toModule ℤ _ _
      (fun gg : (Y.equivariantFamily X).Generator p × (Y'.equivariantFamily X').Generator q =>
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
            ((EquivariantFamily.prod gg.1 gg.2).cast (congrArg (fun k : ℕ => k + 1) h)) ∘ₗ
          (((Y.base.cell gg.1.idx).prod (Y'.base.cell gg.2.idx)).orientationProd PLCell.circle
              ⊤ ⊤).toLinearMap ∘ₗ
            (TensorProduct.mk ℤ _ _).flip w ∘ₗ
              ((Y.base.cell gg.1.idx).orientationProd (Y'.base.cell gg.2.idx) ⊤ ⊤).toLinearMap) ∘ₗ
    (TensorProduct.directSum ℤ ℤ
        (fun g : (Y.equivariantFamily X).Generator p => (Y.base.cell g.idx).orientation ⊤)
        (fun g' : (Y'.equivariantFamily X').Generator q =>
          (Y'.base.cell g'.idx).orientation ⊤)).toLinearMap

variable (Y Y' X X') in
open scoped Classical in
/-- `SymplecticGeometry.CircleMFSet.intChainsCross` is the sum, over the pairs of generators, of
the products of generators at the orientations `(z ⊗ z') ⊗ w`, read through
`TensorProduct.directSum`. -/
theorem intChainsCross_def (w : PLCell.circle.orientation ⊤) (p q n : ℕ) (h : p + q = n) :
    intChainsCross Y Y' X X' w p q n h =
      DirectSum.toModule ℤ _ _
          (fun gg : (Y.equivariantFamily X).Generator p × (Y'.equivariantFamily X').Generator q =>
            ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
                ((EquivariantFamily.prod gg.1 gg.2).cast (congrArg (fun k : ℕ => k + 1) h)) ∘ₗ
              (((Y.base.cell gg.1.idx).prod (Y'.base.cell gg.2.idx)).orientationProd PLCell.circle
                  ⊤ ⊤).toLinearMap ∘ₗ
                (TensorProduct.mk ℤ _ _).flip w ∘ₗ
                  ((Y.base.cell gg.1.idx).orientationProd (Y'.base.cell gg.2.idx) ⊤ ⊤).toLinearMap)
          ∘ₗ
        (TensorProduct.directSum ℤ ℤ
            (fun g : (Y.equivariantFamily X).Generator p => (Y.base.cell g.idx).orientation ⊤)
            (fun g' : (Y'.equivariantFamily X').Generator q =>
              (Y'.base.cell g'.idx).orientation ⊤)).toLinearMap :=
  (rfl)

/-- The product of `[g, z]` and `[g', z']` is the product of generators
`EquivariantFamily.prod g g'`, read in degree `n + 1`, at the orientation `(z ⊗ z') ⊗ w`. -/
@[simp]
theorem intChainsCross_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ} (h : p + q = n)
    (g : (Y.equivariantFamily X).Generator p) (g' : (Y'.equivariantFamily X').Generator q)
    (z : (Y.base.cell g.idx).orientation ⊤) (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ (Y'.equivariantFamily X').intChainsLof g' z') =
      ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
        ((EquivariantFamily.prod g g').cast (congrArg (fun k : ℕ => k + 1) h))
        (((Y.base.cell g.idx).prod (Y'.base.cell g'.idx)).orientationProd PLCell.circle ⊤ ⊤
          ((Y.base.cell g.idx).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤ (z ⊗ₜ z') ⊗ₜ w)) := by
  classical
  rw [intChainsCross_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, intChainsLof_def,
    intChainsLof_def, TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  -- What is left is `LinearMap.comp_apply`, `LinearMap.flip_apply` and `TensorProduct.mk_apply`,
  -- which `rw` cannot use here: the orientation module of the stratum `(⊤, ⊤)` of a product cell
  -- is that of `⊤` only by definition (`PLCell.prod_top`), so the composite is not type-correct
  -- at reducible transparency.
  rfl

/-- The product of the differential of `[g, z]` with `[g', z']`: the first sum of the Leibniz rule
`SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`. -/
private theorem intChainsCross_intDifferential_tmul (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator (p + 1))
    (g' : (Y'.equivariantFamily X').Generator q) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intDifferential p ((Y.equivariantFamily X).intChainsLof g z) ⊗ₜ
          (Y'.equivariantFamily X').intChainsLof g' z') =
      ∑ᶠ s : {s : (Y.base.cell g.idx).Idx //
          (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property))
            g').cast (congrArg (fun k : ℕ => k + 1) h : p + 1 - 1 + q + 1 = n + 1))
          (((Y.base.cell (Y.base.faceIdx g.idx s.val)).prod (Y'.base.cell g'.idx)).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell (Y.base.faceIdx g.idx s.val)).orientationProd (Y'.base.cell g'.idx) ⊤ ⊤
              (Y.base.faceCoeff g.idx s.val s.property z ⊗ₜ z') ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- `g.face s _` is `g.faceAt s _` (`Generator.face_eq_faceAt`), and the casts of the two products
  -- differ only in their proofs.
  exact intChainsCross_tmul w h (g.face s.val s.property) g' _ z'

/-- The product of `[g, z]` with the differential of `[g', z']`: the second sum of the Leibniz
rule `SymplecticGeometry.CircleMFSet.intDifferential_intChainsLof_cast_prod`, without its sign. -/
private theorem intChainsCross_tmul_intDifferential (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + q = n) (g : (Y.equivariantFamily X).Generator p)
    (g' : (Y'.equivariantFamily X').Generator (q + 1)) (z : (Y.base.cell g.idx).orientation ⊤)
    (z' : (Y'.base.cell g'.idx).orientation ⊤) :
    intChainsCross Y Y' X X' w p q n h
        ((Y.equivariantFamily X).intChainsLof g z ⊗ₜ
          (Y'.equivariantFamily X').intDifferential q
            ((Y'.equivariantFamily X').intChainsLof g' z')) =
      ∑ᶠ t : {t : (Y'.base.cell g'.idx).Idx //
          (Y'.base.cell g'.idx).dim ⊤ = (Y'.base.cell g'.idx).dim t + 1},
        ((Y.prod Y').equivariantFamily (X × X')).intChainsLof
          ((EquivariantFamily.prod g
            (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
            (congrArg (fun k : ℕ => k + 1) h : p + (q + 1 - 1) + 1 = n + 1))
          (((Y.base.cell g.idx).prod
              (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))).orientationProd
            PLCell.circle ⊤ ⊤
            ((Y.base.cell g.idx).orientationProd (Y'.base.cell (Y'.base.faceIdx g'.idx t.val))
              ⊤ ⊤ (z ⊗ₜ Y'.base.faceCoeff g'.idx t.val t.property z') ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, tmul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- As in `intChainsCross_intDifferential_tmul`: the generators agree by `face_eq_faceAt`.
  exact intChainsCross_tmul w h g (g'.face t.val t.property) z _

/-- A sum over the strata of codimension one of the base cell of an equivariant generator of
degree zero is zero, as there are none. -/
private theorem finsum_codimOne_eq_zero {Z : CircleMFSet.{v}} {M : Type*} [AddCommMonoid M]
    (g : (Z.equivariantFamily X).Generator 0)
    (f : {s : (Z.base.cell g.idx).Idx //
      (Z.base.cell g.idx).dim ⊤ = (Z.base.cell g.idx).dim s + 1} → M) :
    ∑ᶠ s, f s = 0 :=
  have : IsEmpty {s : (Z.base.cell g.idx).Idx //
      (Z.base.cell g.idx).dim ⊤ = (Z.base.cell g.idx).dim s + 1} :=
    ⟨fun s => by have := g.dim_top; have := s.property; omega⟩
  finsum_of_isEmpty f

/-- The **Leibniz rule** for the product of equivariant chains: on chains of degrees `p + 1` and
`q + 1`, the differential of the product is the product with the differential of the first
factor, plus `(-1) ^ (p + 1)` times the product with the differential of the second. -/
theorem intDifferential_comp_intChainsCross (w : PLCell.circle.orientation ⊤) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w p (q + 1) n (by omega) ∘ₗ
          ((Y.equivariantFamily X).intDifferential p).rTensor
            ((Y'.equivariantFamily X').intChains (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          intChainsCross Y Y' X X' w (p + 1) q n (by omega) ∘ₗ
            ((Y'.equivariantFamily X').intDifferential q).lTensor
              ((Y.equivariantFamily X).intChains (p + 1)) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_intDifferential_tmul,
    intChainsCross_tmul_intDifferential]

/-- The Leibniz rule for the product of equivariant chains of degrees `0` and `q + 1`: the
differential of the product is the product with the differential of the second factor. -/
theorem intDifferential_comp_intChainsCross_zero_left (w : PLCell.circle.orientation ⊤) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w 0 (q + 1) (n + 1) h =
      intChainsCross Y Y' X X' w 0 q n (by omega) ∘ₗ
        ((Y'.equivariantFamily X').intDifferential q).lTensor
          ((Y.equivariantFamily X).intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_tmul_intDifferential,
    finsum_codimOne_eq_zero g, zero_add, pow_zero, one_smul]

/-- The Leibniz rule for the product of equivariant chains of degrees `p + 1` and `0`: the
differential of the product is the product with the differential of the first factor. -/
theorem intDifferential_comp_intChainsCross_zero_right (w : PLCell.circle.orientation ⊤)
    {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((Y.prod Y').equivariantFamily (X × X')).intDifferential (n + 1) ∘ₗ
        intChainsCross Y Y' X X' w (p + 1) 0 (n + 1) h =
      intChainsCross Y Y' X X' w p 0 n (by omega) ∘ₗ
        ((Y.equivariantFamily X).intDifferential p).rTensor
          ((Y'.equivariantFamily X').intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' z' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod w g g' h, intChainsCross_intDifferential_tmul,
    finsum_codimOne_eq_zero g', smul_zero, add_zero]

end CircleMFSet

end SymplecticGeometry

end

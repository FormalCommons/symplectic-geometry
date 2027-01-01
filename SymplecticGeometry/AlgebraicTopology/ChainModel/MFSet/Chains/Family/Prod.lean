/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.FaceCoeff.Prod
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod
public import Mathlib.Algebra.Homology.Monoidal
public import SymplecticGeometry.Algebra.Homology.Monoidal.TensorDesc
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Products of generators and the cross product of chains of families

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
in the first factor and `(⊤, t)` with `t` of codimension one in the second. Splitting the sum over
them (`SymplecticGeometry.PLCell.finsum_codimOne_prod`), with the face coefficients of `Y.prod Y'`
at each kind (`SymplecticGeometry.MFSet.faceCoeff_prod_left`,
`SymplecticGeometry.MFSet.faceCoeff_prod_right`, in `MFSet/Chains/FaceCoeff/Prod.lean`), gives the
Leibniz rule for the differential of a product of generators of degrees `p` and `q`
[Pardon2016, §8.7]: the faces of the first factor with the second, plus `(-1) ^ p` times the first
factor with the faces of the second. As `p + q` is not `n + 1` by definition, the product is read
in degree `n + 1` through `SymplecticGeometry.MFSet.Family.Generator.cast`.

The **cross product** of chains over `ℤ` under `P` is, on the summand of degrees `(p, q)`, the
linear map `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` that sends `[g, z] ⊗ [g', w]`
to the product of generators `P.prod g g'` with the product orientation of `z` and `w`
(`PLCell.orientationProd`) [Pardon2016, §8.7]. Its Leibniz rule, degree by degree
(`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross` and its cases where
a degree is zero), is the Leibniz rule on generators. The differential of the tensor product of
complexes indexed by `ComplexShape.down ℕ` is `d ⊗ 1 + (-1) ^ p • 1 ⊗ d` on the summand of degrees
`(p, q)` (`ComplexShape.ε_down_ℕ`), which is the sign of that rule, so the map on generators needs
no sign, and these maps form the morphism of complexes
`SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` from
`F.intChainComplex ⊗ F'.intChainComplex` to `G.intChainComplex`.

For a commutative ring `R`, the chains over `R` are those over `ℤ` with their scalars extended to
`R`, and the cross product over `R` on the summand of degrees `(p, q)` is the base change
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross` of the cross product over `ℤ`, through
Mathlib's `TensorProduct.AlgebraTensorModule.distribBaseChange`. It sends
`[g, r ⊗ z] ⊗ [g', s ⊗ w]` to the product of generators `P.prod g g'` at `r * s` times the product
orientation of `z` and `w`. Its Leibniz rule is that over `ℤ`, on the elements `1 ⊗ x`, which span
the chains over `R` (`SymplecticGeometry.MFSet.Family.chains_tensor_hom_ext`), and these maps form
the morphism of complexes `SymplecticGeometry.MFSet.Family.Pairing.chainsProd`.

Both `SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` and
`SymplecticGeometry.MFSet.Family.Pairing.chainsProd` are built by
`ChainComplex.linearTensorDesc` (`SymplecticGeometry/Algebra/Homology/Monoidal/TensorDesc.lean`),
the form of `ChainComplex.tensorDesc` for modules, from the cross products in each pair of degrees
and their Leibniz rules as equations of linear maps; that construction adapts the proof that Tau
Ceti's `cubicalCrossProduct`
(`TauCeti/AlgebraicTopology/Singular/Cubical/CrossProduct/Complex.lean`) commutes with the
differentials.

The cross product over `ℤ` is natural in morphisms of MF-sets
(`SymplecticGeometry.MFSet.Family.Pairing.intChainsPushforward_comp_intChainsCross`): for
morphisms of families `φ` over `f`, `φ'` over `f'` and `ψ` over `MFSet.prodMap f f'` such that
`ψ` sends the product under `P` of two generators to the product under `P₁` of their images, the
map of chains of `ψ` after the cross product under `P` is the cross product under `P₁` after the
maps of chains of `φ` and `φ'`. The isomorphism of cells of `MFSet.prodMap f f'` is the product
of those of `f` and `f'`, so the transport of a product orientation along it is the product of
the transports (`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`). The cross products of
chains of MF-sets on spaces, of equivariant chains of circle MF-sets, and of equivariant chains
with chains of an MF-set get their naturality in morphisms from this lemma.

The cross product over `ℤ` is also natural in morphisms of families over the same MF-sets
(`SymplecticGeometry.MFSet.Family.Pairing.intChainsMap_comp_intChainsCross`), under the same
hypothesis on products of generators. These morphisms keep the index of a generator, so the
orientations are unchanged. The cross products of chains of MF-sets on spaces, of equivariant
chains of circle MF-sets, and of equivariant chains with chains of an MF-set get their naturality
in maps of spaces from this lemma.

The naturality of the cross product over `R`, in maps between two pairings, follows from
naturality over `ℤ` in the same way for every pairing: base change to `R` sends a square of
`ℤ`-linear maps commuting with the cross products over `ℤ` to a square commuting with those over
`R` (`SymplecticGeometry.MFSet.Family.Pairing.baseChange_comp_chainsCross`). Squares of the cross
products in each pair of degrees give the square of the morphisms of complexes by
`ChainComplex.linearTensorDesc_naturality`, the form for modules of
`ChainComplex.tensorDesc_naturality`. Such equations of two maps out of a tensor product of two
modules of chains over `R`, as in these squares, come from one comparison: two `R`-linear maps that
take `(1 ⊗ a) ⊗ (1 ⊗ b)` to `1` tensored with the values at `a ⊗ b` of two `ℤ`-linear maps are
related by an integer sign `ε` when those `ℤ`-linear maps are
(`SymplecticGeometry.MFSet.Family.eq_smul_of_intChains₂`, and
`SymplecticGeometry.MFSet.Family.eq_of_intChains₂` without a sign). The signs of all these
comparisons over `R` are integers acting on `R`-linear maps, as over `ℤ`.

Associativity over `R` of the products of chains of three families follows from associativity
over `ℤ` in the same way: when every map in the two triple composites is a base change of a
`ℤ`-linear map, an equation of the composites over `ℤ` gives the same equation over `R`
(`SymplecticGeometry.MFSet.Family.comp_rTensor_eq_of_intChains`). The same holds for an equation
with an integer sign on the right
(`SymplecticGeometry.MFSet.Family.comp_rTensor_eq_smul_of_intChains`), and for one in which the
right side interchanges the last two factors by `TensorProduct.rightComm`
(`SymplecticGeometry.MFSet.Family.comp_rTensor_eq_smul_rightComm_of_intChains`).
All three come from one comparison: two `R`-linear maps out of a triple tensor product of chains
over `R` that take the elements `1 ⊗ a` to `1` tensored with the values of two `ℤ`-linear maps
are proportional by an integer `ε` when those `ℤ`-linear maps are
(`SymplecticGeometry.MFSet.Family.eq_smul_of_intChains`), and the left side of each equation is
computed on such elements once
(`SymplecticGeometry.MFSet.Family.comp_rTensor_apply_of_intChains`).

## Main definitions

* `SymplecticGeometry.MFSet.Family.Pairing`: a pairing of families over two MF-sets into a family
  over their product.
* `SymplecticGeometry.MFSet.Family.Pairing.prod`: the product of generators.
* `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross`: the cross product of chains of degrees
  `p` and `q`.
* `SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross`: the cross product as a morphism
  of complexes.
* `SymplecticGeometry.MFSet.Family.Pairing.chainsCross`: the cross product of chains over a
  commutative ring `R` of degrees `p` and `q`.
* `SymplecticGeometry.MFSet.Family.Pairing.chainsProd`: the cross product over `R` as a morphism of
  complexes.

## Main results

* `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod`,
  `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod_left`,
  `SymplecticGeometry.MFSet.Family.Pairing.faceAt_prod_right`: the faces of a product of
  generators.
* `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`: the Leibniz
  rule for the differential of a product of generators.
* `SymplecticGeometry.MFSet.Family.intChains_tensor_hom_ext`,
  `SymplecticGeometry.MFSet.Family.chains_tensor_hom_ext`: linear maps out of a tensor product of
  chains are determined on generators.
* `SymplecticGeometry.MFSet.Family.intChains_tensor_tensor_hom_ext`,
  `SymplecticGeometry.MFSet.Family.chains_tensor_tensor_hom_ext`: the same for an iterated tensor
  product of the chains of three families.
* `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross_tmul`: the cross product of two
  generators.
* `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross`: the Leibniz rule
  for the cross product of chains.
* `SymplecticGeometry.MFSet.Family.Pairing.ιTensorObj_intChainComplexCross_f`,
  `SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross_f_ιTensorObj_tmul`: the morphism of
  complexes on the summand of degrees `(p, q)`, and on two generators.
* `SymplecticGeometry.MFSet.Family.Pairing.chainsCross_tmul_tmul`,
  `SymplecticGeometry.MFSet.Family.Pairing.chainsCross_chainsLof_tmul`: the cross product over `R`
  on pure tensors and on two generators.
* `SymplecticGeometry.MFSet.Family.Pairing.chains_d_comp_chainsCross`: the Leibniz rule over `R`.
* `SymplecticGeometry.MFSet.Family.Pairing.ιTensorObj_chainsProd_f`,
  `SymplecticGeometry.MFSet.Family.Pairing.chainsProd_f_ιTensorObj_chainsLof_tmul`: the morphism of
  complexes over `R` on the summand of degrees `(p, q)`, and on two generators.
* `SymplecticGeometry.MFSet.Family.Pairing.intChainsPushforward_comp_intChainsCross`: naturality
  of the cross product over `ℤ` in morphisms of MF-sets.
* `SymplecticGeometry.MFSet.Family.Pairing.intChainsMap_comp_intChainsCross`: naturality of
  the cross product over `ℤ` in morphisms of families.
* `SymplecticGeometry.MFSet.Family.Pairing.baseChange_comp_chainsCross`: naturality of the cross
  product over `R`, from that over `ℤ`, in maps between two pairings.
* `SymplecticGeometry.MFSet.Family.eq_smul_of_intChains₂`,
  `SymplecticGeometry.MFSet.Family.eq_of_intChains₂`: maps of chains over `R` out of a tensor
  product of two modules of chains that are equal, or equal up to an integer sign, because maps
  over `ℤ` are.
* `SymplecticGeometry.MFSet.Family.eq_smul_of_intChains`: maps of chains over `R` out of a triple
  tensor product that are integer multiples of each other because maps over `ℤ` are.
* `SymplecticGeometry.MFSet.Family.comp_rTensor_eq_of_intChains`: an associativity equation of
  maps of chains over `R` from the same equation over `ℤ`.
* `SymplecticGeometry.MFSet.Family.comp_rTensor_eq_smul_of_intChains` and
  `SymplecticGeometry.MFSet.Family.comp_rTensor_eq_smul_rightComm_of_intChains`: the same, up to an
  integer sign, for the associator and for the interchange of the last two factors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/
public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace SymplecticGeometry

universe u v v' v'' w t u₁ u₂ u₃ u₄ u₅ v₁ v₁' w₁ w₂ w₃ w₄ w₅

namespace MFSet

variable {Y Y' Y'' : MFSet.{u}}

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

/-! ### Linear maps out of a tensor product of chains -/

/-- Two linear maps out of the tensor product of the chains of degree `p` of a family `F` and of
degree `q` of a family `F'` agree when they agree on the tensor products of elements of the
summands of generators. -/
theorem intChains_tensor_hom_ext {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {M : Type*}
    [AddCommMonoid M] [Module ℤ M] {p q : ℕ} {f f' : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] M}
    (h : ∀ (g : F.Generator p) (z : (Y.cell g.idx).orientation ⊤) (g' : F'.Generator q)
      (w : (Y'.cell g'.idx).orientation ⊤),
      f (intChainsLof g z ⊗ₜ intChainsLof g' w) = f' (intChainsLof g z ⊗ₜ intChainsLof g' w)) :
    f = f' :=
  TensorProduct.ext <| intChains_hom_ext fun g => LinearMap.ext fun z =>
    intChains_hom_ext fun g' => LinearMap.ext fun w => by simpa using h g z g' w

/-- Two linear maps out of the iterated tensor product of the chains of degree `p` of a family `F`,
of degree `q` of a family `F'` and of degree `r` of a family `F''` agree when they agree on the
iterated tensor products of elements of the summands of generators. -/
theorem intChains_tensor_tensor_hom_ext {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {M : Type*} [AddCommMonoid M] [Module ℤ M] {p q r : ℕ}
    {f f' : (F.intChains p ⊗[ℤ] F'.intChains q) ⊗[ℤ] F''.intChains r →ₗ[ℤ] M}
    (h : ∀ (g : F.Generator p) (z : (Y.cell g.idx).orientation ⊤) (g' : F'.Generator q)
      (w : (Y'.cell g'.idx).orientation ⊤) (g'' : F''.Generator r)
      (v : (Y''.cell g''.idx).orientation ⊤),
      f ((intChainsLof g z ⊗ₜ intChainsLof g' w) ⊗ₜ intChainsLof g'' v) =
        f' ((intChainsLof g z ⊗ₜ intChainsLof g' w) ⊗ₜ intChainsLof g'' v)) :
    f = f' := by
  classical
  refine TensorProduct.ext (intChains_tensor_hom_ext fun g z g' w => ?_)
  refine intChains_hom_ext fun g'' => LinearMap.ext fun v => ?_
  simpa using h g z g' w g'' v

section Ring

variable {R : Type t} [CommRing R]

/-- Two `R`-linear maps out of the tensor product over `R` of the chains of degree `p` of a family
`F` and of degree `q` of a family `F'` agree when they agree on the tensor products of the elements
`1 ⊗ a` and `1 ⊗ b`, for chains `a` and `b` over `ℤ`. -/
theorem chains_tensor_hom_ext {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {M : Type*}
    [AddCommMonoid M] [Module R M] {p q : ℕ}
    {f f' : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] M}
    (h : ∀ (a : F.intChains p) (b : F'.intChains q),
      f ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = f' ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b))) :
    f = f' :=
  TensorProduct.ext (LinearMap.ext_one_tmul₂ (σ := RingHom.id R)
    (g₁ := (TensorProduct.mk R _ _).compr₂ f) (g₂ := (TensorProduct.mk R _ _).compr₂ f')
    (by simpa using h))

/-- Two `R`-linear maps `f` and `g` out of the tensor product over `R` of chains over `R` satisfy
`f = ε • g`, for an integer `ε`, when they send each `(1 ⊗ a) ⊗ (1 ⊗ b)` to `1 ⊗ f₀ (a ⊗ b)` and
`1 ⊗ g₀ (a ⊗ b)` for `ℤ`-linear maps `f₀` and `g₀` of chains over `ℤ` with `f₀ = ε • g₀`. -/
theorem eq_smul_of_intChains₂ {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {Z : MFSet.{u₁}}
    {H : Family.{u₁, w₁} Z} {p q n : ℕ}
    {f g : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (H.chains R).X n}
    {f₀ g₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] H.intChains n} {ε : ℤ}
    (hf : ∀ a b, f ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = 1 ⊗ₜ f₀ (a ⊗ₜ b))
    (hg : ∀ a b, g ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = 1 ⊗ₜ g₀ (a ⊗ₜ b))
    (h : f₀ = ε • g₀) :
    f = ε • g := by
  refine chains_tensor_hom_ext fun a b => ?_
  rw [hf, LinearMap.smul_apply, hg, h, LinearMap.smul_apply, TensorProduct.tmul_smul]

/-- The form of `SymplecticGeometry.MFSet.Family.eq_smul_of_intChains₂` without a sign: two
`R`-linear maps `f` and `g` out of the tensor product over `R` of chains over `R` agree when they
send each `(1 ⊗ a) ⊗ (1 ⊗ b)` to `1 ⊗ f₀ (a ⊗ b)` and `1 ⊗ g₀ (a ⊗ b)` for `ℤ`-linear maps `f₀`
and `g₀` of chains over `ℤ` with `f₀ = g₀`. -/
theorem eq_of_intChains₂ {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {Z : MFSet.{u₁}}
    {H : Family.{u₁, w₁} Z} {p q n : ℕ}
    {f g : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (H.chains R).X n}
    {f₀ g₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] H.intChains n}
    (hf : ∀ a b, f ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = 1 ⊗ₜ f₀ (a ⊗ₜ b))
    (hg : ∀ a b, g ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = 1 ⊗ₜ g₀ (a ⊗ₜ b)) (h : f₀ = g₀) :
    f = g := by
  simpa using eq_smul_of_intChains₂ (ε := 1) hf hg (by rwa [one_smul])

/-- Two `R`-linear maps out of the iterated tensor product over `R` of the chains of degree `p` of a
family `F`, of degree `q` of a family `F'` and of degree `r` of a family `F''` agree when they agree
on the iterated tensor products of the elements `1 ⊗ a`, `1 ⊗ b` and `1 ⊗ c`, for chains `a`, `b`
and `c` over `ℤ`. -/
theorem chains_tensor_tensor_hom_ext {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {M : Type*} [AddCommMonoid M] [Module R M] {p q r : ℕ}
    {f f' : ((F.chains R).X p ⊗[R] (F'.chains R).X q) ⊗[R] (F''.chains R).X r →ₗ[R] M}
    (h : ∀ (a : F.intChains p) (b : F'.intChains q) (c : F''.intChains r),
      f (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) = f' (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c))) :
    f = f' := by
  refine TensorProduct.ext (chains_tensor_hom_ext fun a b => LinearMap.ext fun y => ?_)
  induction y using TensorProduct.inductionOn with
  | tmul s c =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    simpa using congrArg (s • ·) (h a b c)
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']

/-- Two `R`-linear maps `f` and `g` out of the iterated tensor product over `R` of chains over `R`
satisfy `f = ε • g`, for an integer `ε`, when they send each
`((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)` to `1 ⊗ f₀ ((a ⊗ b) ⊗ c)` and `1 ⊗ g₀ ((a ⊗ b) ⊗ c)` for
`ℤ`-linear maps `f₀` and `g₀` of chains over `ℤ` with `f₀ = ε • g₀`. -/
theorem eq_smul_of_intChains {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {Z : MFSet.{u₁}} {H : Family.{u₁, w₁} Z} {p q r n : ℕ}
    {f g : ((F.chains R).X p ⊗[R] (F'.chains R).X q) ⊗[R] (F''.chains R).X r →ₗ[R]
      (H.chains R).X n}
    {f₀ g₀ : (F.intChains p ⊗[ℤ] F'.intChains q) ⊗[ℤ] F''.intChains r →ₗ[ℤ] H.intChains n}
    {ε : ℤ}
    (hf : ∀ a b c, f (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) = 1 ⊗ₜ f₀ ((a ⊗ₜ b) ⊗ₜ c))
    (hg : ∀ a b c, g (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) = 1 ⊗ₜ g₀ ((a ⊗ₜ b) ⊗ₜ c))
    (h : f₀ = ε • g₀) :
    f = ε • g := by
  refine chains_tensor_tensor_hom_ext fun a b c => ?_
  rw [hf, LinearMap.smul_apply, hg, h, LinearMap.smul_apply, TensorProduct.tmul_smul]

/-- The composite `φ ∘ ψ ∘ ν ∘ (μ ⊗ id)` of `R`-linear maps of chains that come from `ℤ`-linear maps
`μ₀`, `ν₀`, `ψ₀` and `φ₀` sends `((1 ⊗ a) ⊗ (1 ⊗ b)) ⊗ (1 ⊗ c)` to `1 ⊗ z`, where `z` is the value
at `(a ⊗ b) ⊗ c` of `φ₀ ∘ ψ₀ ∘ ν₀ ∘ (μ₀ ⊗ id)`. Here `μ` and `ν` send `(r ⊗ x) ⊗ (s ⊗ y)` to
`(r * s) ⊗ z`, where `z` is the value at `x ⊗ y` of `μ₀` or `ν₀`, and `ψ` and `φ` are the base
changes of `ψ₀` and `φ₀`. -/
theorem comp_rTensor_apply_of_intChains {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {Z₁ : MFSet.{u₁}} {Z₂ : MFSet.{u₂}} {Z₃ : MFSet.{u₃}}
    {Z₄ : MFSet.{u₄}} {G : Family.{u₁, w₁} Z₁} {H : Family.{u₂, w₂} Z₂}
    {H' : Family.{u₃, w₃} Z₃} {H'' : Family.{u₄, w₄} Z₄} {p q r m n : ℕ}
    {μ : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (G.chains R).X m}
    {ν : (G.chains R).X m ⊗[R] (F''.chains R).X r →ₗ[R] (H.chains R).X n}
    {ψ : (H.chains R).X n →ₗ[R] (H'.chains R).X n} {φ : (H'.chains R).X n →ₗ[R] (H''.chains R).X n}
    {μ₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] G.intChains m}
    {ν₀ : G.intChains m ⊗[ℤ] F''.intChains r →ₗ[ℤ] H.intChains n}
    {ψ₀ : H.intChains n →ₗ[ℤ] H'.intChains n} {φ₀ : H'.intChains n →ₗ[ℤ] H''.intChains n}
    (hμ : ∀ (r s : R) a b, μ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) = (r * s) ⊗ₜ μ₀ (a ⊗ₜ b))
    (hν : ∀ (r s : R) x c, ν ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ ν₀ (x ⊗ₜ c))
    (hψ : ∀ x : R ⊗[ℤ] H.intChains n, ψ x = ψ₀.baseChange R x)
    (hφ : ∀ x : R ⊗[ℤ] H'.intChains n, φ x = φ₀.baseChange R x)
    (a : F.intChains p) (b : F'.intChains q) (c : F''.intChains r) :
    (φ ∘ₗ ψ ∘ₗ ν ∘ₗ μ.rTensor ((F''.chains R).X r)) (((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) ⊗ₜ (1 ⊗ₜ c)) =
      1 ⊗ₜ (φ₀ ∘ₗ ψ₀ ∘ₗ ν₀ ∘ₗ μ₀.rTensor (F''.intChains r)) ((a ⊗ₜ b) ⊗ₜ c) := by
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
  rw [hμ, mul_one, hν, mul_one, hψ, LinearMap.baseChange_tmul, hφ, LinearMap.baseChange_tmul]

/-- **Associativity up to a sign over `R` from associativity up to a sign over `ℤ`.** Let `μ`, `ν`,
`κ` and `ρ` be `R`-linear maps out of tensor products over `R` of chains over `R` that send
`(r ⊗ x) ⊗ (s ⊗ y)` to `(r * s) ⊗ z`, where `z` is the value at `x ⊗ y` of a `ℤ`-linear map `μ₀`,
`ν₀`, `κ₀` or `ρ₀`, and let `φ` and `ψ` be `R`-linear maps of chains over `R` that are the base
changes of `ℤ`-linear maps `φ₀` and `ψ₀`. If `φ₀ ∘ ψ₀ ∘ ν₀ ∘ (μ₀ ⊗ id) = ε • (ρ₀ ∘ (id ⊗ κ₀) ∘ α)`
over `ℤ` for an integer `ε`, where `α` is the associator of tensor products, then
`φ ∘ ψ ∘ ν ∘ (μ ⊗ id) = ε • (ρ ∘ (id ⊗ κ) ∘ α)` over `R`. -/
theorem comp_rTensor_eq_smul_of_intChains {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {Z₁ : MFSet.{u₁}} {Z₂ : MFSet.{u₂}} {Z₃ : MFSet.{u₃}}
    {Z₄ : MFSet.{u₄}} {Z₅ : MFSet.{u₅}} {G : Family.{u₁, w₁} Z₁} {H : Family.{u₂, w₂} Z₂}
    {H' : Family.{u₃, w₃} Z₃} {H'' : Family.{u₄, w₄} Z₄} {K : Family.{u₅, w₅} Z₅}
    {p q r m n k : ℕ}
    {μ : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (G.chains R).X m}
    {ν : (G.chains R).X m ⊗[R] (F''.chains R).X r →ₗ[R] (H.chains R).X n}
    {ψ : (H.chains R).X n →ₗ[R] (H'.chains R).X n} {φ : (H'.chains R).X n →ₗ[R] (H''.chains R).X n}
    {κ : (F'.chains R).X q ⊗[R] (F''.chains R).X r →ₗ[R] (K.chains R).X k}
    {ρ : (F.chains R).X p ⊗[R] (K.chains R).X k →ₗ[R] (H''.chains R).X n}
    {μ₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] G.intChains m}
    {ν₀ : G.intChains m ⊗[ℤ] F''.intChains r →ₗ[ℤ] H.intChains n}
    {ψ₀ : H.intChains n →ₗ[ℤ] H'.intChains n} {φ₀ : H'.intChains n →ₗ[ℤ] H''.intChains n}
    {κ₀ : F'.intChains q ⊗[ℤ] F''.intChains r →ₗ[ℤ] K.intChains k}
    {ρ₀ : F.intChains p ⊗[ℤ] K.intChains k →ₗ[ℤ] H''.intChains n} {ε : ℤ}
    (hμ : ∀ (r s : R) a b, μ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) = (r * s) ⊗ₜ μ₀ (a ⊗ₜ b))
    (hν : ∀ (r s : R) x c, ν ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ ν₀ (x ⊗ₜ c))
    (hψ : ∀ x : R ⊗[ℤ] H.intChains n, ψ x = ψ₀.baseChange R x)
    (hφ : ∀ x : R ⊗[ℤ] H'.intChains n, φ x = φ₀.baseChange R x)
    (hκ : ∀ (r s : R) b c, κ ((r ⊗ₜ b) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ κ₀ (b ⊗ₜ c))
    (hρ : ∀ (r s : R) a y, ρ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ y)) = (r * s) ⊗ₜ ρ₀ (a ⊗ₜ y))
    (h : φ₀ ∘ₗ ψ₀ ∘ₗ ν₀ ∘ₗ μ₀.rTensor (F''.intChains r) =
      ε • (ρ₀ ∘ₗ κ₀.lTensor (F.intChains p) ∘ₗ (TensorProduct.assoc ℤ _ _ _).toLinearMap)) :
    φ ∘ₗ ψ ∘ₗ ν ∘ₗ μ.rTensor ((F''.chains R).X r) =
      ε • (ρ ∘ₗ κ.lTensor ((F.chains R).X p) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap) := by
  refine eq_smul_of_intChains (comp_rTensor_apply_of_intChains hμ hν hψ hφ) (fun a b c => ?_) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  rw [hκ, mul_one, hρ, mul_one]

/-- **Associativity over `R` from associativity over `ℤ`.** The form of
`SymplecticGeometry.MFSet.Family.comp_rTensor_eq_smul_of_intChains` without a sign: if
`φ₀ ∘ ψ₀ ∘ ν₀ ∘ (μ₀ ⊗ id) = ρ₀ ∘ (id ⊗ κ₀) ∘ α` over `ℤ`, where `α` is the associator of tensor
products, then `φ ∘ ψ ∘ ν ∘ (μ ⊗ id) = ρ ∘ (id ⊗ κ) ∘ α` over `R`. -/
theorem comp_rTensor_eq_of_intChains {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
    {F'' : Family.{u, v''} Y''} {Z₁ : MFSet.{u₁}} {Z₂ : MFSet.{u₂}} {Z₃ : MFSet.{u₃}}
    {Z₄ : MFSet.{u₄}} {Z₅ : MFSet.{u₅}} {G : Family.{u₁, w₁} Z₁} {H : Family.{u₂, w₂} Z₂}
    {H' : Family.{u₃, w₃} Z₃} {H'' : Family.{u₄, w₄} Z₄} {K : Family.{u₅, w₅} Z₅}
    {p q r m n k : ℕ}
    {μ : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (G.chains R).X m}
    {ν : (G.chains R).X m ⊗[R] (F''.chains R).X r →ₗ[R] (H.chains R).X n}
    {ψ : (H.chains R).X n →ₗ[R] (H'.chains R).X n} {φ : (H'.chains R).X n →ₗ[R] (H''.chains R).X n}
    {κ : (F'.chains R).X q ⊗[R] (F''.chains R).X r →ₗ[R] (K.chains R).X k}
    {ρ : (F.chains R).X p ⊗[R] (K.chains R).X k →ₗ[R] (H''.chains R).X n}
    {μ₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] G.intChains m}
    {ν₀ : G.intChains m ⊗[ℤ] F''.intChains r →ₗ[ℤ] H.intChains n}
    {ψ₀ : H.intChains n →ₗ[ℤ] H'.intChains n} {φ₀ : H'.intChains n →ₗ[ℤ] H''.intChains n}
    {κ₀ : F'.intChains q ⊗[ℤ] F''.intChains r →ₗ[ℤ] K.intChains k}
    {ρ₀ : F.intChains p ⊗[ℤ] K.intChains k →ₗ[ℤ] H''.intChains n}
    (hμ : ∀ (r s : R) a b, μ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) = (r * s) ⊗ₜ μ₀ (a ⊗ₜ b))
    (hν : ∀ (r s : R) x c, ν ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ ν₀ (x ⊗ₜ c))
    (hψ : ∀ x : R ⊗[ℤ] H.intChains n, ψ x = ψ₀.baseChange R x)
    (hφ : ∀ x : R ⊗[ℤ] H'.intChains n, φ x = φ₀.baseChange R x)
    (hκ : ∀ (r s : R) b c, κ ((r ⊗ₜ b) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ κ₀ (b ⊗ₜ c))
    (hρ : ∀ (r s : R) a y, ρ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ y)) = (r * s) ⊗ₜ ρ₀ (a ⊗ₜ y))
    (h : φ₀ ∘ₗ ψ₀ ∘ₗ ν₀ ∘ₗ μ₀.rTensor (F''.intChains r) =
      ρ₀ ∘ₗ κ₀.lTensor (F.intChains p) ∘ₗ (TensorProduct.assoc ℤ _ _ _).toLinearMap) :
    φ ∘ₗ ψ ∘ₗ ν ∘ₗ μ.rTensor ((F''.chains R).X r) =
      ρ ∘ₗ κ.lTensor ((F.chains R).X p) ∘ₗ (TensorProduct.assoc R _ _ _).toLinearMap := by
  simpa using comp_rTensor_eq_smul_of_intChains (ε := 1) hμ hν hψ hφ hκ hρ (by rwa [one_smul])

/-- **Commutativity up to a sign over `R` from commutativity up to a sign over `ℤ`.** Let `μ`,
`ν`, `κ` and `ρ` be `R`-linear maps out of tensor products over `R` of chains over `R` that send
`(r ⊗ x) ⊗ (s ⊗ y)` to `(r * s) ⊗ z`, where `z` is the value at `x ⊗ y` of a `ℤ`-linear map `μ₀`,
`ν₀`, `κ₀` or `ρ₀`, and let `φ` and `ψ` be `R`-linear maps of chains over `R` that are the base
changes of `ℤ`-linear maps `φ₀` and `ψ₀`. If `φ₀ ∘ ψ₀ ∘ ν₀ ∘ (μ₀ ⊗ id) = ε • (ρ₀ ∘ (κ₀ ⊗ id) ∘ τ)`
over `ℤ` for an integer `ε`, where `τ` is the interchange `TensorProduct.rightComm` of the last two
tensor factors, then `φ ∘ ψ ∘ ν ∘ (μ ⊗ id) = ε • (ρ ∘ (κ ⊗ id) ∘ τ)` over `R`. -/
theorem comp_rTensor_eq_smul_rightComm_of_intChains {F : Family.{u, v} Y}
    {F' : Family.{u, v'} Y'} {F'' : Family.{u, v''} Y''} {Z₁ : MFSet.{u₁}} {Z₂ : MFSet.{u₂}}
    {Z₃ : MFSet.{u₃}} {Z₄ : MFSet.{u₄}} {Z₅ : MFSet.{u₅}} {G : Family.{u₁, w₁} Z₁}
    {H : Family.{u₂, w₂} Z₂} {H' : Family.{u₃, w₃} Z₃} {H'' : Family.{u₄, w₄} Z₄}
    {K : Family.{u₅, w₅} Z₅} {p q r m n k : ℕ}
    {μ : (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (G.chains R).X m}
    {ν : (G.chains R).X m ⊗[R] (F''.chains R).X r →ₗ[R] (H.chains R).X n}
    {ψ : (H.chains R).X n →ₗ[R] (H'.chains R).X n} {φ : (H'.chains R).X n →ₗ[R] (H''.chains R).X n}
    {κ : (F.chains R).X p ⊗[R] (F''.chains R).X r →ₗ[R] (K.chains R).X k}
    {ρ : (K.chains R).X k ⊗[R] (F'.chains R).X q →ₗ[R] (H''.chains R).X n}
    {μ₀ : F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] G.intChains m}
    {ν₀ : G.intChains m ⊗[ℤ] F''.intChains r →ₗ[ℤ] H.intChains n}
    {ψ₀ : H.intChains n →ₗ[ℤ] H'.intChains n} {φ₀ : H'.intChains n →ₗ[ℤ] H''.intChains n}
    {κ₀ : F.intChains p ⊗[ℤ] F''.intChains r →ₗ[ℤ] K.intChains k}
    {ρ₀ : K.intChains k ⊗[ℤ] F'.intChains q →ₗ[ℤ] H''.intChains n} {ε : ℤ}
    (hμ : ∀ (r s : R) a b, μ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) = (r * s) ⊗ₜ μ₀ (a ⊗ₜ b))
    (hν : ∀ (r s : R) x c, ν ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ ν₀ (x ⊗ₜ c))
    (hψ : ∀ x : R ⊗[ℤ] H.intChains n, ψ x = ψ₀.baseChange R x)
    (hφ : ∀ x : R ⊗[ℤ] H'.intChains n, φ x = φ₀.baseChange R x)
    (hκ : ∀ (r s : R) a c, κ ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ c)) = (r * s) ⊗ₜ κ₀ (a ⊗ₜ c))
    (hρ : ∀ (r s : R) y b, ρ ((r ⊗ₜ y) ⊗ₜ (s ⊗ₜ b)) = (r * s) ⊗ₜ ρ₀ (y ⊗ₜ b))
    (h : φ₀ ∘ₗ ψ₀ ∘ₗ ν₀ ∘ₗ μ₀.rTensor (F''.intChains r) =
      ε • (ρ₀ ∘ₗ κ₀.rTensor (F'.intChains q) ∘ₗ (TensorProduct.rightComm ℤ _ _ _).toLinearMap)) :
    φ ∘ₗ ψ ∘ₗ ν ∘ₗ μ.rTensor ((F''.chains R).X r) =
      ε • (ρ ∘ₗ κ.rTensor ((F'.chains R).X q) ∘ₗ
        (TensorProduct.rightComm R _ _ _).toLinearMap) := by
  refine eq_smul_of_intChains (comp_rTensor_apply_of_intChains hμ hν hψ hφ) (fun a b c => ?_) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rightComm_tmul,
    LinearMap.rTensor_tmul]
  rw [hκ, mul_one, hρ, mul_one]

end Ring

namespace Pairing

/-! ### The cross product of chains over `ℤ` -/

section Int

variable {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {G : Family.{u, w} (Y.prod Y')}
  (P : F.Pairing F' G)

/-- The **cross product** of chains of degree `p` of `F` and of degree `q` of `F'` under the
pairing `P`, with values in the chains of degree `n = p + q` of `G`: it sends `[g, z] ⊗ [g', w]` to
the summand of the product of generators `P.prod g g'`, read in degree `n`, at the product
orientation of `z` and `w`. -/
def intChainsCross (p q n : ℕ) (h : p + q = n) :
    F.intChains p ⊗[ℤ] F'.intChains q →ₗ[ℤ] G.intChains n :=
  TensorProduct.lift <| intChainsLift fun g => LinearMap.flip <| intChainsLift fun g' =>
    LinearMap.flip <|
      (TensorProduct.mk ℤ ((Y.cell g.idx).orientation ⊤) ((Y'.cell g'.idx).orientation ⊤)).compr₂
        (intChainsLof ((P.prod g g').cast h) ∘ₗ
          ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤).toLinearMap)

/-- `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross` is the bilinear map, given by
`SymplecticGeometry.MFSet.Family.intChainsLift` in each variable, that sends the summands of two
generators to the summand of their product at the product orientations. -/
theorem intChainsCross_def (p q n : ℕ) (h : p + q = n) :
    P.intChainsCross p q n h =
      TensorProduct.lift (intChainsLift fun g => LinearMap.flip <| intChainsLift fun g' =>
        LinearMap.flip <|
          (TensorProduct.mk ℤ ((Y.cell g.idx).orientation ⊤)
            ((Y'.cell g'.idx).orientation ⊤)).compr₂
            (intChainsLof ((P.prod g g').cast h) ∘ₗ
              ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤).toLinearMap)) :=
  (rfl)

/-- The cross product of `[g, z]` and `[g', w]` is the product of generators `P.prod g g'`, read in
degree `n`, at the product orientation of `z` and `w`. -/
@[simp]
theorem intChainsCross_tmul {p q n : ℕ} (h : p + q = n) (g : F.Generator p)
    (g' : F'.Generator q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    P.intChainsCross p q n h (intChainsLof g z ⊗ₜ intChainsLof g' w) =
      intChainsLof ((P.prod g g').cast h)
        ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) := by
  rw [intChainsCross_def, TensorProduct.lift.tmul, intChainsLift_intChainsLof,
    LinearMap.flip_apply, intChainsLift_intChainsLof, LinearMap.flip_apply,
    LinearMap.compr₂_apply, TensorProduct.mk_apply]
  exact LinearMap.comp_apply _ _ _

-- The differential sums over the strata of codimension one of the cells.
attribute [local instance] PLCell.fintypeCodimOne

/-- The cross product of the differential of `[g, z]` with `[g', w]`: the first sum of the Leibniz
rule `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`. -/
private theorem intChainsCross_intDifferential_tmul {p q n : ℕ} (h : p + q = n)
    (g : F.Generator (p + 1)) (g' : F'.Generator q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    P.intChainsCross p q n h (F.intDifferential p (intChainsLof g z) ⊗ₜ intChainsLof g' w) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        intChainsLof
          ((P.prod (g.faceAt s.val (g.dim_eq_sub_one_of_codimOne s.property)) g').cast
            (g.sub_one_add_eq_of_codimOne s.property (by omega : p + 1 + q = n + 1)))
          ((Y.cell (Y.faceIdx g.idx s.val)).orientationProd (Y'.cell g'.idx) ⊤ ⊤
            (Y.faceCoeff g.idx s.val s.property z ⊗ₜ w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- `g.face s _` is `g.faceAt s _` (`Family.Generator.face_eq_faceAt`), and the casts of the two
  -- products differ only in their proofs, which `rw` cannot reach under the dependent orientation
  -- module.
  exact P.intChainsCross_tmul h (g.face s.val s.property) g' _ w

/-- The cross product of `[g, z]` with the differential of `[g', w]`: the second sum of the
Leibniz rule `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_intChainsLof_cast_prod`,
without its sign. -/
private theorem intChainsCross_tmul_intDifferential {p q n : ℕ} (h : p + q = n)
    (g : F.Generator p) (g' : F'.Generator (q + 1)) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    P.intChainsCross p q n h (intChainsLof g z ⊗ₜ F'.intDifferential q (intChainsLof g' w)) =
      ∑ᶠ t : {t : (Y'.cell g'.idx).Idx // (Y'.cell g'.idx).dim ⊤ = (Y'.cell g'.idx).dim t + 1},
        intChainsLof
          ((P.prod g (g'.faceAt t.val (g'.dim_eq_sub_one_of_codimOne t.property))).cast
            (g'.add_sub_one_eq_of_codimOne t.property (by omega : p + (q + 1) = n + 1)))
          ((Y.cell g.idx).orientationProd (Y'.cell (Y'.faceIdx g'.idx t.val)) ⊤ ⊤
            (z ⊗ₜ Y'.faceCoeff g'.idx t.val t.property w)) := by
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, tmul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- As in `intChainsCross_intDifferential_tmul`: the generators agree by `face_eq_faceAt`.
  exact P.intChainsCross_tmul h g (g'.face t.val t.property) z _

/-- The **Leibniz rule** for the cross product of chains: on chains of degrees `p + 1` and `q + 1`,
the differential of the cross product is the cross product with the differential of the first
factor, plus `(-1) ^ (p + 1)` times the cross product with the differential of the second. -/
theorem intDifferential_comp_intChainsCross {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1) :
    G.intDifferential n ∘ₗ P.intChainsCross (p + 1) (q + 1) (n + 1) h =
      P.intChainsCross p (q + 1) n (by omega) ∘ₗ
          (F.intDifferential p).rTensor (F'.intChains (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          P.intChainsCross (p + 1) q n (by omega) ∘ₗ
            (F'.intDifferential q).lTensor (F.intChains (p + 1)) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod, intChainsCross_intDifferential_tmul,
    intChainsCross_tmul_intDifferential]

/-- The Leibniz rule for the cross product of chains of degrees `0` and `q + 1`: the differential
of the cross product is the cross product with the differential of the second factor. -/
theorem intDifferential_comp_intChainsCross_zero_left {q n : ℕ} (h : 0 + (q + 1) = n + 1) :
    G.intDifferential n ∘ₗ P.intChainsCross 0 (q + 1) (n + 1) h =
      P.intChainsCross 0 q n (by omega) ∘ₗ (F'.intDifferential q).lTensor (F.intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod, intChainsCross_tmul_intDifferential,
    g.finsum_codimOne_eq_zero, zero_add, pow_zero, one_smul]

/-- The Leibniz rule for the cross product of chains of degrees `p + 1` and `0`: the differential
of the cross product is the cross product with the differential of the first factor. -/
theorem intDifferential_comp_intChainsCross_zero_right {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    G.intDifferential n ∘ₗ P.intChainsCross (p + 1) 0 (n + 1) h =
      P.intChainsCross p 0 n (by omega) ∘ₗ (F.intDifferential p).rTensor (F'.intChains 0) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, intChainsCross_tmul,
    intDifferential_intChainsLof_cast_prod, intChainsCross_intDifferential_tmul,
    g'.finsum_codimOne_eq_zero, smul_zero, add_zero]

end Int

/-! ### Naturality of the cross product over `ℤ` in morphisms of MF-sets -/

section Pushforward

variable {Z Z' : MFSet.{u}} {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'}
  {G : Family.{u, w} (Y.prod Y')} (P : F.Pairing F' G) {F₁ : Family.{u, v₁} Z}
  {F₁' : Family.{u, v₁'} Z'} {G₁ : Family.{u, w₁} (Z.prod Z')} (P₁ : F₁.Pairing F₁' G₁)
  {f : Y ⟶ Z} {f' : Y' ⟶ Z'}

/-- **Naturality of the cross product over `ℤ` in morphisms of MF-sets**: let `φ`, `φ'` and `ψ` be
morphisms of families over `f`, over `f'` and over `MFSet.prodMap f f'`. If the image under `ψ` of
the product under `P` of generators `g` of degree `p` and `g'` of degree `q` is the product under
`P₁` of their images under `φ` and `φ'`, then the cross product under `P` followed by the map of
chains induced by `ψ` is the cross product under `P₁` of the images under the maps of chains
induced by `φ` and `φ'`. The orientations need no hypothesis: the isomorphism of cells of
`MFSet.prodMap f f'` is the product of those of `f` and `f'`, and the transport of orientations
along it sends a product orientation to the product of the transports
(`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`). -/
theorem intChainsPushforward_comp_intChainsCross (φ : F.HomOver f F₁) (φ' : F'.HomOver f' F₁')
    (ψ : G.HomOver (prodMap f f') G₁) (p q n : ℕ) (h : p + q = n)
    (hψ : ∀ (g : F.Generator p) (g' : F'.Generator q),
      (P.prod g g').pushforward ψ = P₁.prod (g.pushforward φ) (g'.pushforward φ')) :
    intChainsPushforward ψ n ∘ₗ P.intChainsCross p q n h =
      P₁.intChainsCross p q n h ∘ₗ
        TensorProduct.map (intChainsPushforward φ p) (intChainsPushforward φ' q) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, intChainsCross_tmul,
    intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof, intChainsCross_tmul]
  -- `rw` cannot reach the left side, whose orientation lies in the module of the product cell only
  -- up to unfolding; the generators of the two sides agree by `hψ`.
  exact (intChainsPushforward_intChainsLof _ _ _).trans <|
    intChainsLof_congr (congrArg (Generator.cast h) (hψ g g'))
      (heq_of_eq ((LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
        (prodMap_iso f f' (g.idx, g'.idx)) _ (OrderIso.map_top _)) _).trans
        (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
          (OrderIso.map_top _) z w)))

end Pushforward

/-! ### Naturality of the cross product over `ℤ` in morphisms of families -/

section Map

variable {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {G : Family.{u, w} (Y.prod Y')}
  (P : F.Pairing F' G) {F₁ : Family.{u, v₁} Y} {F₁' : Family.{u, v₁'} Y'}
  {G₁ : Family.{u, w₁} (Y.prod Y')} (P₁ : F₁.Pairing F₁' G₁)

/-- **Naturality of the cross product over `ℤ` in morphisms of families**: let `φ`, `φ'` and `ψ`
be morphisms of families over `Y`, over `Y'` and over `Y.prod Y'`. If the image under `ψ` of the
product under `P` of generators `g` of degree `p` and `g'` of degree `q` is the product under `P₁`
of their images under `φ` and `φ'`, then the cross product under `P` followed by the map of chains
induced by `ψ` is the cross product under `P₁` of the images under the maps of chains induced by
`φ` and `φ'`. The orientations need no hypothesis, since a morphism of families keeps the index of
a generator. -/
theorem intChainsMap_comp_intChainsCross (φ : F.Hom F₁) (φ' : F'.Hom F₁') (ψ : G.Hom G₁)
    (p q n : ℕ) (h : p + q = n)
    (hψ : ∀ (g : F.Generator p) (g' : F'.Generator q),
      (P.prod g g').map ψ = P₁.prod (g.map φ) (g'.map φ')) :
    intChainsMap ψ n ∘ₗ P.intChainsCross p q n h =
      P₁.intChainsCross p q n h ∘ₗ TensorProduct.map (intChainsMap φ p) (intChainsMap φ' q) := by
  refine intChains_tensor_hom_ext fun g z g' w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, intChainsCross_tmul,
    intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsCross_tmul]
  -- `rw` cannot reach the left side, whose orientation lies in the module of the product cell only
  -- up to unfolding; the generators of the two sides agree by `hψ`, and the orientations are the
  -- same term, as `Generator.map` keeps the index.
  exact (intChainsMap_intChainsLof _ _ _).trans <|
    intChainsLof_congr (congrArg (Generator.cast h) (hψ g g')) HEq.rfl

end Map

/-! ### The cross product as a morphism of complexes over `ℤ`

Mathlib's monoidal structure on `ModuleCat.{w} ℤ` is defined only for `w = 0`, as `ℤ : Type`, so
here the MF-sets have indices in `Type` and the families have types in `Type`. -/

section Complex

variable {Y Y' : MFSet.{0}} {F : Family.{0, 0} Y} {F' : Family.{0, 0} Y'}
  {G : Family.{0, 0} (Y.prod Y')} (P : F.Pairing F' G)

/-- The Leibniz rule `SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross`
for chains of degrees `p + 1` and `q + 1`, written with the differentials and modules of the
complexes of chains. -/
theorem intChainComplex_d_comp_intChainsCross {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1) :
    (G.intChainComplex.d (n + 1) n).hom ∘ₗ P.intChainsCross (p + 1) (q + 1) (n + 1) h =
      P.intChainsCross p (q + 1) n (by omega) ∘ₗ
          (F.intChainComplex.d (p + 1) p).hom.rTensor (F'.intChainComplex.X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) • P.intChainsCross (p + 1) q n (by omega) ∘ₗ
          (F'.intChainComplex.d (q + 1) q).hom.lTensor (F.intChainComplex.X (p + 1)) := by
  simpa only [intChainComplexD_succ, ModuleCat.hom_ofHom] using
    P.intDifferential_comp_intChainsCross h

/-- The Leibniz rule
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross_zero_left` for chains
of degrees `0` and `q + 1`, written with the differentials and modules of the complexes of
chains. -/
theorem intChainComplex_d_comp_intChainsCross_zero_left {q n : ℕ} (h : 0 + (q + 1) = n + 1) :
    (G.intChainComplex.d (n + 1) n).hom ∘ₗ P.intChainsCross 0 (q + 1) (n + 1) h =
      P.intChainsCross 0 q n (by omega) ∘ₗ
        (F'.intChainComplex.d (q + 1) q).hom.lTensor (F.intChainComplex.X 0) := by
  simpa only [intChainComplexD_succ, ModuleCat.hom_ofHom] using
    P.intDifferential_comp_intChainsCross_zero_left h

/-- The Leibniz rule
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross_zero_right` for chains
of degrees `p + 1` and `0`, written with the differentials and modules of the complexes of
chains. -/
theorem intChainComplex_d_comp_intChainsCross_zero_right {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    (G.intChainComplex.d (n + 1) n).hom ∘ₗ P.intChainsCross (p + 1) 0 (n + 1) h =
      P.intChainsCross p 0 n (by omega) ∘ₗ
        (F.intChainComplex.d (p + 1) p).hom.rTensor (F'.intChainComplex.X 0) := by
  simpa only [intChainComplexD_succ, ModuleCat.hom_ofHom] using
    P.intDifferential_comp_intChainsCross_zero_right h

/-- The **cross product** of chains over `ℤ` under the pairing `P`, as a morphism of complexes from
the tensor product of the complexes of chains of `F` and of `F'` to the complex of chains of `G`: on
the summand of degrees `(p, q)` it is `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross`. -/
def intChainComplexCross : F.intChainComplex ⊗ F'.intChainComplex ⟶ G.intChainComplex :=
  ChainComplex.linearTensorDesc P.intChainsCross
    (fun _ _ _ h => P.intChainComplex_d_comp_intChainsCross h)
    (fun _ _ h => P.intChainComplex_d_comp_intChainsCross_zero_left h)
    (fun _ _ h => P.intChainComplex_d_comp_intChainsCross_zero_right h)

/-- `SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross` unfolded. -/
theorem intChainComplexCross_def :
    P.intChainComplexCross =
      ChainComplex.linearTensorDesc (K := F.intChainComplex) (L := F'.intChainComplex)
        (M := G.intChainComplex) P.intChainsCross
        (fun _ _ _ h => P.intChainComplex_d_comp_intChainsCross h)
        (fun _ _ h => P.intChainComplex_d_comp_intChainsCross_zero_left h)
        (fun _ _ h => P.intChainComplex_d_comp_intChainsCross_zero_right h) :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes is
the cross product of chains `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_intChainComplexCross_f (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj F.intChainComplex F'.intChainComplex p q n h ≫
        P.intChainComplexCross.f n =
      ModuleCat.ofHom (P.intChainsCross p q n h) :=
  ChainComplex.ιTensorObj_linearTensorDesc_f _ _ _ _ p q n h

/-- The cross product of complexes sends the element `[g, z] ⊗ [g', w]` of the summand of degrees
`(p, q)` of the tensor product to the product of generators `P.prod g g'`, read in degree `n`, at
the product orientation of `z` and `w`. -/
theorem intChainComplexCross_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n) (g : F.Generator p)
    (g' : F'.Generator q) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    (P.intChainComplexCross.f n).hom
        ((HomologicalComplex.ιTensorObj F.intChainComplex F'.intChainComplex p q n h).hom
          (intChainsLof g z ⊗ₜ intChainsLof g' w)) =
      intChainsLof ((P.prod g g').cast h)
        ((Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) :=
  (congrArg (fun φ => φ.hom (intChainsLof g z ⊗ₜ intChainsLof g' w))
    (P.ιTensorObj_intChainComplexCross_f p q n h)).trans (P.intChainsCross_tmul h g g' z w)

end Complex

/-! ### The cross product over a commutative ring

For a commutative ring `R`, the chains over `R` are those over `ℤ` with their scalars extended to
`R`, so the cross product over `R` is the base change of the cross product over `ℤ`, read through
the identification `TensorProduct.AlgebraTensorModule.distribBaseChange` of the base change of a
tensor product with the tensor product of the base changes. Mathlib's monoidal structure on the
extension of scalars, `ModuleCat.extendScalars`, needs both rings in one universe, which `ℤ` and
`R` need not be, so it is not used here. The Leibniz rule over `R` follows from the one over `ℤ`
on the elements `1 ⊗ x`, which span the chains over `R`. -/

section Ring

variable {F : Family.{u, v} Y} {F' : Family.{u, v'} Y'} {G : Family.{u, w} (Y.prod Y')}
  (P : F.Pairing F' G) {R : Type t} [CommRing R]

variable (R) in
/-- The **cross product** of chains over `R` of degree `p` of `F` and of degree `q` of `F'` under
the pairing `P`, with values in the chains over `R` of degree `n = p + q` of `G`: the base change
of `SymplecticGeometry.MFSet.Family.Pairing.intChainsCross`, which sends `(r ⊗ a) ⊗ (s ⊗ b)` to
`(r * s) ⊗ (a × b)`. -/
def chainsCross (p q n : ℕ) (h : p + q = n) :
    (F.chains R).X p ⊗[R] (F'.chains R).X q →ₗ[R] (G.chains R).X n :=
  (P.intChainsCross p q n h).baseChange R ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R (F.intChains p)
      (F'.intChains q)).symm.toLinearMap

variable (R) in
/-- `SymplecticGeometry.MFSet.Family.Pairing.chainsCross` unfolded. -/
theorem chainsCross_def (p q n : ℕ) (h : p + q = n) :
    P.chainsCross R p q n h =
      (P.intChainsCross p q n h).baseChange R ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R (F.intChains p)
          (F'.intChains q)).symm.toLinearMap :=
  (rfl)

/-- The cross product over `R` sends `(r ⊗ a) ⊗ (s ⊗ b)` to `(r * s) ⊗ (a × b)`, where `a × b` is
the cross product over `ℤ`. -/
theorem chainsCross_tmul_tmul {p q n : ℕ} (h : p + q = n) (r s : R) (a : F.intChains p)
    (b : F'.intChains q) :
    P.chainsCross R p q n h ((r ⊗ₜ a) ⊗ₜ (s ⊗ₜ b)) =
      (r * s) ⊗ₜ P.intChainsCross p q n h (a ⊗ₜ b) := by
  rw [chainsCross_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul]

/-- The cross product over `R` of `[g, r ⊗ z]` and `[g', s ⊗ w]` is the product of generators
`P.prod g g'`, read in degree `n`, at `r * s` times the product orientation of `z` and `w`. -/
theorem chainsCross_chainsLof_tmul {p q n : ℕ} (h : p + q = n) (g : F.Generator p)
    (g' : F'.Generator q) (r s : R) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    P.chainsCross R p q n h (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ w)) =
      chainsLof R ((P.prod g g').cast h)
        ((r * s) ⊗ₜ (Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) := by
  rw [chainsLof_tmul, chainsLof_tmul, chainsCross_tmul_tmul, intChainsCross_tmul]
  -- The summand of `(P.prod g g').cast h` is the orientation module of the product of cells only
  -- up to unfolding, which `rw` cannot see under `Family.chainsLof`; `exact` unifies up to it.
  exact (chainsLof_tmul _ _ _).symm

/-- The **Leibniz rule** for the cross product of chains over `R`, on chains of degrees `p + 1`
and `q + 1`: the base change of
`SymplecticGeometry.MFSet.Family.Pairing.intDifferential_comp_intChainsCross`. -/
theorem chains_d_comp_chainsCross {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1) :
    ((G.chains R).d (n + 1) n).hom ∘ₗ P.chainsCross R (p + 1) (q + 1) (n + 1) h =
      P.chainsCross R p (q + 1) n (by omega) ∘ₗ
          ((F.chains R).d (p + 1) p).hom.rTensor ((F'.chains R).X (q + 1)) +
        (-1 : ℤ) ^ (p + 1) •
          P.chainsCross R (p + 1) q n (by omega) ∘ₗ
            ((F'.chains R).d (q + 1) q).hom.lTensor ((F.chains R).X (p + 1)) := by
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_) (P.intDifferential_comp_intChainsCross h)
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, chains_d_apply,
      LinearMap.baseChange_tmul, LinearMap.comp_apply]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, chains_d_apply, LinearMap.baseChange_tmul,
      chains_d_apply, LinearMap.baseChange_tmul, chainsCross_tmul_tmul, chainsCross_tmul_tmul,
      mul_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, tmul_add, tmul_smul]

/-- The Leibniz rule for the cross product of chains over `R` of degrees `0` and `q + 1`. -/
theorem chains_d_comp_chainsCross_zero_left {q n : ℕ} (h : 0 + (q + 1) = n + 1) :
    ((G.chains R).d (n + 1) n).hom ∘ₗ P.chainsCross R 0 (q + 1) (n + 1) h =
      P.chainsCross R 0 q n (by omega) ∘ₗ
        ((F'.chains R).d (q + 1) q).hom.lTensor ((F.chains R).X 0) := by
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_)
    (P.intDifferential_comp_intChainsCross_zero_left h)
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, chains_d_apply,
      LinearMap.baseChange_tmul, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, chains_d_apply, LinearMap.baseChange_tmul,
      chainsCross_tmul_tmul, mul_one, LinearMap.comp_apply, LinearMap.lTensor_tmul]

/-- The Leibniz rule for the cross product of chains over `R` of degrees `p + 1` and `0`. -/
theorem chains_d_comp_chainsCross_zero_right {p n : ℕ} (h : p + 1 + 0 = n + 1) :
    ((G.chains R).d (n + 1) n).hom ∘ₗ P.chainsCross R (p + 1) 0 (n + 1) h =
      P.chainsCross R p 0 n (by omega) ∘ₗ
        ((F.chains R).d (p + 1) p).hom.rTensor ((F'.chains R).X 0) := by
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_)
    (P.intDifferential_comp_intChainsCross_zero_right h)
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, chains_d_apply,
      LinearMap.baseChange_tmul, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, chains_d_apply, LinearMap.baseChange_tmul,
      chainsCross_tmul_tmul, mul_one, LinearMap.comp_apply, LinearMap.rTensor_tmul]

/-- **Naturality of the cross product over `R`**, from that over `ℤ`: if `ℤ`-linear maps `α`, `β`
and `γ` of chains of degrees `p`, `q` and `n` make the square of the cross products over `ℤ` under
the pairings `P` and `P₁` commute, then so do their base changes to `R` with the cross products
over `R`. -/
theorem baseChange_comp_chainsCross {Y₁ Y₁' : MFSet.{u₁}} {F₁ : Family.{u₁, v₁} Y₁}
    {F₁' : Family.{u₁, v₁'} Y₁'} {G₁ : Family.{u₁, w₁} (Y₁.prod Y₁')} (P₁ : F₁.Pairing F₁' G₁)
    {p q n : ℕ} (h : p + q = n) {α : F.intChains p →ₗ[ℤ] F₁.intChains p}
    {β : F'.intChains q →ₗ[ℤ] F₁'.intChains q} {γ : G.intChains n →ₗ[ℤ] G₁.intChains n}
    (hsq : γ ∘ₗ P.intChainsCross p q n h = P₁.intChainsCross p q n h ∘ₗ TensorProduct.map α β) :
    γ.baseChange R ∘ₗ P.chainsCross R p q n h =
      P₁.chainsCross R p q n h ∘ₗ TensorProduct.map (α.baseChange R) (β.baseChange R) := by
  refine eq_of_intChains₂ (fun a b => ?_) (fun a b => ?_) hsq
  · rw [LinearMap.comp_apply, chainsCross_tmul_tmul, mul_one, LinearMap.baseChange_tmul,
      LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, chainsCross_tmul_tmul, mul_one, LinearMap.comp_apply,
      TensorProduct.map_tmul]

end Ring

/-! As for `SymplecticGeometry.MFSet.Family.Pairing.intChainComplexCross`, Mathlib's monoidal
structure on `ModuleCat.{t} R` needs the modules in the universe of `R`, so here the MF-sets have
indices in `Type` and the families have types in `Type`. -/

section RingComplex

variable {Y Y' : MFSet.{0}} {F : Family.{0, 0} Y} {F' : Family.{0, 0} Y'}
  {G : Family.{0, 0} (Y.prod Y')} (P : F.Pairing F' G) {R : Type t} [CommRing R]

variable (R) in
/-- The **cross product** of chains over a commutative ring `R` under the pairing `P`, as a
morphism of complexes from the tensor product of the complexes of chains of `F` and of `F'` to the
complex of chains of `G`: on the summand of degrees `(p, q)` it is
`SymplecticGeometry.MFSet.Family.Pairing.chainsCross`, the base change of the cross product over
`ℤ`. -/
def chainsProd : F.chains R ⊗ F'.chains R ⟶ G.chains R :=
  ChainComplex.linearTensorDesc (K := F.chains R) (L := F'.chains R) (M := G.chains R)
    (P.chainsCross R) (fun _ _ _ h => P.chains_d_comp_chainsCross h)
    (fun _ _ h => P.chains_d_comp_chainsCross_zero_left h)
    (fun _ _ h => P.chains_d_comp_chainsCross_zero_right h)

variable (R) in
/-- `SymplecticGeometry.MFSet.Family.Pairing.chainsProd` unfolded. -/
theorem chainsProd_def :
    P.chainsProd R =
      ChainComplex.linearTensorDesc (K := F.chains R) (L := F'.chains R) (M := G.chains R)
        (P.chainsCross R) (fun _ _ _ h => P.chains_d_comp_chainsCross h)
        (fun _ _ h => P.chains_d_comp_chainsCross_zero_left h)
        (fun _ _ h => P.chains_d_comp_chainsCross_zero_right h) :=
  (rfl)

/-- On the summand of degrees `(p, q)` of the tensor product, the cross product of complexes over
`R` is the cross product of chains `SymplecticGeometry.MFSet.Family.Pairing.chainsCross`. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_chainsProd_f (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (F.chains R) (F'.chains R) p q n h ≫ (P.chainsProd R).f n =
      ModuleCat.ofHom (P.chainsCross R p q n h) :=
  ChainComplex.ιTensorObj_linearTensorDesc_f (R := R) _ _ _ _ p q n h

/-- The cross product of complexes over `R` sends the element `[g, r ⊗ z] ⊗ [g', s ⊗ w]` of the
summand of degrees `(p, q)` of the tensor product to the product of generators `P.prod g g'`, read
in degree `n`, at `r * s` times the product orientation of `z` and `w`. -/
theorem chainsProd_f_ιTensorObj_chainsLof_tmul {p q n : ℕ} (h : p + q = n) (g : F.Generator p)
    (g' : F'.Generator q) (r s : R) (z : (Y.cell g.idx).orientation ⊤)
    (w : (Y'.cell g'.idx).orientation ⊤) :
    ((P.chainsProd R).f n).hom
        ((HomologicalComplex.ιTensorObj (F.chains R) (F'.chains R) p q n h).hom
          (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ w))) =
      chainsLof R ((P.prod g g').cast h)
        ((r * s) ⊗ₜ (Y.cell g.idx).orientationProd (Y'.cell g'.idx) ⊤ ⊤ (z ⊗ₜ w)) :=
  (congrArg (fun φ => φ.hom (chainsLof R g (r ⊗ₜ z) ⊗ₜ chainsLof R g' (s ⊗ₜ w)))
    (P.ιTensorObj_chainsProd_f p q n h)).trans (P.chainsCross_chainsLof_tmul h g g' r s z w)

end RingComplex

end Pairing

end Family

end MFSet

end SymplecticGeometry

end

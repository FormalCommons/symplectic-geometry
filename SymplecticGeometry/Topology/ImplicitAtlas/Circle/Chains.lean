/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Products.Basic
public import SymplecticGeometry.Topology.Category.CirclePair
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LeftAction
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle
public import TauCeti.Topology.Algebra.MulAction.ULift
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible
import SymplecticGeometry.Algebra.Homology.Embedding.Extend
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.AlgebraicTopology.Singular.Subpair
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Equivariant chains for circle actions

The chain model of `Circle`-equivariant homology used for implicit atlases with a circle action.

This file starts with the universal space `circleUniversalSpace` of the circle: Milnor's total
space `TauCeti.MilnorTotalSpace Circle`, on which `Circle` acts on the left by multiplying the
vertex labels (`TauCeti.MilnorTotalSpace.instMulActionOfComm`, available since `Circle` is
commutative). The action is jointly continuous
(`TauCeti.MilnorTotalSpace.instContinuousSMulOfComm`) and free
(`TauCeti.MilnorTotalSpace.instIsCancelSMulOfComm`), and the space is contractible
(`TauCeti.MilnorTotalSpace.instContractibleSpace`); the examples below check that these
instances apply to `circleUniversalSpace`. Contractibility is imported publicly so that it comes
with the space.

It then builds the Borel pairs of a circle pair `P` with pair $(Y, Y')$. The space
$E(Y) = Y \times ES^1$ (`circleBorel.totalSpace`, with $ES^1$ lifted to the universe of `Y`)
carries the diagonal action of `Circle`, for the action of `Circle` on `Y` that
`CirclePair.mulAction` reads off `P`; its subspace $E(Y') = Y' \times ES^1$ is invariant, and
the two form the circle pair `circleBorel.total.obj P`. The orbit space $B(Y) = E(Y)/S^1$
(`circleBorel.baseSpace`, `MulAction.orbitRel.Quotient` with the quotient topology) and the image
$B(Y')$ of $E(Y')$ in it form the pair `circleBorel.base.obj P`. Since $E(Y')$ is
invariant, it is the preimage of $B(Y')$ (`circleBorel.preimage_quotientMap_baseSubset`, by
Tau Ceti's `TauCeti.isInvariantBlock_iff_preimage_image_quotientMk`). Both are functorial in
equivariant maps of pairs; the map that one induces on orbit spaces is Tau Ceti's
`MulActionHom.orbitRelQuotientMap` of its equivariant map `circleBorel.totalSpaceMulActionHom`.
The quotient map $\pi : E(Y) \to B(Y)$ is a natural map of pairs `circleBorel`, as is the
projection $E(Y) \to Y$, which is even a natural map of circle pairs (`circleBorel.proj`).
An equivariant map of pairs that is injective induces injective maps of the spaces $E$ and $B$
(`circleBorel.totalSpaceMap_injective`, `circleBorel.baseSpaceMap_injective`).

For a pair `Q` with pair $(Z, Z')$, on which `Circle` acts trivially, and the product circle pair
`CirclePair.prodObj P Q`, reordering the factors is a homeomorphism
$E(Y \times Z) \cong E(Y) \times Z$ (`circleBorel.totalSpaceProdHomeomorph`), equivariant for the
action on the factor $E(Y)$. It descends to a homeomorphism $B(Y \times Z) \cong B(Y) \times Z$
(`circleBorel.baseSpaceProdHomeomorph`), by Tau Ceti's
`Topology.IsQuotientMap.orbitRelQuotientHomeomorph`: the quotient map of a group action is open
(`MulAction.isOpenQuotientMap_quotientMk`), so that its product with the identity of $Z$ is a
quotient map (`IsOpenQuotientMap.prodMap`), the argument of Tau Ceti's
`TauCeti.MulAction.orbitRelQuotientProdHomeomorph`. Both carry the subspaces onto the unions of
preimages of Tau Ceti's `TopCat.shufflePair`, which gives the isomorphisms of pairs
`circleBorel.totalProdIso` and `circleBorel.baseProdIso`. Under them, `circleBorel` and
`circleBorel.proj` of the product are the products of those of `P` with the identity of $Z$
(`circleBorel.app_prodObj_comp_baseProdIso_hom`, `circleBorel.totalProdIso_inv_comp_proj_app`),
and they are natural in `P` and `Q` (`circleBorel.total_map_prodMap_comp_totalProdIso_hom`,
`circleBorel.base_map_prodMap_comp_baseProdIso_hom`).

The equivariant chains are the mapping cone (`CochainComplex.mappingCone`) of the map
$\pi_*$ of relative singular chains from $(E(Y), E(Y'))$ to $(B(Y), B(Y'))$, after reading chains in
degree $n$ in cochain degree $1 - n$ (`ComplexShape.embeddingUpIntLE 1`). In cochain degree $-j$
the cone is $C_j(E(Y), E(Y')) \oplus C_{j+1}(B(Y), B(Y'))$, the chain degree $j + 1$ of the cone of
$\pi_*$, so the equivariant chains $C^{S^1}_{j-1}$ sit there with no further shift. The map
$\pi_*$ is natural in the coefficient object and the circle pair (`circleChains.borelChainMap`),
so its cone is a functor of both (`circleChains.bifunctor`, by Tau Ceti's
`NatTrans.mappingConeFunctor`); with coefficients `R` it is `circleChains R`, and with
coefficients carrying an action of a monoid that also acts on the pair it is
`circleChains.diagonalAction`, as Tau Ceti's `TopPair.diagonalChainAction` is for relative
chains. For an equivariant map of pairs
$f : (Y, Y') \to (Z, Z')$ that is injective with $Y' = f^{-1}(Z')$, the maps that $f$ induces on
the relative chains of $E$ and $B$ are monomorphisms in each degree
(`TopPair.mono_singularChainComplexFunctor_obj_map_f`), hence so is the map of cones
(`CochainComplex.mappingCone.mono_map_f`, `circleChains.mono_map_of_subset`).
For a circle pair whose subspace is all of $Y$, the Borel pairs are of the same kind, so their
relative chains and the cone vanish (`circleChains.isZero_bifunctor_obj_of_surjective`).

The transfer $\pi^! : C^{S^1}_{j-1}(Y, Y') \to C_j(Y, Y')$ (`circleChains.transfer`) is the third
map of the mapping cone triangle of $\pi_*$ (`CochainComplex.mappingCone.triangle`, which maps the
cone to the shifted source with Mathlib's sign, through `-CochainComplex.mappingCone.fst`),
followed by the map of chains that the projection $E(Y) \to Y$ induces
(`circleChains.transfer_app_eq_triangleMor₃_comp`). It is natural in the
coefficient object and the circle pair (`circleChains.bifunctorTransfer`, built from the
map `g` of Tau Ceti's `CategoryTheory.NatTrans.mappingConeInrShortComplex`), so it commutes with
the maps that equivariant maps of pairs induce (`circleChains.transfer_naturality`) and, for twisted
coefficients, with the action of the monoid (`circleChains.diagonalActionTransfer`). In cochain
degree $-j$ its target, the chains shifted by one, is $C_j(Y, Y')$.

The quotient map $\pi : E(Y) \to B(Y)$ is a principal `Circle`-bundle (`circleBorel.isPrincipal`).
This is the case of the Borel construction in
`SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle`, for the equivariant
projection $E(Y) \to ES^1$: over the points of $B(Y)$ whose $ES^1$ coordinate has positive
`i`-th Milnor weight, the `i`-th label of that coordinate trivializes $\pi$, as
`TauCeti.milnorTrivialization` does for $ES^1 \to BS^1$ (`circleBorel.atlas`).

## Main definitions

* `SymplecticGeometry.circleUniversalSpace`: the space $ES^1$ with its free, jointly continuous
  action of `Circle`.
* `SymplecticGeometry.circleBorel.total`: the functor $P \mapsto (E(Y), E(Y'))$ from circle
  pairs to circle pairs.
* `SymplecticGeometry.circleBorel.base`: the functor $P \mapsto (B(Y), B(Y'))$ from circle pairs
  to topological pairs.
* `SymplecticGeometry.circleBorel`: the natural quotient map $\pi : (E(Y), E(Y')) \to
  (B(Y), B(Y'))$.
* `SymplecticGeometry.circleBorel.proj`: the natural projection $E(Y) \to Y$.
* `SymplecticGeometry.circleBorel.atlas`: the atlas of $\pi$ given by the Milnor labels.
* `SymplecticGeometry.circleBorel.totalSpaceProdHomeomorph`,
  `SymplecticGeometry.circleBorel.baseSpaceProdHomeomorph`: the homeomorphisms
  $E(Y \times Z) \cong E(Y) \times Z$ and $B(Y \times Z) \cong B(Y) \times Z$ for a pair $(Z, Z')$
  with the trivial action, and `SymplecticGeometry.circleBorel.totalProdIso`,
  `SymplecticGeometry.circleBorel.baseProdIso`, the isomorphisms of pairs that they give.
* `SymplecticGeometry.circleChains.bifunctor`: the cone of $\pi_*$, as a functor of the coefficient
  object and the circle pair.
* `SymplecticGeometry.circleChains R`: the cone of $\pi_*$ with coefficients in `R`;
  `circleChains.inr` and `circleChains.triangleMor₃` are the inclusion of the chains of the
  orbit pair into it and the third map of its triangle, typed by `circleChains R`.
* `SymplecticGeometry.circleChains.diagonalAction`: the cone with coefficients carrying a
  commuting action of a monoid.
* `SymplecticGeometry.circleChains.transfer`: the transfer $\pi^!$ from `circleChains R` to the
  relative singular chains of the pair, shifted by one; `circleChains.bifunctorTransfer` and
  `circleChains.diagonalActionTransfer` are its versions for any coefficient object and for
  twisted coefficients.

## Main results

* `SymplecticGeometry.circleBorel.isPrincipal`: $\pi : E(Y) \to B(Y)$ is a principal
  `Circle`-bundle.
* `SymplecticGeometry.circleChains.mono_map_of_subset`: an injective equivariant map of pairs
  `f` with $Y' = f^{-1}(Z')$, such as the inclusion of an invariant subpair, induces a
  monomorphism of cones in each degree.

## Implementation notes

A map of pairs `(M, P) ⟶ (M, Q)` with the identity on the coefficient object `M`, such as
`ModuleCat.of R R`, is written `𝟙 M ×ₘ f` (`Prod.mkHom`) rather than as an ascribed pair
`((𝟙 _, f) : _ ⟶ _)`. Whatever form a lemma is stated in, `simp` can fail to rewrite with it a
map of pairs that the goal writes as an ascribed pair: `simp only [← circleChains_map]` leaves
`(circleChains.bifunctor _).map ((𝟙 _, f) : _ ⟶ _)` unchanged. It rewrites one written with
`×ₘ`. So statements, and the terms they produce, write maps of pairs with `×ₘ`.

`circleBorel.totalSpace` and `circleBorel.baseSpace` are definitions and not abbreviations of
`TopCat.of _`. When the type of a point is the carrier of an abbreviation, `simp` first reduces it,
while a lemma's left side keeps it, so `simp` never uses a lemma that applies a morphism to such a
point. Both definitions are exposed so that points of `totalSpace P` stay pairs, with `x.1` and
`x.2`, and points of `baseSpace P` stay orbits. A pair is still typed as a product and not as a
point of `totalSpace P`. So lemmas whose right side is a point of `totalSpace P` written as a pair,
such as `circleBorel.totalSpaceMap_apply`, are not `@[simp]`; the lemmas for its coordinates are,
and `ext` splits an equation of points of `totalSpace P` into these coordinates.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
-/

public noncomputable section

universe u

namespace SymplecticGeometry

/-- The universal space $ES^1$ of the circle: Milnor's total space of `Circle`, with the left
action of `Circle` that multiplies the vertex labels. -/
abbrev circleUniversalSpace : Type := TauCeti.MilnorTotalSpace Circle

example : ContinuousSMul Circle circleUniversalSpace := inferInstance

example : ContractibleSpace circleUniversalSpace := inferInstance

example {g : Circle} {e : circleUniversalSpace} (h : g • e = e) : g = 1 :=
  IsCancelSMul.eq_one_of_smul h


/-! ### The Borel pairs -/

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (P : CirclePair.{u})

/-- The space $E(Y) = Y \times ES^1$ of a circle pair with ambient space $Y$. `Circle` acts on it
diagonally. -/
@[expose] def totalSpace : TopCat.{u} :=
  TopCat.of ((forget.obj P).fst × ULift.{u} circleUniversalSpace)

lemma totalSpace_def :
    totalSpace P = TopCat.of ((forget.obj P).fst × ULift.{u} circleUniversalSpace) :=
  (rfl)

instance : MulAction Circle (totalSpace P) :=
  inferInstanceAs (MulAction Circle ((forget.obj P).fst × ULift.{u} circleUniversalSpace))

instance : ContinuousSMul Circle (totalSpace P) :=
  inferInstanceAs (ContinuousSMul Circle ((forget.obj P).fst × ULift.{u} circleUniversalSpace))

/-- The subspace $E(Y') = Y' \times ES^1$ of `totalSpace P`, for the subspace $Y'$ of `P`. -/
def totalSubset : Set (totalSpace P) := Prod.fst ⁻¹' Set.range (forget.obj P).map

lemma mem_totalSubset_iff {P : CirclePair.{u}} (x : totalSpace P) :
    x ∈ totalSubset P ↔ x.1 ∈ Set.range (forget.obj P).map :=
  Iff.rfl

@[simp]
lemma smul_fst (g : Circle) (x : totalSpace P) :
    (g • x).1 = TopPair.Hom.fst (act P g) x.1 :=
  smul_def P g x.1

@[simp]
lemma smul_snd (g : Circle) (x : totalSpace P) : (g • x).2 = g • x.2 :=
  (rfl)

variable {P} in
/-- Two points of $E(Y)$ are equal when their coordinates are. -/
@[ext]
lemma totalSpace.ext {x y : totalSpace P} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y :=
  Prod.ext h₁ h₂

lemma mapsTo_smul_totalSubset (g : Circle) :
    Set.MapsTo (g • ·) (totalSubset P) (totalSubset P) :=
  fun x hx ↦ by
    rw [mem_totalSubset_iff, smul_fst]
    exact mapsTo_act_range P g hx

/-- The orbit space $B(Y) = E(Y)/S^1$, the Borel construction of the ambient space of `P`. -/
@[expose] def baseSpace : TopCat.{u} :=
  TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))

lemma baseSpace_def :
    baseSpace P = TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P)) :=
  (rfl)

/-- The quotient map $\pi : E(Y) \to B(Y)$. -/
def quotientMap : totalSpace P ⟶ baseSpace P :=
  TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

lemma quotientMap_apply (x : totalSpace P) :
    quotientMap P x = (Quotient.mk _ x : MulAction.orbitRel.Quotient Circle (totalSpace P)) :=
  (rfl)

@[simp]
lemma quotientMap_smul (g : Circle) (x : totalSpace P) :
    quotientMap P (g • x) = quotientMap P x := by
  rw [quotientMap_apply, quotientMap_apply, MulAction.orbitRel.Quotient.quotient_smul_eq]

/-- Two points of $E(Y)$ have the same image in $B(Y)$ exactly when they lie in one orbit. -/
lemma quotientMap_eq_quotientMap_iff {x y : totalSpace P} :
    quotientMap P x = quotientMap P y ↔ ∃ g : Circle, g • y = x := by
  rw [quotientMap_apply, quotientMap_apply]
  exact eq_comm.trans TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq

lemma coe_quotientMap : ⇑(quotientMap P) = Quotient.mk _ := funext (quotientMap_apply P)

lemma quotientMap_surjective : Function.Surjective (quotientMap P) := by
  rw [coe_quotientMap]
  exact Quotient.mk_surjective

lemma isQuotientMap_quotientMap : Topology.IsQuotientMap (quotientMap P) := by
  rw [coe_quotientMap]
  exact isQuotientMap_quotient_mk'

/-- The subspace $B(Y') \subseteq B(Y)$: the image of $E(Y')$ under the quotient map. -/
def baseSubset : Set (baseSpace P) := quotientMap P '' totalSubset P

lemma baseSubset_def : baseSubset P = quotientMap P '' totalSubset P := (rfl)

/-- Since $E(Y')$ is invariant, it is the preimage of $B(Y')$ under the quotient map. -/
lemma preimage_quotientMap_baseSubset : quotientMap P ⁻¹' baseSubset P = totalSubset P := by
  rw [baseSubset_def, coe_quotientMap]
  exact TauCeti.isInvariantBlock_iff_preimage_image_quotientMk.1 fun g ↦
    Set.image_subset_iff.2 (mapsTo_smul_totalSubset P g)

@[simp]
lemma quotientMap_mem_baseSubset_iff {x : totalSpace P} :
    quotientMap P x ∈ baseSubset P ↔ x ∈ totalSubset P :=
  Set.ext_iff.1 (preimage_quotientMap_baseSubset P) x

variable {P} {Q R : CirclePair.{u}}

/-- The map $E(Y) \to E(Z)$ induced by a morphism of circle pairs `f`: the map of `f` on the first
factor and the identity on $ES^1$. -/
def totalSpaceMap (f : P ⟶ Q) : totalSpace P ⟶ totalSpace Q :=
  TopCat.ofHom ((TopPair.Hom.fst (forget.map f)).hom.prodMap (ContinuousMap.id _))

/- Not `@[simp]`, nor `totalSpaceProdHomeomorph_apply` and its inverse's: see the implementation
notes. The `simp` lemmas are `totalSpaceMap_fst` and `totalSpaceMap_snd`. -/
lemma totalSpaceMap_apply (f : P ⟶ Q) (x : totalSpace P) :
    totalSpaceMap f x = (TopPair.Hom.fst (forget.map f) x.1, x.2) :=
  (rfl)

@[simp]
lemma totalSpaceMap_fst (f : P ⟶ Q) (x : totalSpace P) :
    (totalSpaceMap f x).1 = TopPair.Hom.fst (forget.map f) x.1 :=
  (rfl)

@[simp]
lemma totalSpaceMap_snd (f : P ⟶ Q) (x : totalSpace P) : (totalSpaceMap f x).2 = x.2 :=
  (rfl)

lemma totalSpaceMap_smul (f : P ⟶ Q) (g : Circle) (x : totalSpace P) :
    totalSpaceMap f (g • x) = g • totalSpaceMap f x :=
  Prod.ext (by
    rw [smul_fst, totalSpaceMap_apply, totalSpaceMap_apply, smul_fst]
    exact forget_map_act_apply f g x.1) rfl

lemma mapsTo_totalSpaceMap (f : P ⟶ Q) :
    Set.MapsTo (totalSpaceMap f) (totalSubset P) (totalSubset Q) := by
  rintro x ⟨a, ha⟩
  exact ⟨TopPair.Hom.snd (forget.map f) a, (TopPair.Hom.w_apply _ a).trans (congrArg _ ha)⟩

/-- The map $E(Y) \to E(Z)$ of a morphism of circle pairs `f`, as an equivariant map. -/
def totalSpaceMulActionHom (f : P ⟶ Q) : totalSpace P →[Circle] totalSpace Q where
  toFun := totalSpaceMap f
  map_smul' := totalSpaceMap_smul f

@[simp]
lemma coe_totalSpaceMulActionHom (f : P ⟶ Q) :
    ⇑(totalSpaceMulActionHom f) = totalSpaceMap f :=
  (rfl)

/-- The equivariant map $E(Y) \to E(Z)$ of a morphism of circle pairs is continuous. -/
lemma continuous_totalSpaceMulActionHom (f : P ⟶ Q) : Continuous (totalSpaceMulActionHom f) := by
  rw [coe_totalSpaceMulActionHom]
  exact (totalSpaceMap f).hom.continuous

/-- The map of orbit spaces induced by a morphism of circle pairs `f`, as a continuous map between
the orbit spaces as types, with their quotient topologies: the map underlying `baseSpaceMap f`.
The fibres `circleBorel.fiber P` of the quotient map, and the bundles built from them, are indexed
by these types, and Tau Ceti's maps of bundles over a continuous map of bases take this form. -/
def orbitSpaceMap (f : P ⟶ Q) :
    C(MulAction.orbitRel.Quotient Circle (totalSpace P),
      MulAction.orbitRel.Quotient Circle (totalSpace Q)) :=
  ⟨(totalSpaceMulActionHom f).orbitRelQuotientMap,
    (totalSpaceMulActionHom f).continuous_orbitRelQuotientMap (totalSpaceMap f).hom.continuous⟩

lemma orbitSpaceMap_apply (f : P ⟶ Q) (y : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    orbitSpaceMap f y = (totalSpaceMulActionHom f).orbitRelQuotientMap y :=
  (rfl)

/-- The continuous map of orbit spaces sends the orbit of `x` to the orbit of its image under
the equivariant map `totalSpaceMulActionHom f`. -/
@[simp]
lemma orbitSpaceMap_mk (f : P ⟶ Q) (x : totalSpace P) :
    orbitSpaceMap f (Quotient.mk _ x) = Quotient.mk _ (totalSpaceMulActionHom f x) :=
  (orbitSpaceMap_apply f _).trans (MulActionHom.orbitRelQuotientMap_mk _ x)

/-- The map $B(Y) \to B(Z)$ induced on orbit spaces by a morphism of circle pairs `f`. -/
def baseSpaceMap (f : P ⟶ Q) : baseSpace P ⟶ baseSpace Q :=
  TopCat.ofHom (orbitSpaceMap f)

lemma coe_orbitSpaceMap (f : P ⟶ Q) : ⇑(orbitSpaceMap f) = baseSpaceMap f :=
  (rfl)

lemma baseSpaceMap_apply (f : P ⟶ Q) (y : baseSpace P) :
    baseSpaceMap f y = (totalSpaceMulActionHom f).orbitRelQuotientMap y :=
  (rfl)

@[simp]
lemma baseSpaceMap_quotientMap_apply (f : P ⟶ Q) (x : totalSpace P) :
    baseSpaceMap f (quotientMap P x) = quotientMap Q (totalSpaceMap f x) := by
  rw [baseSpaceMap_apply, quotientMap_apply, quotientMap_apply,
    MulActionHom.orbitRelQuotientMap_mk, coe_totalSpaceMulActionHom]

@[reassoc]
lemma quotientMap_comp_baseSpaceMap (f : P ⟶ Q) :
    quotientMap P ≫ baseSpaceMap f = totalSpaceMap f ≫ quotientMap Q :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, baseSpaceMap_quotientMap_apply]

lemma mapsTo_baseSpaceMap (f : P ⟶ Q) :
    Set.MapsTo (baseSpaceMap f) (baseSubset P) (baseSubset Q) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, mapsTo_totalSpaceMap f hx, (baseSpaceMap_quotientMap_apply f x).symm⟩

variable (P) in
@[simp]
lemma totalSpaceMap_id : totalSpaceMap (𝟙 P) = 𝟙 (totalSpace P) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ totalSpace.ext
    (by rw [totalSpaceMap_fst, CategoryTheory.Functor.map_id, TopPair.Hom.fst_id, TopCat.id_app,
      TopCat.id_app])
    (by rw [totalSpaceMap_snd, TopCat.id_app])

@[simp]
lemma totalSpaceMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    totalSpaceMap (f ≫ f') = totalSpaceMap f ≫ totalSpaceMap f' :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [totalSpaceMap_apply, CategoryTheory.Functor.map_comp, TopPair.Hom.fst_comp,
      TopCat.comp_app, TopCat.comp_app, totalSpaceMap_apply, totalSpaceMap_apply]

variable (P) in
lemma totalSpaceMulActionHom_id : totalSpaceMulActionHom (𝟙 P) = MulActionHom.id Circle :=
  MulActionHom.ext fun x ↦ by
    rw [coe_totalSpaceMulActionHom, totalSpaceMap_id, TopCat.id_app, MulActionHom.id_apply]

lemma totalSpaceMulActionHom_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    totalSpaceMulActionHom (f ≫ f') =
      (totalSpaceMulActionHom f').comp (totalSpaceMulActionHom f) :=
  MulActionHom.ext fun x ↦ by
    rw [MulActionHom.comp_apply, coe_totalSpaceMulActionHom, coe_totalSpaceMulActionHom,
      coe_totalSpaceMulActionHom, totalSpaceMap_comp, TopCat.comp_app]

variable (P) in
@[simp]
lemma baseSpaceMap_id : baseSpaceMap (𝟙 P) = 𝟙 (baseSpace P) :=
  ConcreteCategory.hom_ext _ _ fun y ↦ by
    rw [baseSpaceMap_apply, totalSpaceMulActionHom_id, MulActionHom.orbitRelQuotientMap_id,
      TopCat.id_app]
    -- `id_eq` does not rewrite here: `y` is typed as a point of `baseSpace P`, not of the orbit
    -- space that `id` is taken on.
    exact id_eq y

@[simp]
lemma baseSpaceMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    baseSpaceMap (f ≫ f') = baseSpaceMap f ≫ baseSpaceMap f' :=
  ConcreteCategory.hom_ext _ _ fun y ↦ by
    rw [baseSpaceMap_apply, totalSpaceMulActionHom_comp, MulActionHom.orbitRelQuotientMap_comp,
      TopCat.comp_app, baseSpaceMap_apply, baseSpaceMap_apply]
    -- As in `baseSpaceMap_id`, `Function.comp_apply` does not rewrite here.
    exact Function.comp_apply

end circleBorel

open CategoryTheory CirclePair circleBorel in
attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul in
/-- The functor $E$ of Borel pairs: a circle pair with pair $(Y, Y')$ goes to the circle pair
$(Y \times ES^1, Y' \times ES^1)$ with the diagonal action of `Circle`, and an equivariant map of
pairs to its product with the identity of $ES^1$. -/
-- Exposed so that other files can type `forget.obj (total.obj P)` as
-- `TopPair.ofSubset (totalSubset P)`, as `CirclePair.forget` and `CirclePair.of` are.
@[expose]
def circleBorel.total : CirclePair.{u} ⥤ CirclePair.{u} where
  obj P := CirclePair.of (totalSpace P) (totalSubset P) (mapsTo_smul_totalSubset P)
  map f := CirclePair.ofHom (totalSpaceMap f) (totalSpaceMap_smul f) (mapsTo_totalSpaceMap f)
  map_id P := by simp_rw [totalSpaceMap_id]; exact ofHom_id _ _
  map_comp f f' := by simp_rw [totalSpaceMap_comp]; exact (ofHom_comp _ _ _ _ _ _).symm

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

lemma forget_obj_total (P : CirclePair.{u}) :
    forget.obj (total.obj P) = TopPair.ofSubset (totalSubset P) :=
  (rfl)

lemma forget_map_total {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    forget.map (total.map f) = TopPair.ofSubsetMap (totalSpaceMap f) (mapsTo_totalSpaceMap f) :=
  forget_map_ofHom _ _ _

end circleBorel

open CategoryTheory circleBorel in
/-- The functor $B$ of Borel pairs: a circle pair with pair $(Y, Y')$ goes to the pair of orbit
spaces $((Y \times ES^1)/S^1, (Y' \times ES^1)/S^1)$, the second being the image of
$Y' \times ES^1$ in the first. -/
-- Exposed so that other files can type `base.obj P` as `TopPair.ofSubset (baseSubset P)`.
@[expose]
def circleBorel.base : CirclePair.{u} ⥤ TopPair.{u} where
  obj P := TopPair.ofSubset (baseSubset P)
  map f := TopPair.ofSubsetMap (baseSpaceMap f) (mapsTo_baseSpaceMap f)
  map_id P := by simp_rw [baseSpaceMap_id]; exact TopPair.ofSubsetMap_id _
  map_comp f f' := by
    simp_rw [baseSpaceMap_comp]
    exact TopPair.ofSubsetMap_comp _ _ (mapsTo_baseSpaceMap f) (mapsTo_baseSpaceMap f') _

open CategoryTheory circleBorel in
/-- The Borel pairs of circle pairs: for a circle pair with pair $(Y, Y')$, the quotient map
$\pi : (E(Y), E(Y')) \to (B(Y), B(Y'))$ from the pair of `circleBorel.total` to that of
`circleBorel.base`, natural in equivariant maps of pairs. -/
def circleBorel : circleBorel.total.{u} ⋙ CirclePair.forget ⟶ circleBorel.base.{u} where
  app P := TopPair.ofSubsetMap (quotientMap P) (Set.mapsTo_image _ _)
  naturality _ _ f := by
    rw [Functor.comp_map, circleBorel.forget_map_total]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (quotientMap_comp_baseSpaceMap f).symm

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {P Q : CirclePair.{u}}

/-- `Circle` acts on $E(Y)$ diagonally: by the action of `P` on the first factor and by that of
$ES^1$ on the second. -/
@[simp]
lemma total_act_fst_apply (g : Circle) (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (act (total.obj P) g) x = (TopPair.Hom.fst (act P g) x.1, g • x.2) :=
  (of_act_fst_apply (totalSpace P) (totalSubset P) (mapsTo_smul_totalSubset P) g x).trans
    (Prod.ext (smul_fst P g x) (Prod.smul_snd g x))

lemma total_map_fst (f : P ⟶ Q) :
    TopPair.Hom.fst (forget.map (total.map f)) = totalSpaceMap f := by
  rw [forget_map_total]
  exact TopPair.ofSubsetMap_fst _ _

@[simp]
lemma total_map_fst_apply (f : P ⟶ Q) (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (forget.map (total.map f)) x = (TopPair.Hom.fst (forget.map f) x.1, x.2) :=
  (ConcreteCategory.congr_hom (total_map_fst f) x).trans (totalSpaceMap_apply f x)

variable (P) in
lemma base_obj : base.obj P = TopPair.ofSubset (baseSubset P) := (rfl)

lemma base_map (f : P ⟶ Q) :
    base.map f = TopPair.ofSubsetMap (baseSpaceMap f) (mapsTo_baseSpaceMap f) :=
  (rfl)

lemma base_map_fst (f : P ⟶ Q) : TopPair.Hom.fst (base.map f) = baseSpaceMap f :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
lemma base_map_fst_apply (f : P ⟶ Q) (x : (base.obj P).fst) :
    TopPair.Hom.fst (base.map f) x = baseSpaceMap f x :=
  ConcreteCategory.congr_hom (base_map_fst f) x

variable (P) in
lemma app_fst : TopPair.Hom.fst (circleBorel.app P) = quotientMap P :=
  TopPair.ofSubsetMap_fst _ _

variable (P) in
/-- The Borel projection of `P` is the map of pairs given by the quotient map $E(Y) \to B(Y)$. -/
lemma app_eq_ofSubsetMap :
    circleBorel.app P = TopPair.ofSubsetMap (quotientMap P)
      (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) :=
  TopPair.hom_ext_of_fst _ ((app_fst P).trans (TopPair.ofSubsetMap_fst _ _).symm)

/- Not `@[simp]`: the source of `circleBorel.app P` is `(total ⋙ forget).obj P`, which `simp`
rewrites in the types of the left side. The same holds for `proj_app_fst_apply` and `𝟭`. -/
lemma app_fst_apply (x : ((total ⋙ forget).obj P).fst) :
    TopPair.Hom.fst (circleBorel.app P) x = quotientMap P x :=
  ConcreteCategory.congr_hom (app_fst P) x

variable (P) in
private lemma mapsTo_fst_totalSubset :
    Set.MapsTo (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)))
      (totalSubset P) (Set.range (forget.obj P).map) :=
  fun _ hx ↦ hx

variable (P) in
/-- The projection $E(Y) \to Y$ to the first factor, as a map of pairs. -/
private def projPair : forget.obj (total.obj P) ⟶ forget.obj P :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)))
    (mapsTo_fst_totalSubset P) ≫ (TopPair.isoOfSubsetRange (forget.obj P)).inv

private lemma projPair_fst_apply (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (projPair P) x = x.1 :=
  (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans (TopPair.ofSubsetMap_fst_apply _ _ x)

/-- The projection $E(Y) \to Y$ to the first factor, as a natural map of circle pairs. -/
def proj : total.{u} ⟶ 𝟭 CirclePair.{u} where
  app P := homMk (projPair P) fun g ↦ TopPair.hom_ext_of_fst _ <|
    ConcreteCategory.hom_ext _ _ fun x ↦ by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
        projPair_fst_apply, projPair_fst_apply, total_act_fst_apply]
      -- The target of the action is `(𝟭 CirclePair).obj P`, which `rw` cannot turn into `P`.
      simp only [Functor.id_obj]
  naturality P Q f := hom_ext <| ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [Functor.map_comp, Functor.map_comp, forget_map_homMk, forget_map_homMk, Functor.id_map,
      TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
      projPair_fst_apply, projPair_fst_apply, total_map_fst_apply]

lemma proj_app_fst_apply (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (forget.map (proj.app P)) x = x.1 := by
  rw [proj, forget_map_homMk]
  exact projPair_fst_apply x

end circleBorel

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {P Q : CirclePair.{u}} {f : P ⟶ Q}

lemma totalSpaceMap_injective (hf : Function.Injective (TopPair.Hom.fst (forget.map f))) :
    Function.Injective (totalSpaceMap f) := fun x y h ↦ by
  rw [totalSpaceMap_apply, totalSpaceMap_apply] at h
  exact Prod.ext (hf (congrArg Prod.fst h)) (congrArg Prod.snd h :)

/-- An injective equivariant map of pairs induces an injective map of orbit spaces. -/
lemma baseSpaceMap_injective (hf : Function.Injective (TopPair.Hom.fst (forget.map f))) :
    Function.Injective (baseSpaceMap f) := by
  rw [show ⇑(baseSpaceMap f) = (totalSpaceMulActionHom f).orbitRelQuotientMap from
    funext (baseSpaceMap_apply f)]
  exact (totalSpaceMulActionHom f).orbitRelQuotientMap_injective
    (by rw [coe_totalSpaceMulActionHom]; exact totalSpaceMap_injective hf) Function.surjective_id

variable (P) in
/-- If the subspace $Y'$ of the circle pair `P` is all of $Y$, then the subspace $E(Y')$ of its
total Borel pair is all of $E(Y)$. -/
lemma forget_obj_total_obj_map_surjective (hP : Function.Surjective (forget.obj P).map) :
    Function.Surjective (forget.obj (total.obj P)).map := by
  rw [← Set.range_eq_univ, forget_obj_total, TopPair.range_ofSubset_map, Set.eq_univ_iff_forall]
  exact fun x ↦ (mem_totalSubset_iff x).2 (hP x.1)

variable (P) in
/-- If the subspace $Y'$ of the circle pair `P` is all of $Y$, then the subspace $B(Y')$ of its
base Borel pair is all of $B(Y)$. -/
lemma base_obj_map_surjective (hP : Function.Surjective (forget.obj P).map) :
    Function.Surjective (base.obj P).map := by
  rw [← Set.range_eq_univ, base_obj, TopPair.range_ofSubset_map, Set.eq_univ_iff_forall]
  intro y
  obtain ⟨x, rfl⟩ := quotientMap_surjective P y
  exact Set.mem_image_of_mem _ ((mem_totalSubset_iff x).2 (hP x.1))

end circleBorel

/-! ### Products with a pair with trivial action -/

namespace circleBorel

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (P : CirclePair.{u}) (Q : TopPair.{u})

/-- The homeomorphism $E(Y \times Z) \cong E(Y) \times Z$, $((y, z), e) \mapsto ((y, e), z)$, for
a circle pair `P` with ambient space $Y$ and a pair `Q` with ambient space $Z$, on which `Circle`
acts trivially (`CirclePair.prodObj`). It is equivariant for the action of `Circle` on the factor
$E(Y)$ (`totalSpaceProdHomeomorph_smul`). -/
def totalSpaceProdHomeomorph : totalSpace (prodObj P Q) ≃ₜ totalSpace P × Q.fst where
  toFun (x : ((forget.obj P).fst × Q.fst) × ULift.{u} circleUniversalSpace) :=
    ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma totalSpaceProdHomeomorph_apply (y : (forget.obj P).fst) (z : Q.fst)
    (e : ULift.{u} circleUniversalSpace) :
    totalSpaceProdHomeomorph P Q ((y, z), e) = ((y, e), z) :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_fst_fst (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).1.1 = x.1.1 :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_fst_snd (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).1.2 = x.2 :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_snd (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).2 = x.1.2 :=
  (rfl)

lemma totalSpaceProdHomeomorph_symm_apply (x : totalSpace P) (z : Q.fst) :
    (totalSpaceProdHomeomorph P Q).symm (x, z) = ((x.1, z), x.2) :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_symm_fst_fst (x : totalSpace P × Q.fst) :
    ((totalSpaceProdHomeomorph P Q).symm x).1.1 = x.1.1 :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_symm_fst_snd (x : totalSpace P × Q.fst) :
    ((totalSpaceProdHomeomorph P Q).symm x).1.2 = x.2 :=
  (rfl)

@[simp]
lemma totalSpaceProdHomeomorph_symm_snd (x : totalSpace P × Q.fst) :
    ((totalSpaceProdHomeomorph P Q).symm x).2 = x.1.2 :=
  (rfl)

/-- On $E(Y \times Z)$, `g : Circle` acts by `((y, z), e) ↦ ((g • y, z), g • e)`. -/
private lemma smul_prodObj_mk (g : Circle) (y : (forget.obj P).fst) (z : Q.fst)
    (e : ULift.{u} circleUniversalSpace) :
    (g • (((y, z), e) : totalSpace (prodObj P Q))) =
      (((TopPair.Hom.fst (act P g) y, z), g • e) : totalSpace (prodObj P Q)) :=
  Prod.ext ((smul_fst _ g _).trans (act_prodObj_fst_apply P Q g (y, z))) rfl

/-- The homeomorphism $E(Y \times Z) \cong E(Y) \times Z$ is equivariant, for the action of
`Circle` on the factor $E(Y)$ of the target. -/
lemma totalSpaceProdHomeomorph_smul (g : Circle) (x : totalSpace (prodObj P Q)) :
    totalSpaceProdHomeomorph P Q (g • x) =
      (g • (totalSpaceProdHomeomorph P Q x).1, (totalSpaceProdHomeomorph P Q x).2) := by
  obtain ⟨⟨y, z⟩, e⟩ := x
  exact (congrArg (totalSpaceProdHomeomorph P Q) (smul_prodObj_mk P Q g y z e)).trans <|
    Prod.ext (Prod.ext (smul_fst P g (y, e)).symm rfl) rfl

lemma totalSpaceProdHomeomorph_symm_smul (g : Circle) (x : totalSpace P × Q.fst) :
    (totalSpaceProdHomeomorph P Q).symm (g • x.1, x.2) =
      g • (totalSpaceProdHomeomorph P Q).symm x :=
  (totalSpaceProdHomeomorph P Q).injective <| by
    rw [Homeomorph.apply_symm_apply, totalSpaceProdHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- Two points of $E(Y \times Z)$ lie in one orbit exactly when their images in $B(Y) \times Z$
under `totalSpaceProdHomeomorph` followed by the quotient map of $E(Y)$ agree. -/
private lemma prodMap_quotientMap_comp_totalSpaceProdHomeomorph_eq_iff
    (x x' : totalSpace (prodObj P Q)) :
    Prod.map (quotientMap P) id (totalSpaceProdHomeomorph P Q x) =
        Prod.map (quotientMap P) id (totalSpaceProdHomeomorph P Q x') ↔
      x ∈ MulAction.orbit Circle x' := by
  rw [MulAction.mem_orbit_iff, Prod.map_apply, Prod.map_apply, Prod.mk.injEq,
    quotientMap_eq_quotientMap_iff, id, id]
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    refine ⟨g, (totalSpaceProdHomeomorph P Q).injective ?_⟩
    rw [totalSpaceProdHomeomorph_smul]
    exact Prod.ext hg h.symm
  · rintro ⟨g, rfl⟩
    rw [totalSpaceProdHomeomorph_smul]
    exact ⟨⟨g, rfl⟩, rfl⟩

/-- The homeomorphism $B(Y \times Z) \cong B(Y) \times Z$ that `totalSpaceProdHomeomorph` induces
on orbit spaces, given by Tau Ceti's `Topology.IsQuotientMap.orbitRelQuotientHomeomorph`. -/
noncomputable def baseSpaceProdHomeomorph : baseSpace (prodObj P Q) ≃ₜ baseSpace P × Q.fst :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph
    (q := Prod.map (quotientMap P) id ∘ totalSpaceProdHomeomorph P Q)
    ((MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id).isQuotientMap.comp
      (totalSpaceProdHomeomorph P Q).isQuotientMap)
    (prodMap_quotientMap_comp_totalSpaceProdHomeomorph_eq_iff P Q)

@[simp]
lemma baseSpaceProdHomeomorph_quotientMap (x : totalSpace (prodObj P Q)) :
    baseSpaceProdHomeomorph P Q (quotientMap _ x) =
      (quotientMap P (totalSpaceProdHomeomorph P Q x).1, (totalSpaceProdHomeomorph P Q x).2) :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ x

@[simp]
lemma baseSpaceProdHomeomorph_symm_quotientMap (x : totalSpace P) (z : Q.fst) :
    (baseSpaceProdHomeomorph P Q).symm (quotientMap P x, z) =
      quotientMap _ ((totalSpaceProdHomeomorph P Q).symm (x, z)) := by
  rw [Homeomorph.symm_apply_eq, baseSpaceProdHomeomorph_quotientMap, Homeomorph.apply_symm_apply]

/-- A point of $E(Y \times Z)$ lies in $E(Y' \times Z \cup Y \times Z')$ exactly when its image in
$E(Y) \times Z$ lies in $E(Y') \times Z \cup E(Y) \times Z'$. -/
lemma mem_totalSubset_prodObj_iff (x : totalSpace (prodObj P Q)) :
    x ∈ totalSubset (prodObj P Q) ↔
      totalSpaceProdHomeomorph P Q x ∈
        fst (totalSpace P) Q.fst ⁻¹' totalSubset P ∪
          snd (totalSpace P) Q.fst ⁻¹' Set.range Q.map := by
  obtain ⟨⟨y, z⟩, e⟩ := x
  rw [mem_totalSubset_iff (P := prodObj P Q) ((y, z), e), totalSpaceProdHomeomorph_apply]
  -- The cartesian projections of `TopCat` are `Prod.fst` and `Prod.snd` by definition, and
  -- `totalSubset` and `TopPair.prodSubspace` are preimages under them.
  exact (Set.ext_iff.1 (TopPair.range_ofSubset_map (B := (forget.obj P).prodSubspace Q))
    (y, z)).trans Iff.rfl

/-- A point of $B(Y \times Z)$ lies in $B(Y' \times Z \cup Y \times Z')$ exactly when its image in
$B(Y) \times Z$ lies in $B(Y') \times Z \cup B(Y) \times Z'$. -/
lemma mem_baseSubset_prodObj_iff (b : baseSpace (prodObj P Q)) :
    b ∈ baseSubset (prodObj P Q) ↔
      baseSpaceProdHomeomorph P Q b ∈
        fst (baseSpace P) Q.fst ⁻¹' baseSubset P ∪
          snd (baseSpace P) Q.fst ⁻¹' Set.range Q.map := by
  obtain ⟨x, rfl⟩ := quotientMap_surjective _ b
  rw [quotientMap_mem_baseSubset_iff, mem_totalSubset_prodObj_iff,
    baseSpaceProdHomeomorph_quotientMap]
  exact or_congr (quotientMap_mem_baseSubset_iff P).symm Iff.rfl

/-- The isomorphism of pairs $(E(Y \times Z), E(Y' \times Z \cup Y \times Z')) \cong
(E(Y) \times Z, E(Y') \times Z \cup E(Y) \times Z')$ given by `totalSpaceProdHomeomorph`. Its
target is the pair of Tau Ceti's `TopCat.shufflePair` for the pairs $(E(Y), E(Y'))$ and
$(Z, Z')$. -/
def totalProdIso : forget.obj (total.obj (prodObj P Q)) ≅
    TopPair.ofSubset
      (fst (totalSpace P) Q.fst ⁻¹' totalSubset P ∪ snd (totalSpace P) Q.fst ⁻¹' Set.range Q.map) :=
  TopPair.ofSubsetIso (Y := totalSpace P ⊗ Q.fst) (totalSpaceProdHomeomorph P Q)
    (mem_totalSubset_prodObj_iff P Q)

/-- The isomorphism of pairs $(B(Y \times Z), B(Y' \times Z \cup Y \times Z')) \cong
(B(Y) \times Z, B(Y') \times Z \cup B(Y) \times Z')$ given by `baseSpaceProdHomeomorph`. -/
def baseProdIso : base.obj (prodObj P Q) ≅
    TopPair.ofSubset
      (fst (baseSpace P) Q.fst ⁻¹' baseSubset P ∪ snd (baseSpace P) Q.fst ⁻¹' Set.range Q.map) :=
  TopPair.ofSubsetIso (Y := baseSpace P ⊗ Q.fst) (baseSpaceProdHomeomorph P Q)
    (mem_baseSubset_prodObj_iff P Q)

lemma totalProdIso_hom_fst :
    TopPair.Hom.fst (totalProdIso P Q).hom =
      TopCat.ofHom (Y := (totalSpace P ⊗ Q.fst : TopCat.{u}))
        (totalSpaceProdHomeomorph P Q).toContinuousMap :=
  TopPair.ofSubsetIso_hom_fst _ _

lemma totalProdIso_inv_fst :
    TopPair.Hom.fst (totalProdIso P Q).inv =
      TopCat.ofHom (X := (totalSpace P ⊗ Q.fst : TopCat.{u}))
        (totalSpaceProdHomeomorph P Q).symm.toContinuousMap :=
  TopPair.ofSubsetIso_inv_fst _ _

lemma baseProdIso_hom_fst :
    TopPair.Hom.fst (baseProdIso P Q).hom =
      TopCat.ofHom (Y := (baseSpace P ⊗ Q.fst : TopCat.{u}))
        (baseSpaceProdHomeomorph P Q).toContinuousMap :=
  TopPair.ofSubsetIso_hom_fst _ _

lemma baseProdIso_inv_fst :
    TopPair.Hom.fst (baseProdIso P Q).inv =
      TopCat.ofHom (X := (baseSpace P ⊗ Q.fst : TopCat.{u}))
        (baseSpaceProdHomeomorph P Q).symm.toContinuousMap :=
  TopPair.ofSubsetIso_inv_fst _ _

lemma totalProdIso_hom_fst_apply (x : (forget.obj (total.obj (prodObj P Q))).fst) :
    TopPair.Hom.fst (totalProdIso P Q).hom x = totalSpaceProdHomeomorph P Q x :=
  ConcreteCategory.congr_hom (totalProdIso_hom_fst P Q) x

lemma totalProdIso_inv_fst_apply (x : (totalSpace P ⊗ Q.fst : TopCat.{u})) :
    TopPair.Hom.fst (totalProdIso P Q).inv x = (totalSpaceProdHomeomorph P Q).symm x :=
  ConcreteCategory.congr_hom (totalProdIso_inv_fst P Q) x

lemma baseProdIso_hom_fst_apply (x : (base.obj (prodObj P Q)).fst) :
    TopPair.Hom.fst (baseProdIso P Q).hom x = baseSpaceProdHomeomorph P Q x :=
  ConcreteCategory.congr_hom (baseProdIso_hom_fst P Q) x

lemma baseProdIso_inv_fst_apply (x : (baseSpace P ⊗ Q.fst : TopCat.{u})) :
    TopPair.Hom.fst (baseProdIso P Q).inv x = (baseSpaceProdHomeomorph P Q).symm x :=
  ConcreteCategory.congr_hom (baseProdIso_inv_fst P Q) x

/-- Under the homeomorphisms $E(Y \times Z) \cong E(Y) \times Z$ and
$B(Y \times Z) \cong B(Y) \times Z$, the quotient map of $Y \times Z$ is the product of that of
$Y$ with the identity of $Z$. -/
@[reassoc]
lemma quotientMap_comp_baseSpaceProdHomeomorph :
    quotientMap (prodObj P Q) ≫
        TopCat.ofHom (X := baseSpace (prodObj P Q)) (Y := (baseSpace P ⊗ Q.fst : TopCat.{u}))
          (baseSpaceProdHomeomorph P Q).toContinuousMap =
      TopCat.ofHom (Y := (totalSpace P ⊗ Q.fst : TopCat.{u}))
          (totalSpaceProdHomeomorph P Q).toContinuousMap ≫ (quotientMap P ⊗ₘ 𝟙 Q.fst) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopCat.tensor_apply]
    exact baseSpaceProdHomeomorph_quotientMap P Q x

/-- Under the isomorphisms `totalProdIso` and `baseProdIso`, the Borel projection `circleBorel`
of the product of `P` and `Q` is the product of that of `P` with the identity of `Q`. -/
@[reassoc]
lemma app_prodObj_comp_baseProdIso_hom :
    circleBorel.app (prodObj P Q) ≫ (baseProdIso P Q).hom =
      (totalProdIso P Q).hom ≫ TopPair.ofSubsetMap (quotientMap P ⊗ₘ 𝟙 Q.fst)
        (TopCat.mapsTo_tensorHom_preimage_union _ _
          (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx)
          (Set.mapsTo_id _)) :=
  TopPair.hom_ext_of_fst _ <| by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, app_fst, baseProdIso_hom_fst,
      totalProdIso_hom_fst, TopPair.ofSubsetMap_fst]
    exact quotientMap_comp_baseSpaceProdHomeomorph P Q

/-- Under the isomorphism `totalProdIso`, the projection `circleBorel.proj` of the product of `P`
and `Q` is the product of the projection $E(Y) \to Y$ with the identity of $Z$. -/
@[reassoc]
lemma totalProdIso_inv_comp_proj_app :
    (totalProdIso P Q).inv ≫ forget.map (proj.app (prodObj P Q)) =
      TopPair.ofSubsetMap
        (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)) ⊗ₘ 𝟙 Q.fst)
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (fun x hx ↦ (mem_totalSubset_iff x).1 hx)
          (Set.mapsTo_id _)) :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, proj_app_fst_apply,
      totalProdIso_inv_fst_apply]
    exact ((TopPair.ofSubsetMap_fst_apply
      (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)) ⊗ₘ 𝟙 Q.fst) _ x).trans
        (TopCat.tensor_apply _ _ x)).symm

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- The homeomorphism $E(Y \times Z) \cong E(Y) \times Z$ is natural in the circle pair `P` and in
the pair `Q`. -/
lemma totalSpaceProdHomeomorph_totalSpaceMap_prodMap (f : P ⟶ P') (f' : Q ⟶ Q')
    (x : totalSpace (prodObj P Q)) :
    totalSpaceProdHomeomorph P' Q' (totalSpaceMap (prodMap f f') x) =
      (totalSpaceMap f (totalSpaceProdHomeomorph P Q x).1,
        TopPair.Hom.fst f' (totalSpaceProdHomeomorph P Q x).2) := by
  obtain ⟨⟨y, z⟩, e⟩ := x
  rw [totalSpaceMap_apply (prodMap f f') ((y, z), e), totalSpaceProdHomeomorph_apply,
    totalSpaceMap_apply]
  simp only [forget_map_prodMap_fst_apply]
  -- Both sides are `((f y, e), f' z)`; `rw [totalSpaceProdHomeomorph_apply]` does not apply to the
  -- left side, whose argument is typed as a point of `((Y × Z) × ES¹)` and not of `E(Y × Z)`.
  rfl

/-- The homeomorphism $B(Y \times Z) \cong B(Y) \times Z$ is natural in the circle pair `P` and in
the pair `Q`. -/
lemma baseSpaceProdHomeomorph_baseSpaceMap_prodMap (f : P ⟶ P') (f' : Q ⟶ Q')
    (b : baseSpace (prodObj P Q)) :
    baseSpaceProdHomeomorph P' Q' (baseSpaceMap (prodMap f f') b) =
      (baseSpaceMap f (baseSpaceProdHomeomorph P Q b).1,
        TopPair.Hom.fst f' (baseSpaceProdHomeomorph P Q b).2) := by
  obtain ⟨x, rfl⟩ := quotientMap_surjective _ b
  rw [baseSpaceMap_quotientMap_apply, baseSpaceProdHomeomorph_quotientMap,
    baseSpaceProdHomeomorph_quotientMap, totalSpaceProdHomeomorph_totalSpaceMap_prodMap,
    baseSpaceMap_quotientMap_apply]

/-- The isomorphism `totalProdIso` is natural in the circle pair `P` and in the pair `Q`. -/
@[reassoc]
lemma total_map_prodMap_comp_totalProdIso_hom (f : P ⟶ P') (f' : Q ⟶ Q') :
    forget.map (total.map (prodMap f f')) ≫ (totalProdIso P' Q').hom =
      (totalProdIso P Q).hom ≫ TopPair.ofSubsetMap (totalSpaceMap f ⊗ₘ TopPair.Hom.fst f')
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_totalSpaceMap f)
          (TopPair.mapsTo_range_map f')) :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, totalProdIso_hom_fst_apply, totalProdIso_hom_fst_apply,
      total_map_fst]
    exact ((TopPair.ofSubsetMap_fst_apply (totalSpaceMap f ⊗ₘ TopPair.Hom.fst f') _
      (totalSpaceProdHomeomorph P Q x : (totalSpace P ⊗ Q.fst : TopCat.{u}))).trans
        ((TopCat.tensor_apply _ _ _).trans
          (totalSpaceProdHomeomorph_totalSpaceMap_prodMap f f' x).symm)).symm

/-- The isomorphism `baseProdIso` is natural in the circle pair `P` and in the pair `Q`. -/
@[reassoc]
lemma base_map_prodMap_comp_baseProdIso_hom (f : P ⟶ P') (f' : Q ⟶ Q') :
    base.map (prodMap f f') ≫ (baseProdIso P' Q').hom =
      (baseProdIso P Q).hom ≫ TopPair.ofSubsetMap (baseSpaceMap f ⊗ₘ TopPair.Hom.fst f')
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_baseSpaceMap f)
          (TopPair.mapsTo_range_map f')) :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun b ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, baseProdIso_hom_fst_apply, baseProdIso_hom_fst_apply,
      base_map_fst_apply]
    exact ((TopPair.ofSubsetMap_fst_apply (baseSpaceMap f ⊗ₘ TopPair.Hom.fst f') _
      (baseSpaceProdHomeomorph P Q b : (baseSpace P ⊗ Q.fst : TopCat.{u}))).trans
        ((TopCat.tensor_apply _ _ _).trans
          (baseSpaceProdHomeomorph_baseSpaceMap_prodMap f f' b).symm)).symm

end circleBorel

/-! ### The cone of the Borel projection -/

namespace circleChains

open CategoryTheory Limits CirclePair
open scoped CategoryTheory.Prod

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]

/-- The relative singular chains, as a functor of the coefficient object and the pair, with chain
degree $n$ read in cochain degree $N - n$. -/
-- A `def` rather than an `abbrev`, so that `@[reassoc]` keeps `chainsFunctor` in the lemmas it
-- generates. Exposed so that its values are definitionally extensions of singular chains:
-- the statements of `chainsFunctor_map` and of the products in `Circle/CrossProduct.lean`
-- typecheck only then.
@[expose]
noncomputable def chainsFunctor (N : ℤ) : C × TopPair.{u} ⥤ CochainComplex C ℤ :=
  Functor.uncurry.obj (TopPair.singularChainComplexFunctor C) ⋙
    (ComplexShape.embeddingUpIntLE N).extendFunctor C

lemma chainsFunctor_def (N : ℤ) :
    chainsFunctor C N = Functor.uncurry.obj (TopPair.singularChainComplexFunctor C) ⋙
      (ComplexShape.embeddingUpIntLE N).extendFunctor C :=
  (rfl)

lemma chainsFunctor_obj (N : ℤ) (X : C × TopPair.{u}) :
    (chainsFunctor C N).obj X =
      (((TopPair.singularChainComplexFunctor C).obj X.1).obj X.2).extend
        (ComplexShape.embeddingUpIntLE N) :=
  (rfl)

lemma chainsFunctor_map (N : ℤ) {X Y : C × TopPair.{u}} (f : X ⟶ Y) :
    (chainsFunctor C N).map f = HomologicalComplex.extendMap
      ((Functor.uncurry.obj (TopPair.singularChainComplexFunctor C)).map f)
      (ComplexShape.embeddingUpIntLE N) :=
  (rfl)

/-- With the identity on coefficients, `chainsFunctor` sends a map of pairs `g` to the extension of
the map of relative singular chains that `g` induces. -/
lemma chainsFunctor_map_id_prod (N : ℤ) (M : C) {P P' : TopPair.{u}} (g : P ⟶ P') :
    (chainsFunctor C N).map (𝟙 M ×ₘ g) = HomologicalComplex.extendMap
      (((TopPair.singularChainComplexFunctor C).obj M).map g)
      (ComplexShape.embeddingUpIntLE N) :=
  -- `rw [chainsFunctor_def]` fails here, since the right side is typed by the unfolded functor.
  ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod _ _ _ _

/-- At a fixed coefficient object `M`, `chainsFunctor C N` is the functor of extended relative
singular chains with coefficients in `M`, with chain degree $n$ read in cochain degree $N - n$. -/
noncomputable def sectRCompChainsFunctorIso (N : ℤ) (M : C) :
    Prod.sectR M TopPair.{u} ⋙ chainsFunctor C N ≅
      (TopPair.singularChainComplexFunctor C).obj M ⋙
        (ComplexShape.embeddingUpIntLE N).extendFunctor C :=
  Functor.isoWhiskerRight
    ((Functor.currying.unitIso.app (TopPair.singularChainComplexFunctor C)).app M).symm
    ((ComplexShape.embeddingUpIntLE N).extendFunctor C)

/-- The components of `sectRCompChainsFunctorIso` are identities. -/
@[simp]
lemma sectRCompChainsFunctorIso_hom_app (N : ℤ) (M : C) (P : TopPair.{u}) :
    (sectRCompChainsFunctorIso C N M).hom.app P = 𝟙 ((chainsFunctor C N).obj (M, P)) := by
  simp [sectRCompChainsFunctorIso]
  -- `simp` leaves `𝟙 X = 𝟙 Y`, where `X` and `Y` are the same complex written as a value of
  -- `chainsFunctor` and as an extended complex, in categories whose instances agree only after
  -- unfolding; `rw [chainsFunctor_obj]` cannot reach `X` inside `𝟙`, whose type depends on it.
  rfl

/-- The components of the inverse of `sectRCompChainsFunctorIso` are identities. -/
@[simp]
lemma sectRCompChainsFunctorIso_inv_app (N : ℤ) (M : C) (P : TopPair.{u}) :
    (sectRCompChainsFunctorIso C N M).inv.app P = 𝟙 ((chainsFunctor C N).obj (M, P)) := by
  simp [sectRCompChainsFunctorIso]
  -- As in `sectRCompChainsFunctorIso_hom_app`.
  rfl

/-- The complexes of `chainsFunctor C N`, with chain degree $n$ in cochain degree $N - n$, are zero
in the cochain degrees above `N`. -/
instance isStrictlyLE_chainsFunctor_obj (N : ℤ) (X : C × TopPair.{u}) :
    CochainComplex.IsStrictlyLE ((chainsFunctor C N).obj X) N := by
  rw [chainsFunctor_obj]
  infer_instance

variable {C} in
/-- The relative chains of a pair whose subspace is everything vanish, by
`TopPair.isZero_singularChainComplex_of_surjective_map`. -/
lemma isZero_chainsFunctor_obj_of_surjective (N : ℤ) (M : C) {Q : TopPair.{u}}
    (hQ : Function.Surjective Q.map) : IsZero ((chainsFunctor C N).obj (M, Q)) := by
  rw [chainsFunctor_obj, TopPair.singularChainComplexFunctor_obj_obj]
  exact (ComplexShape.embeddingUpIntLE N).extendFunctor C |>.map_isZero
    (TopPair.isZero_singularChainComplex_of_surjective_map _ _ hQ)

/-- The map of relative singular chains $\pi_* : C_\bullet(E(Y), E(Y')) \to
C_\bullet(B(Y), B(Y'))$ induced by the Borel projection `circleBorel`, natural in the coefficient
object and the circle pair, with chain degree $n$ read in cochain degree $1 - n$. -/
def borelChainMap :
    (𝟭 C).prod (circleBorel.total.{u} ⋙ forget) ⋙ chainsFunctor C 1 ⟶
      (𝟭 C).prod circleBorel.base.{u} ⋙ chainsFunctor C 1 :=
  Functor.whiskerRight (NatTrans.prod (𝟙 _) circleBorel) (chainsFunctor C 1)

lemma borelChainMap_app (X : C × CirclePair.{u}) :
    (borelChainMap C).app X = (chainsFunctor C 1).map (𝟙 X.1 ×ₘ circleBorel.app X.2) :=
  (rfl)

variable [HasBinaryBiproducts C]

/-- The cone of the Borel projection as a functor of the coefficient object and the circle pair:
the mapping cone of `circleChains.borelChainMap`. -/
-- Exposed so that its values and maps are definitionally the mapping cones of `borelChainMap` and
-- the maps between them: the statement of `bifunctor_map` typechecks only then.
@[expose]
noncomputable def bifunctor : C × CirclePair.{u} ⥤ CochainComplex C ℤ :=
  NatTrans.mappingConeFunctor (borelChainMap C)

@[simp]
lemma bifunctor_obj (X : C × CirclePair.{u}) :
    (bifunctor C).obj X = CochainComplex.mappingCone ((borelChainMap C).app X) :=
  (rfl)

lemma bifunctor_map {X Y : C × CirclePair.{u}} (f : X ⟶ Y) :
    (bifunctor C).map f = CochainComplex.mappingCone.map _ _
      (((𝟭 C).prod (circleBorel.total ⋙ forget) ⋙ chainsFunctor C 1).map f)
      (((𝟭 C).prod circleBorel.base ⋙ chainsFunctor C 1).map f)
      ((borelChainMap C).naturality f).symm :=
  (rfl)

/-- The cone of the Borel projection is zero in the cochain degrees `n ≥ 2`, since both of its
complexes are (`circleChains.isStrictlyLE_chainsFunctor_obj`). -/
instance isStrictlyLE_bifunctor_obj (X : C × CirclePair.{u}) :
    CochainComplex.IsStrictlyLE ((bifunctor C).obj X) 1 := by
  rw [bifunctor_obj]
  -- `K` and `L` are given so that instance search sees `isStrictlyLE_chainsFunctor_obj` through
  -- the composite functors of `borelChainMap`.
  exact CochainComplex.isStrictlyLE_mappingCone (K := (chainsFunctor C 1).obj _)
    (L := (chainsFunctor C 1).obj _) _ 1 1 1

/-- The third map of the mapping cone triangle of `circleChains.borelChainMap`, with coefficients
in any object: the map `(CochainComplex.mappingCone.triangle _).mor₃` from the cone
`(circleChains.bifunctor C).obj X` to the shifted relative singular chains of the total
pair, with its source and target written through `circleChains.bifunctor` and
`circleChains.chainsFunctor`, so that it composes with the maps typed by them. -/
noncomputable def bifunctorTriangleMor₃ (X : C × CirclePair.{u}) :
    (bifunctor C).obj X ⟶
      ((chainsFunctor C 1).obj (X.1, forget.obj (circleBorel.total.obj X.2)))⟦(1 : ℤ)⟧ :=
  (CochainComplex.mappingCone.triangle ((borelChainMap C).app X)).mor₃

lemma bifunctorTriangleMor₃_def (X : C × CirclePair.{u}) :
    bifunctorTriangleMor₃ C X =
      (CochainComplex.mappingCone.triangle ((borelChainMap C).app X)).mor₃ :=
  (rfl)

variable {C} in
/-- **The cone of the Borel projection vanishes on a pair whose subspace is everything.** If the
embedding of the subspace of the circle pair `P` is surjective, then so are those of its Borel
pairs `(E(Y), E(Y'))` and `(B(Y), B(Y'))`, whose relative chains therefore vanish
(`TopPair.isZero_singularChainComplex_of_surjective_map`), and with them the cone of `π_*`. -/
lemma isZero_bifunctor_obj_of_surjective (M : C) {P : CirclePair.{u}}
    (hP : Function.Surjective (forget.obj P).map) : IsZero ((bifunctor C).obj (M, P)) := by
  rw [bifunctor_obj]
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  exact ((CochainComplex.mappingCone.isZero_X_iff _ n).2
    ⟨(HomologicalComplex.eval _ _ _).map_isZero (isZero_chainsFunctor_obj_of_surjective 1 M
        (circleBorel.forget_obj_total_obj_map_surjective P hP)),
      (HomologicalComplex.eval _ _ _).map_isZero (isZero_chainsFunctor_obj_of_surjective 1 M
        (circleBorel.base_obj_map_surjective P hP))⟩).eq_of_src _ _

end circleChains

open CategoryTheory in
/-- **The cone of the Borel projection.** For a circle pair `P` with pair $(Y, Y')$, the mapping
cone of the map $\pi_*$ of relative singular chains with coefficients in `R` from
$(E(Y), E(Y'))$ to $(B(Y), B(Y'))$ (`circleBorel`), with chain degree $n$ read in cochain degree
$1 - n$. In cochain degree $-j$ it is $C_j(E(Y), E(Y')) \oplus C_{j+1}(B(Y), B(Y'))$, the chain
degree $j + 1$ of the cone of $\pi_*$; so the equivariant chains $C^{S^1}_{j-1}$, the chain degree
$j + 1$ of that cone, sit in cochain degree $-j$. It is functorial in equivariant maps of pairs. -/
-- Exposed so that its values and maps are definitionally those of `circleChains.bifunctor`: the
-- statement of `circleChains_map` typechecks only then.
@[expose]
noncomputable def circleChains (R : Type u) [Ring R] :
    CirclePair.{u} ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Prod.sectR (ModuleCat.of R R) CirclePair.{u} ⋙ circleChains.bifunctor (ModuleCat.{u} R)

open CategoryTheory in
lemma circleChains_def (R : Type u) [Ring R] :
    circleChains R =
      Prod.sectR (ModuleCat.of R R) CirclePair.{u} ⋙ circleChains.bifunctor (ModuleCat.{u} R) :=
  (rfl)

open CategoryTheory in
@[simp]
lemma circleChains_obj (R : Type u) [Ring R] (P : CirclePair.{u}) :
    (circleChains R).obj P =
      (circleChains.bifunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, P) :=
  (rfl)

open CategoryTheory in
open scoped CategoryTheory.Prod in
lemma circleChains_map (R : Type u) [Ring R] {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f = (circleChains.bifunctor (ModuleCat.{u} R)).map
      (𝟙 (ModuleCat.of R R) ×ₘ f) :=
  (rfl)

namespace circleChains

open CategoryTheory CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (R : Type u) [Ring R] (P : CirclePair.{u})

/-- The inclusion of the relative singular chains of the orbit pair $(B(Y), B(Y'))$ into the cone
`(circleChains R).obj P`: the map `CochainComplex.mappingCone.inr` of the cone of $\pi_*$, with
its target written as `(circleChains R).obj P`, so that it composes with maps typed by
`circleChains R`. -/
noncomputable def inr :
    (chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P) ⟶
      (circleChains R).obj P :=
  CochainComplex.mappingCone.inr ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))

lemma inr_def :
    inr R P =
      CochainComplex.mappingCone.inr
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) :=
  (rfl)

/-- The third map of the mapping cone triangle of $\pi_*$, from the cone `(circleChains R).obj P`
to the relative singular chains of $(E(Y), E(Y'))$ shifted by one: the map
`circleChains.bifunctorTriangleMor₃` with coefficients in `R`, with its source written as
`(circleChains R).obj P`, so that it composes with maps typed by `circleChains R`. -/
noncomputable def triangleMor₃ :
    (circleChains R).obj P ⟶
      ((chainsFunctor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R R, forget.obj (total.obj P)))⟦(1 : ℤ)⟧ :=
  bifunctorTriangleMor₃ (ModuleCat.{u} R) (ModuleCat.of R R, P)

lemma triangleMor₃_def :
    triangleMor₃ R P = (CochainComplex.mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ :=
  (rfl)

variable {R P} in
/-- **Naturality of `circleChains.inr`**: for an equivariant map of pairs `f : P ⟶ P'`, the
inclusion of the chains of the orbit pair into the cone commutes with the maps that `f` induces on
the chains of the orbit pairs and on the cones. -/
@[reassoc (attr := simp)]
lemma inr_naturality {P' : CirclePair.{u}} (f : P ⟶ P') :
    inr R P ≫ (circleChains R).map f =
      (chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f) ≫ inr R P' :=
  ((NatTrans.mappingConeInrShortComplex (borelChainMap (ModuleCat.{u} R))).f.naturality
    (𝟙 (ModuleCat.of R R) ×ₘ f)).symm

variable {R P} in
/-- **Naturality of `circleChains.triangleMor₃`**: for an equivariant map of pairs `f : P ⟶ P'`,
the third map of the cone triangle commutes with the map that `f` induces on the cones and the
shift of the map that it induces on the chains of the total pairs. -/
@[reassoc]
lemma triangleMor₃_naturality {P' : CirclePair.{u}} (f : P ⟶ P') :
    (circleChains R).map f ≫ triangleMor₃ R P' =
      triangleMor₃ R P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (total.map f)))⟦(1 : ℤ)⟧' :=
  (NatTrans.mappingConeInrShortComplex (borelChainMap (ModuleCat.{u} R))).g.naturality
    (𝟙 (ModuleCat.of R R) ×ₘ f)

/-- The inclusion `circleChains.inr` followed by the third map `circleChains.triangleMor₃` of the
cone triangle is zero. -/
@[reassoc (attr := simp)]
lemma inr_triangleMor₃ : inr R P ≫ triangleMor₃ R P = 0 := by
  rw [inr_def, triangleMor₃_def]
  exact (CochainComplex.mappingCone.triangleRotateShortComplex _).zero

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair
open scoped CategoryTheory.Prod

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G]

/-- **The cone of the Borel projection with twisted coefficients.** For an action `P` of a monoid
`G` on a circle pair, commuting with the action of `Circle`, and an action `L` of `G` on a
coefficient object, `g` acts on the cone `circleChains.bifunctor` of `P` with coefficients in `L`
by its action on the coefficients together with the map that its action on the pair induces. This
is the analogue for the cone of Tau Ceti's `TopPair.diagonalChainAction`. -/
-- Exposed, as Tau Ceti's `TopPair.diagonalChainAction` is, so that the statement of
-- `diagonalAction_map` typechecks.
@[expose]
noncomputable def diagonalAction (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u}) :
    SingleObj G ⥤ CochainComplex C ℤ :=
  L.prod' P ⋙ bifunctor C

variable (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})

@[simp]
lemma diagonalAction_obj (Y : SingleObj G) :
    (diagonalAction L P).obj Y = (bifunctor C).obj (L.obj Y, P.obj Y) :=
  (rfl)

lemma diagonalAction_map {Y Y' : SingleObj G} (g : Y ⟶ Y') :
    (diagonalAction L P).map g = (bifunctor C).map (L.map g ×ₘ P.map g) :=
  (rfl)

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]

/-- In each degree, `chainsFunctor` sends a map of subpairs, with the identity on coefficients,
to a monomorphism. -/
private lemma mono_chainsFunctor_map_f {N : ℤ} (M : C) {P P' : TopPair.{u}} (g : P ⟶ P')
    (hg : Function.Injective (TopPair.Hom.fst g))
    (hA : ∀ x, TopPair.Hom.fst g x ∈ Set.range P'.map → x ∈ Set.range P.map) (i : ℤ) :
    Mono (((chainsFunctor C N).map (𝟙 M ×ₘ g)).f i) := by
  have := TopPair.mono_singularChainComplexFunctor_obj_map_f g M hg hA
  rw [chainsFunctor_map_id_prod]
  exact HomologicalComplex.mono_extendMap_f _ _ i

variable {P Q : CirclePair.{u}} {f : P ⟶ Q}

private lemma mem_range_total_of_mem_range
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : (forget.obj (total.obj P)).fst)
    (hx : TopPair.Hom.fst (forget.map (total.map f)) x ∈ Set.range (forget.obj (total.obj Q)).map) :
    x ∈ Set.range (forget.obj (total.obj P)).map := by
  -- The pairs of `total` are `TopPair.ofSubset (totalSubset _)` by definition (`forget_obj_total`),
  -- which `rw` cannot use here, since `x` and the map of pairs are typed by them.
  have hQ := Set.ext_iff.1 (TopPair.range_ofSubset_map (B := totalSubset Q)) _ |>.1 hx
  rw [total_map_fst_apply] at hQ
  exact (Set.ext_iff.1 (TopPair.range_ofSubset_map (B := totalSubset P)) x).2
    (hA _ ((mem_totalSubset_iff (P := Q) _).1 hQ))

private lemma mem_range_base_of_mem_range
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : (base.obj P).fst)
    (hx : TopPair.Hom.fst (base.map f) x ∈ Set.range (base.obj Q).map) :
    x ∈ Set.range (base.obj P).map := by
  -- As above, with `base_obj` in place of `forget_obj_total`.
  have hQ := Set.ext_iff.1 (TopPair.range_ofSubset_map (B := baseSubset Q)) _ |>.1 hx
  rw [base_map_fst_apply] at hQ
  refine (Set.ext_iff.1 (TopPair.range_ofSubset_map (B := baseSubset P)) x).2 ?_
  obtain ⟨x, rfl⟩ := quotientMap_surjective P x
  rw [baseSpaceMap_quotientMap_apply, quotientMap_mem_baseSubset_iff,
    mem_totalSubset_iff, totalSpaceMap_apply] at hQ
  rw [quotientMap_mem_baseSubset_iff, mem_totalSubset_iff]
  exact hA _ hQ

variable [HasBinaryBiproducts C]

/-- **Injectivity of the cone for invariant subpairs**, with coefficients in any object: for an
equivariant map of pairs `f : (Y, Y') ⟶ (Z, Z')` that is injective with `Y' = f⁻¹(Z')`, such as
the inclusion of an invariant subpair $(Y, Y \cap Z')$, the map of cones that `f` induces is a
monomorphism in each degree. -/
theorem mono_bifunctor_map_f (M : C)
    (hf : Function.Injective (TopPair.Hom.fst (forget.map f)))
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (n : ℤ) :
    Mono (((bifunctor C).map (𝟙 M ×ₘ f)).f n) := by
  -- `Functor.prod` maps `𝟙 M ×ₘ f` to `𝟙 M ×ₘ forget.map (total.map f)` and `𝟙 M ×ₘ base.map f`
  -- by definition.
  have : ∀ i, Mono ((((𝟭 C).prod (total ⋙ forget) ⋙ chainsFunctor C 1).map
      (𝟙 M ×ₘ f)).f i) := mono_chainsFunctor_map_f M (forget.map (total.map f))
    (by rw [total_map_fst]; exact totalSpaceMap_injective hf) (mem_range_total_of_mem_range hA)
  have : ∀ i, Mono ((((𝟭 C).prod base ⋙ chainsFunctor C 1).map
      (𝟙 M ×ₘ f)).f i) := mono_chainsFunctor_map_f M (base.map f)
    (by rw [base_map_fst]; exact baseSpaceMap_injective hf) (mem_range_base_of_mem_range hA)
  rw [bifunctor_map]
  exact CochainComplex.mappingCone.mono_map_f _ _ _ _ _ n (n + 1) rfl

/-- **Injectivity of the cone for invariant subpairs**: for an equivariant map of pairs
`f : (Y, Y') ⟶ (Z, Z')` that is injective with `Y' = f⁻¹(Z')`, such as the inclusion of an
invariant subpair $(Y, Y \cap Z')$, the map `(circleChains R).map f` is a monomorphism in each
degree. -/
theorem mono_map_of_subset (R : Type u) [Ring R]
    (hf : Function.Injective (TopPair.Hom.fst (forget.map f)))
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (n : ℤ) :
    Mono (((circleChains R).map f).f n) := by
  rw [circleChains_map]
  exact mono_bifunctor_map_f (ModuleCat.of R R) hf hA n

end circleChains

/-! ### The transfer -/

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

/-- **The transfer**, with coefficients in any object: the map from the cone of the Borel
projection to the relative singular chains of the pair, shifted by one, given by the third map of
the mapping cone triangle (`CochainComplex.mappingCone.triangle`, the map to the shifted source
induced by `-CochainComplex.mappingCone.fst`) followed by the map that the projection
$E(Y) \to Y$ (`circleBorel.proj`) induces on chains. In cochain degree $-j$ it sends
$C^{S^1}_{j-1}(Y, Y')$ to $C_j(Y, Y')$, raising the chain degree by one. It is natural in the
coefficient object and the circle pair. -/
noncomputable def bifunctorTransfer :
    bifunctor C ⟶
      (𝟭 C).prod forget.{u} ⋙ chainsFunctor C 1 ⋙ shiftFunctor (CochainComplex C ℤ) (1 : ℤ) :=
  (NatTrans.mappingConeInrShortComplex (borelChainMap C)).g ≫
    Functor.whiskerRight (Functor.whiskerRight
      (NatTrans.prod (𝟙 (𝟭 C)) (Functor.whiskerRight proj forget)) (chainsFunctor C 1))
      (shiftFunctor (CochainComplex C ℤ) (1 : ℤ))

@[simp]
lemma bifunctorTransfer_app (X : C × CirclePair.{u}) :
    (bifunctorTransfer C).app X =
      bifunctorTriangleMor₃ C X ≫
        ((chainsFunctor C 1).map (𝟙 X.1 ×ₘ forget.map (proj.app X.2)))⟦(1 : ℤ)⟧' :=
  -- `bifunctor C` is `NatTrans.mappingConeFunctor (borelChainMap C)` by definition, so `rw` cannot
  -- split the composite; after the first map, which is `bifunctorTriangleMor₃` by definition, the
  -- components of the whiskered natural transformations are those of `proj` by definition.
  NatTrans.comp_app _ _ X |>.trans (by rw [NatTrans.mappingConeInrShortComplex_g_app]; rfl)

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (R : Type u) [Ring R]

/-- **The transfer** $\pi^! : C^{S^1}_{j-1}(Y, Y') \to C_j(Y, Y')$, from `circleChains R` to the
relative singular chains of the pair with coefficients in `R`, shifted by one: the third map of
the mapping cone triangle of $\pi_*$, that is the map to the shifted source $C_\bullet(E(Y), E(Y'))$
with Mathlib's sign convention, followed by the map that the projection $E(Y) \to Y$ induces on
chains. In cochain degree $-j$ the target is $C_j(Y, Y')$. -/
noncomputable def transfer :
    circleChains R ⟶ forget ⋙ Prod.sectR (ModuleCat.of R R) TopPair.{u} ⋙
      chainsFunctor (ModuleCat.{u} R) 1 ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ) :=
  Functor.whiskerLeft (Prod.sectR (ModuleCat.of R R) CirclePair.{u})
    (bifunctorTransfer (ModuleCat.{u} R))

@[simp]
lemma transfer_app (P : CirclePair.{u}) :
    (transfer R).app P = (bifunctorTransfer (ModuleCat.{u} R)).app (ModuleCat.of R R, P) :=
  (rfl)

/-- The transfer is the third map `circleChains.triangleMor₃` of the mapping cone triangle,
followed by the map that the projection $E(Y) \to Y$ induces on chains, shifted by one. -/
lemma transfer_app_eq_triangleMor₃_comp (P : CirclePair.{u}) :
    (transfer R).app P =
      triangleMor₃ R P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (proj.app P)))⟦(1 : ℤ)⟧' := by
  rw [transfer_app]
  -- `triangleMor₃ R P` is `bifunctorTriangleMor₃ _ (ModuleCat.of R R, P)` with its source written
  -- as `(circleChains R).obj P`, and the shifted map has its objects written through `(R, P)`;
  -- the two sides agree up to these definitional equalities, which `exact` sees through.
  exact bifunctorTransfer_app _ _

/-- **Naturality of the transfer**: for an equivariant map of pairs `f`, the transfer commutes
with the map of cones and the map of chains that `f` induces. -/
@[reassoc]
lemma transfer_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f ≫ (transfer R).app Q =
      (transfer R).app P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map f))⟦(1 : ℤ)⟧' := by
  rw [(transfer R).naturality, Functor.comp_map, Functor.comp_map, Functor.comp_map,
    Prod.sectR_map]

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G]

/-- **The transfer with twisted coefficients**: for an action `P` of a monoid `G` on a circle
pair, commuting with the action of `Circle`, and an action `L` of `G` on a coefficient object, the
transfer `circleChains.bifunctorTransfer` from the cone with the diagonal action
`circleChains.diagonalAction L P` to the relative singular chains with Tau Ceti's diagonal action
`TopPair.diagonalChainAction`, shifted by one. Its naturality says that the transfer commutes
with the actions of `G`. -/
noncomputable def diagonalActionTransfer (L : SingleObj G ⥤ C)
    (P : SingleObj G ⥤ CirclePair.{u}) :
    diagonalAction L P ⟶ TopPair.diagonalChainAction L (P ⋙ forget) ⋙
      (ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
        shiftFunctor (CochainComplex C ℤ) (1 : ℤ) :=
  Functor.whiskerLeft (L.prod' P) (bifunctorTransfer C)

@[simp]
lemma diagonalActionTransfer_app (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})
    (Y : SingleObj G) :
    (diagonalActionTransfer L P).app Y = (bifunctorTransfer C).app (L.obj Y, P.obj Y) :=
  (rfl)

/-- **Naturality of the transfer with twisted coefficients**: for an equivariant map `τ : P ⟶ Q`
of actions of `G` on circle pairs, the transfers `circleChains.diagonalActionTransfer` of `P` and
of `Q` commute with the map of cones and with the map of relative chains, extended and shifted,
that `τ` induces. -/
@[reassoc]
lemma diagonalActionTransfer_naturality (L : SingleObj G ⥤ C)
    {P Q : SingleObj G ⥤ CirclePair.{u}} (τ : P ⟶ Q) :
    (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ) (bifunctor C) :
        diagonalAction L P ⟶ diagonalAction L Q) ≫ diagonalActionTransfer L Q =
      diagonalActionTransfer L P ≫ Functor.whiskerRight
        (TopPair.diagonalChainActionMap L (Functor.whiskerRight τ forget))
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
          shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) := by
  ext Y : 2
  have := (bifunctorTransfer C).naturality
    ((𝟙 (L.obj Y), τ.app Y) : (L.obj Y, P.obj Y) ⟶ (L.obj Y, Q.obj Y))
  rw [Functor.comp_map, Functor.comp_map, Functor.prod_map, Functor.id_map,
    chainsFunctor_map_id_prod, ← Functor.whiskerRight_app τ forget Y,
    ← TopPair.diagonalChainActionMap_app] at this
  -- The two sides of the goal are the components at `Y` of the composites, and `this` states
  -- them with the components unfolded; `rw` cannot split the composites of the goal, whose first
  -- map is typed by `L.prod' P ⋙ bifunctor C` rather than by `diagonalAction L P`.
  exact this

end circleChains

/-! ### The Borel projection is a principal bundle -/

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (P : CirclePair.{u})

/-- The projection $E(Y) \to ES^1$ to the second factor is equivariant. -/
lemma smul_snd_down (g : Circle) (x : totalSpace P) : (g • x).2.down = g • x.2.down := by
  rw [smul_snd, ULift.smul_down]

/-- The atlas of the quotient map $E(Y) \to B(Y)$ whose charts are read off the vertex labels of
the second factor: the chart of index `i` lies over the points of $B(Y)$ whose $ES^1$ coordinate
has positive `i`-th Milnor weight, and sends a point to its orbit and the `i`-th label of its
$ES^1$ coordinate (`SymplecticGeometry.milnorOrbitAtlas`). -/
def atlas :
    TauCeti.MapFiber.Atlas Circle (Quotient.mk (MulAction.orbitRel Circle (totalSpace P))) :=
  milnorOrbitAtlas (fun x : totalSpace P ↦ x.2.down) (by fun_prop) (smul_snd_down P)

theorem atlas_def :
    atlas P = milnorOrbitAtlas (fun x : totalSpace P ↦ x.2.down) (by fun_prop) (smul_snd_down P) :=
  (rfl)

/-- **The Borel projection is a principal bundle.** For a circle pair `P` with ambient space `Y`,
the fibres of the quotient map $\pi : E(Y) \to B(Y)$ (`circleBorel.quotientMap`, whose underlying
map is `Quotient.mk _` by `circleBorel.coe_quotientMap`) form a principal `Circle`-bundle, with
the charts of `circleBorel.atlas` and with `Circle` acting on the right as it acts on $E(Y)$
(the instance on `OrbitFiber`). -/
theorem isPrincipal :
    letI := (atlas P).fiberBundle
    TauCeti.PrincipalBundle Circle (OrbitFiber Circle (totalSpace P)) :=
  principalBundle_milnorOrbitAtlas _ _ _

end circleBorel

end SymplecticGeometry

end

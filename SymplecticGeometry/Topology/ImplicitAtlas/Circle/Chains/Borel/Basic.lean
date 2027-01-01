/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import SymplecticGeometry.Topology.Algebra.GroupAction.Quotient
public import SymplecticGeometry.Topology.Category.CirclePair
public import SymplecticGeometry.Topology.Category.TopCat.OrbitQuotient
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LabelAction
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Topology.Algebra.MulAction.ULift
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible
import SymplecticGeometry.Topology.Homeomorph.Prod
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant

/-!
# The Borel pairs of a circle pair

The spaces of the Borel construction for circle pairs, on which the chain model of
`Circle`-equivariant homology of `Circle/Chains/Basic.lean` is built.

This file starts with the universal space `circleUniversalSpace` of the circle: Milnor's total
space `TauCeti.MilnorTotalSpace Circle`, on which `Circle` acts on the left by multiplying the
vertex labels (`TauCeti.MilnorTotalSpace.instMulActionLabel`, for the action of `Circle` on itself
by multiplication). The action is jointly continuous
(`TauCeti.MilnorTotalSpace.instContinuousSMulLabel`) and free
(`TauCeti.MilnorTotalSpace.instIsCancelSMulLabel`), and the space is contractible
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
(`circleBorel.totalSpaceMap_injective`, `circleBorel.baseSpaceMap_injective`), and embeddings
to embeddings (`circleBorel.isEmbedding_totalSpaceMap`, `circleBorel.isEmbedding_baseSpaceMap`).

For a space $X$ with a jointly continuous action of `Circle`, the spaces of the circle pair
$(X, \emptyset)$ (`CirclePair.ofSpace`) are $X \times ES^1$ and its orbit space, for the diagonal
action given by the action on $X$ (`circleBorel.totalSpaceOfSpaceHomeomorph`,
`circleBorel.baseSpaceOfSpaceHomeomorph`). These are homeomorphisms and not equalities, since
`CirclePair.mulAction` is not exposed: outside `CirclePair.lean`, the action that it reads off
`CirclePair.ofSpace X` is the given action on $X$ only up to lemmas such as
`CirclePair.ofSpace_act_fst_apply'`.

For a pair `Q` with pair $(Z, Z')$, on which `Circle` acts trivially, and the product circle pair
`CirclePair.prodObj P Q`, reordering the factors is a homeomorphism
$E(Y \times Z) \cong E(Y) \times Z$ (`circleBorel.totalSpaceProdHomeomorph`, the interchange
`Homeomorph.prodRightComm` of the last two factors), equivariant for the
action on the factor $E(Y)$. It descends to a homeomorphism $B(Y \times Z) \cong B(Y) \times Z$
(`circleBorel.baseSpaceProdHomeomorph`), by Tau Ceti's
`Topology.IsQuotientMap.orbitRelQuotientHomeomorph`: the quotient map $E(Y) \to B(Y)$ is
open (`circleBorel.isOpenQuotientMap_quotientMap`), so that its product with the identity of
$Z$ is a quotient map (`IsOpenQuotientMap.prodMap`), the argument of Tau Ceti's
`TauCeti.MulAction.orbitRelQuotientProdHomeomorph`. Both carry the subspaces onto the unions of
preimages of Tau Ceti's `TopCat.shufflePair`, which gives the isomorphisms of pairs
`circleBorel.totalProdIso` and `circleBorel.baseProdIso`. Under them, `circleBorel` and
`circleBorel.proj` of the product are the products of those of `P` with the identity of $Z$
(`circleBorel.app_prodObj_comp_baseProdIso_hom`, `circleBorel.totalProdIso_inv_comp_proj_app`),
and they are natural in `P` and `Q` (`circleBorel.total_map_prodMap_comp_totalProdIso_hom`,
`circleBorel.base_map_prodMap_comp_baseProdIso_hom`).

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
* `SymplecticGeometry.circleBorel.totalSpaceOfSpaceHomeomorph`,
  `SymplecticGeometry.circleBorel.baseSpaceOfSpaceHomeomorph`: for the circle pair $(X, \emptyset)$,
  the homeomorphisms of $E(X)$ with $X \times ES^1$ and of $B(X)$ with the orbit space of
  $X \times ES^1$.
* `SymplecticGeometry.circleBorel.totalSpaceProdHomeomorph`,
  `SymplecticGeometry.circleBorel.baseSpaceProdHomeomorph`: the homeomorphisms
  $E(Y \times Z) \cong E(Y) \times Z$ and $B(Y \times Z) \cong B(Y) \times Z$ for a pair $(Z, Z')$
  with the trivial action, and `SymplecticGeometry.circleBorel.totalProdIso`,
  `SymplecticGeometry.circleBorel.baseProdIso`, the isomorphisms of pairs that they give.

## Main results

* `SymplecticGeometry.circleBorel.pathConnectedSpace_totalSpace`,
  `SymplecticGeometry.circleBorel.pathConnectedSpace_baseSpace`: if the ambient space $Y$ of a
  circle pair is path connected, so are $E(Y)$, since $ES^1$ is contractible, and its quotient
  $B(Y)$.
* `SymplecticGeometry.circleBorel.isPrincipal`: $\pi : E(Y) \to B(Y)$ is a principal
  `Circle`-bundle, for the atlas `circleBorel.atlas`; `circleBorel.hasPrincipalOrbitBundle` states
  it as `SymplecticGeometry.HasPrincipalOrbitBundle`.

## Implementation notes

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

/-- The space $E(Y) = Y \times ES^1$ of a circle pair whose ambient space $Y$ is path connected is
path connected, since $ES^1$ is contractible. -/
instance pathConnectedSpace_totalSpace [PathConnectedSpace (forget.obj P).fst] :
    PathConnectedSpace (totalSpace P) :=
  inferInstanceAs (PathConnectedSpace ((forget.obj P).fst × ULift.{u} circleUniversalSpace))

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

/-- The Borel space $B(Y) = E(Y)/S^1$ of a circle pair whose ambient space $Y$ is path connected is
path connected, as a quotient of $E(Y)$ (Mathlib's instance for `Quotient`). -/
instance pathConnectedSpace_baseSpace [PathConnectedSpace (forget.obj P).fst] :
    PathConnectedSpace (baseSpace P) :=
  inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel Circle (totalSpace P))))

/-- The quotient map $\pi : E(Y) \to B(Y)$, the quotient map `TopCat.orbitRelQuotientMk` of the
action of `Circle` on $E(Y)$. -/
def quotientMap : totalSpace P ⟶ baseSpace P :=
  TopCat.orbitRelQuotientMk Circle (totalSpace P)

lemma quotientMap_def : quotientMap P = TopCat.orbitRelQuotientMk Circle (totalSpace P) :=
  (rfl)

lemma quotientMap_apply (x : totalSpace P) :
    quotientMap P x = (Quotient.mk _ x : MulAction.orbitRel.Quotient Circle (totalSpace P)) :=
  TopCat.orbitRelQuotientMk_apply Circle x

@[simp]
lemma quotientMap_smul (g : Circle) (x : totalSpace P) :
    quotientMap P (g • x) = quotientMap P x :=
  TopCat.orbitRelQuotientMk_smul Circle g x

/-- Two points of $E(Y)$ have the same image in $B(Y)$ exactly when they lie in one orbit. -/
lemma quotientMap_eq_quotientMap_iff {x y : totalSpace P} :
    quotientMap P x = quotientMap P y ↔ ∃ g : Circle, g • y = x :=
  TopCat.orbitRelQuotientMk_eq_orbitRelQuotientMk_iff Circle

lemma coe_quotientMap : ⇑(quotientMap P) = Quotient.mk _ :=
  TopCat.coe_orbitRelQuotientMk Circle _

lemma quotientMap_surjective : Function.Surjective (quotientMap P) :=
  TopCat.orbitRelQuotientMk_surjective Circle _

lemma isQuotientMap_quotientMap : Topology.IsQuotientMap (quotientMap P) :=
  TopCat.isQuotientMap_orbitRelQuotientMk Circle _

/-- The quotient map $E(Y) \to B(Y)$ is open, as is every quotient map by a group action. -/
lemma isOpenQuotientMap_quotientMap : IsOpenQuotientMap (quotientMap P) :=
  TopCat.isOpenQuotientMap_orbitRelQuotientMk Circle _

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

/-- When the subspace $Y'$ of `P` is empty, so is $E(Y') = Y' \times ES^1$. -/
lemma totalSubset_eq_empty [IsEmpty (forget.obj P).snd] : totalSubset P = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ isEmptyElim ((mem_totalSubset_iff _).1 hx).choose

/-- When the subspace $Y'$ of `P` is empty, so is $B(Y')$. -/
lemma baseSubset_eq_empty [IsEmpty (forget.obj P).snd] : baseSubset P = ∅ := by
  rw [baseSubset_def, totalSubset_eq_empty, Set.image_empty]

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
by these types, and Tau Ceti's maps of bundles over a continuous map of bases take this form. It
is the continuous map of orbit spaces induced by the equivariant map `totalSpaceMulActionHom f`. -/
def orbitSpaceMap (f : P ⟶ Q) :
    C(MulAction.orbitRel.Quotient Circle (totalSpace P),
      MulAction.orbitRel.Quotient Circle (totalSpace Q)) :=
  (totalSpaceMulActionHom f).orbitRelQuotientContinuousMap (continuous_totalSpaceMulActionHom f)

lemma orbitSpaceMap_def (f : P ⟶ Q) :
    orbitSpaceMap f =
      (totalSpaceMulActionHom f).orbitRelQuotientContinuousMap
        (continuous_totalSpaceMulActionHom f) :=
  (rfl)

lemma orbitSpaceMap_apply (f : P ⟶ Q) (y : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    orbitSpaceMap f y = (totalSpaceMulActionHom f).orbitRelQuotientMap y := by
  rw [orbitSpaceMap_def, MulActionHom.orbitRelQuotientContinuousMap_apply]

/-- The continuous map of orbit spaces sends the orbit of `x` to the orbit of its image under
the equivariant map `totalSpaceMulActionHom f`. -/
@[simp]
lemma orbitSpaceMap_mk (f : P ⟶ Q) (x : totalSpace P) :
    orbitSpaceMap f (Quotient.mk _ x) = Quotient.mk _ (totalSpaceMulActionHom f x) := by
  rw [orbitSpaceMap_def, MulActionHom.orbitRelQuotientContinuousMap_mk]

/-- The map $B(Y) \to B(Z)$ induced on orbit spaces by a morphism of circle pairs `f`. -/
def baseSpaceMap (f : P ⟶ Q) : baseSpace P ⟶ baseSpace Q :=
  TopCat.ofHom (orbitSpaceMap f)

lemma baseSpaceMap_def (f : P ⟶ Q) : baseSpaceMap f = TopCat.ofHom (orbitSpaceMap f) :=
  (rfl)

lemma coe_orbitSpaceMap (f : P ⟶ Q) : ⇑(orbitSpaceMap f) = baseSpaceMap f :=
  (rfl)

lemma baseSpaceMap_apply (f : P ⟶ Q) (y : baseSpace P) :
    baseSpaceMap f y = (totalSpaceMulActionHom f).orbitRelQuotientMap y := by
  -- `baseSpace P` is the space of orbits as a bundled space; `y` is read as an orbit.
  rw [← coe_orbitSpaceMap]
  exact orbitSpaceMap_apply f y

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

/-- If the subspace of `P` is the preimage of that of `Q` under `f`, then the subspace $B(Y')$ of
the Borel pair of `P` is the preimage of the subspace $B(Z')$ of that of `Q` under the map
$B(Y) \to B(Z)$. -/
lemma mem_baseSubset_iff_baseSpaceMap_mem (f : P ⟶ Q)
    (hsub : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : baseSpace P) :
    x ∈ baseSubset P ↔ baseSpaceMap f x ∈ baseSubset Q := by
  obtain ⟨y, rfl⟩ := quotientMap_surjective P x
  rw [baseSpaceMap_quotientMap_apply, quotientMap_mem_baseSubset_iff,
    quotientMap_mem_baseSubset_iff]
  refine ⟨fun hy ↦ mapsTo_totalSpaceMap f hy, fun hy ↦ ?_⟩
  rw [mem_totalSubset_iff, totalSpaceMap_fst] at hy
  exact (mem_totalSubset_iff y).2 (hsub y.1 hy)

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

/-- The ambient space of the total Borel pair of `P` is $Y \times ES^1$. -/
lemma forget_obj_total_fst (P : CirclePair.{u}) :
    (forget.obj (total.obj P)).fst =
      TopCat.of ((forget.obj P).fst × ULift.{u} circleUniversalSpace) :=
  (rfl)

/-- The subspace of the total Borel pair of `P`, as a subset of $E(Y)$, is $E(Y')$. -/
lemma range_forget_obj_total_map (P : CirclePair.{u}) :
    Set.range (forget.obj (total.obj P)).map = totalSubset P :=
  TopPair.range_ofSubset_map (B := totalSubset P)

/-- When the subspace $Y'$ of `P` is empty, so is the subspace $E(Y')$ of its Borel total pair. -/
instance isEmpty_forget_obj_total_snd (P : CirclePair.{u}) [IsEmpty (forget.obj P).snd] :
    IsEmpty (forget.obj (total.obj P)).snd := by
  rw [forget_obj_total]
  exact Set.isEmpty_coe_sort.2 (totalSubset_eq_empty P)

lemma forget_map_total {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    forget.map (total.map f) = TopPair.ofSubsetMap (totalSpaceMap f) (mapsTo_totalSpaceMap f) :=
  forget_map_ofHom _ _ _

/-- An equation between points of $Y \times ES^1$, read in the ambient space of the total Borel
pair of `P`, is one in $Y \times ES^1$. As a `simp` lemma it retypes such an equation, so that
`simp` closes it once its two sides agree, as `CirclePair.forget_obj_of_fst_eq_iff` does for the
circle pairs `CirclePair.of`. -/
@[simp]
lemma forget_obj_total_obj_fst_eq_iff (P : CirclePair.{u})
    (a b : (forget.obj P).fst × ULift.{u} circleUniversalSpace) :
    Eq (α := (forget.obj (total.obj P)).fst) a b ↔ a = b :=
  Iff.rfl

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
    Eq (α := (forget.obj P).fst × ULift.{u} circleUniversalSpace)
      (TopPair.Hom.fst (act (total.obj P) g) x) (TopPair.Hom.fst (act P g) x.1, g • x.2) :=
  (of_act_fst_apply (totalSpace P) (totalSubset P) (mapsTo_smul_totalSubset P) g x).trans
    (Prod.ext (smul_fst P g x) (Prod.smul_snd g x))

/-- The action `mulAction (total.obj P)` of `Circle` on the ambient space of the circle pair
`total.obj P` is the action on $E(Y)$: `g • x`, read in that ambient space, is `g • x` in
`totalSpace P`. -/
lemma total_smul_eq (g : Circle) (x : (forget.obj (total.obj P)).fst) :
    g • x = HSMul.hSMul (β := totalSpace P) g x :=
  (smul_def _ g x).trans (of_act_fst_apply _ _ (mapsTo_smul_totalSubset P) g x)

lemma total_map_fst (f : P ⟶ Q) :
    TopPair.Hom.fst (forget.map (total.map f)) = totalSpaceMap f := by
  rw [forget_map_total]
  exact TopPair.ofSubsetMap_fst _ _

@[simp]
lemma total_map_fst_apply (f : P ⟶ Q) (x : (forget.obj (total.obj P)).fst) :
    Eq (α := (forget.obj Q).fst × ULift.{u} circleUniversalSpace)
      (TopPair.Hom.fst (forget.map (total.map f)) x) (TopPair.Hom.fst (forget.map f) x.1, x.2) :=
  (ConcreteCategory.congr_hom (total_map_fst f) x).trans (totalSpaceMap_apply f x)

variable (P) in
lemma base_obj : base.obj P = TopPair.ofSubset (baseSubset P) := (rfl)

variable (P) in
/-- The subspace of the Borel pair of `P`, as a subset of $B(Y)$, is $B(Y')$. -/
lemma range_base_obj_map : Set.range (base.obj P).map = baseSubset P :=
  TopPair.range_ofSubset_map (B := baseSubset P)

variable (P) in
/-- The ambient space of the Borel pair `base.obj P` is the orbit space $B(Y) = E(Y)/S^1$
(`baseSpace_def`), written as `TopCat.of` of the orbit space: the base of the Borel line bundle,
where Tau Ceti's `TauCeti.eulerClass` takes its values. -/
lemma base_obj_fst :
    (base.obj P).fst = TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P)) :=
  (rfl)

variable (P) in
/-- The ambient space of the Borel pair `base.obj P` is path connected when the ambient space of
`P` is: it is the Borel space $B(Y)$. -/
instance pathConnectedSpace_base_obj_fst [PathConnectedSpace (forget.obj P).fst] :
    PathConnectedSpace (base.obj P).fst :=
  inferInstanceAs (PathConnectedSpace (baseSpace P))

variable (P) in
/-- An equation between points of $B(Y)$, read in the ambient space of the Borel pair
`base.obj P`, is one in $B(Y)$, as in `forget_obj_total_obj_fst_eq_iff`. -/
@[simp]
lemma base_obj_fst_eq_iff (a b : baseSpace P) : Eq (α := (base.obj P).fst) a b ↔ a = b :=
  Iff.rfl

variable (P) in
/-- An equation between orbits of `Circle` in $E(Y)$, read in the ambient space of the Borel pair
`base.obj P`, is one between orbits. Unlike `base_obj_fst_eq_iff`, this applies to points typed as
orbits rather than as points of `baseSpace P`, such as the base points of vectors of the Borel line
bundle. -/
@[simp]
lemma base_obj_fst_eq_iff' (a b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    Eq (α := (base.obj P).fst) a b ↔ a = b :=
  Iff.rfl

variable (P) in
/-- When the subspace $Y'$ of `P` is empty, so is the subspace $B(Y')$ of its Borel pair. -/
instance isEmpty_base_obj_snd [IsEmpty (forget.obj P).snd] : IsEmpty (base.obj P).snd := by
  rw [base_obj]
  exact Set.isEmpty_coe_sort.2 (baseSubset_eq_empty P)

lemma base_map (f : P ⟶ Q) :
    base.map f = TopPair.ofSubsetMap (baseSpaceMap f) (mapsTo_baseSpaceMap f) :=
  (rfl)

lemma base_map_fst (f : P ⟶ Q) : TopPair.Hom.fst (base.map f) = baseSpaceMap f :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
lemma base_map_fst_apply (f : P ⟶ Q) (x : (base.obj P).fst) :
    Eq (α := baseSpace Q) (TopPair.Hom.fst (base.map f) x) (baseSpaceMap f x) :=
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
/-- The identification of $Y \times ES^1$ with the ambient space of the total Borel pair of `P`
(`forget_obj_total_fst`), followed by the ambient map of the Borel projection, is the quotient map
of $Y \times ES^1$ to its orbit space, followed by the identification of that orbit space with the
ambient space of the Borel pair (`base_obj_fst`), as `eqToHom_comp_proj_app_fst` is for the
projection to `Y`. The last cast keeps the two sides at the same type, so that `rw` and `simp`
use the lemma. -/
lemma eqToHom_comp_app_fst :
    eqToHom (forget_obj_total_fst P).symm ≫ TopPair.Hom.fst (circleBorel.app P) =
      TopCat.orbitRelQuotientMk Circle ((forget.obj P).fst × ULift.{u} circleUniversalSpace) ≫
        eqToHom (base_obj_fst P).symm :=
  ConcreteCategory.hom_ext _ _ fun x ↦ app_fst_apply x

/-- The Borel projection $E(Y) \to B(Y)$ is constant on the orbits of `Circle` in $E(Y)$. -/
lemma app_fst_smul (g : Circle) (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (circleBorel.app P) (g • x) = TopPair.Hom.fst (circleBorel.app P) x := by
  rw [app_fst_apply, app_fst_apply, ← quotientMap_smul P g x]
  exact congrArg _ (total_smul_eq g x)

variable (P) in
private lemma mapsTo_fst_totalSubset :
    Set.MapsTo (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)))
      (totalSubset P) (Set.range (forget.obj P).map) :=
  fun _ hx ↦ hx

variable (P) in
/-- The projection $E(Y) \to Y$ to the first factor, as a map of pairs. -/
private def projPair : forget.obj (total.obj P) ⟶ forget.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)))
    (mapsTo_fst_totalSubset P)

private lemma projPair_fst_apply (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (projPair P) x = x.1 :=
  TopPair.ofSubsetLift_fst_apply _ _ x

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

variable (P) in
/-- The ambient map of the Borel projection of `P` is the projection $Y \times ES^1 \to Y$ to
the first factor. -/
lemma proj_app_fst :
    TopPair.Hom.fst (forget.map (proj.app P)) =
      TopCat.ofHom (ContinuousMap.fst : C(totalSpace P, (forget.obj P).fst)) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ proj_app_fst_apply x

variable (P) in
/-- The identification of $Y \times ES^1$ with the ambient space of the total Borel pair of `P`
(`forget_obj_total_fst`), followed by the ambient map of `proj.app P`, is the projection
$Y \times ES^1 \to Y$ to the first factor. -/
lemma eqToHom_comp_proj_app_fst :
    eqToHom (forget_obj_total_fst P).symm ≫ TopPair.Hom.fst (forget.map (proj.app P)) =
      TopCat.ofHom (X := TopCat.of ((forget.obj P).fst × ULift.{u} circleUniversalSpace))
        ContinuousMap.fst :=
  ConcreteCategory.hom_ext _ _ fun x ↦ proj_app_fst_apply x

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

lemma isEmbedding_totalSpaceMap (hf : Topology.IsEmbedding (TopPair.Hom.fst (forget.map f))) :
    Topology.IsEmbedding (totalSpaceMap f) := funext (totalSpaceMap_apply f) ▸ hf.prodMap .id

/-- An equivariant embedding of ambient spaces induces an embedding of orbit spaces. -/
lemma isEmbedding_baseSpaceMap (hf : Topology.IsEmbedding (TopPair.Hom.fst (forget.map f))) :
    Topology.IsEmbedding (baseSpaceMap f) :=
  funext (baseSpaceMap_apply f) ▸ (totalSpaceMulActionHom f).isEmbedding_orbitRelQuotientMap
    (coe_totalSpaceMulActionHom f ▸ isEmbedding_totalSpaceMap hf) Function.surjective_id

/-- The image of $E(Y) \to E(Z)$ is the product of the image of the map of ambient spaces with
$ES^1$. -/
lemma range_totalSpaceMap :
    Set.range (totalSpaceMap f) = Prod.fst ⁻¹' Set.range (TopPair.Hom.fst (forget.map f)) :=
  funext (totalSpaceMap_apply f) ▸
    (Set.range_prodMap (m₂ := id)).trans (by rw [Set.range_id, Set.prod_univ])

/-- The image of $B(Y) \to B(Z)$ is the image in $B(Z)$ of that of $E(Y) \to E(Z)$. -/
lemma range_baseSpaceMap :
    Set.range (baseSpaceMap f) = quotientMap Q '' Set.range (totalSpaceMap f) := by
  ext b
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := quotientMap_surjective P b
    exact ⟨totalSpaceMap f x, ⟨x, rfl⟩, (baseSpaceMap_quotientMap_apply f x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨quotientMap P x, baseSpaceMap_quotientMap_apply f x⟩

/-- An equivariant map of pairs that is a homeomorphism of ambient spaces induces a homeomorphism
$E(Y) \cong E(Z)$. -/
instance isIso_totalSpaceMap [IsIso (TopPair.Hom.fst (forget.map f))] :
    IsIso (totalSpaceMap f) :=
  (TopCat.isIso_iff_isHomeomorph _).2 <| funext (totalSpaceMap_apply f) ▸
    ((TopCat.isIso_iff_isHomeomorph _).1 inferInstance).prodMap .id

/-- An equivariant map of pairs that is a homeomorphism of ambient spaces induces a homeomorphism
$B(Y) \cong B(Z)$. -/
instance isIso_baseSpaceMap [IsIso (TopPair.Hom.fst (forget.map f))] : IsIso (baseSpaceMap f) := by
  have h := (TopCat.isIso_iff_isHomeomorph (TopPair.Hom.fst (forget.map f))).1 inferInstance
  have h' := (TopCat.isIso_iff_isHomeomorph (totalSpaceMap f)).1 inferInstance
  refine (TopCat.isIso_iff_isHomeomorph _).2 (isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isEmbedding_baseSpaceMap h.isEmbedding, fun b ↦ ?_⟩)
  obtain ⟨z, rfl⟩ := quotientMap_surjective Q b
  obtain ⟨x, rfl⟩ := h'.surjective z
  exact ⟨quotientMap P x, baseSpaceMap_quotientMap_apply f x⟩

/-- An equivariant map of pairs that is a homeomorphism of ambient spaces induces a homeomorphism
of the ambient spaces $E(Y) \cong E(Z)$ of the total Borel pairs. -/
instance isIso_fst_forget_map_total_map [IsIso (TopPair.Hom.fst (forget.map f))] :
    IsIso (TopPair.Hom.fst (forget.map (total.map f))) := by
  rw [total_map_fst]
  exact isIso_totalSpaceMap

/-- An equivariant map of pairs that is a homeomorphism of ambient spaces induces a homeomorphism
of the ambient spaces $B(Y) \cong B(Z)$ of the orbit pairs. -/
instance isIso_fst_base_map [IsIso (TopPair.Hom.fst (forget.map f))] :
    IsIso (TopPair.Hom.fst (base.map f)) := by
  rw [base_map_fst]
  exact isIso_baseSpaceMap

variable (P) in
/-- If the subspace $Y'$ of the circle pair `P` is all of $Y$, then the subspace $E(Y')$ of its
total Borel pair is all of $E(Y)$. -/
lemma forget_obj_total_obj_map_surjective (hP : Function.Surjective (forget.obj P).map) :
    Function.Surjective (forget.obj (total.obj P)).map := by
  refine Set.range_eq_univ.1 ((range_forget_obj_total_map P).trans (Set.eq_univ_of_forall ?_))
  exact fun x ↦ (mem_totalSubset_iff x).2 (hP x.1)

variable (P) in
/-- If the subspace $Y'$ of the circle pair `P` is all of $Y$, then the subspace $B(Y')$ of its
base Borel pair is all of $B(Y)$. -/
lemma base_obj_map_surjective (hP : Function.Surjective (forget.obj P).map) :
    Function.Surjective (base.obj P).map := by
  refine Set.range_eq_univ.1 ((range_base_obj_map P).trans (Set.eq_univ_of_forall fun y ↦ ?_))
  obtain ⟨x, rfl⟩ := quotientMap_surjective P y
  exact Set.mem_image_of_mem _ ((mem_totalSubset_iff x).2 (hP x.1))

end circleBorel

/-! ### The Borel construction of a space -/

namespace circleBorel

open CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (X : Type u) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- The space $E(X)$ of the circle pair $(X, \emptyset)$ is $X \times ES^1$: the homeomorphism
`CirclePair.ofSpaceHomeomorph` on the first factor. -/
def totalSpaceOfSpaceHomeomorph :
    totalSpace (ofSpace (TopCat.of X)) ≃ₜ X × ULift.{u} circleUniversalSpace :=
  (ofSpaceHomeomorph (TopCat.of X)).prodCongr (Homeomorph.refl _)

lemma totalSpaceOfSpaceHomeomorph_apply (x : totalSpace (ofSpace (TopCat.of X))) :
    totalSpaceOfSpaceHomeomorph X x = (ofSpaceHomeomorph (TopCat.of X) x.1, x.2) :=
  (rfl)

lemma totalSpaceOfSpaceHomeomorph_symm_apply (x : X × ULift.{u} circleUniversalSpace) :
    (totalSpaceOfSpaceHomeomorph X).symm x = ((ofSpaceHomeomorph (TopCat.of X)).symm x.1, x.2) :=
  (rfl)

/-- `totalSpaceOfSpaceHomeomorph` is equivariant, for the diagonal action of `Circle` on
$X \times ES^1$ given by its action on `X`. -/
lemma totalSpaceOfSpaceHomeomorph_smul (g : Circle) (x : totalSpace (ofSpace (TopCat.of X))) :
    totalSpaceOfSpaceHomeomorph X (g • x) = g • totalSpaceOfSpaceHomeomorph X x := by
  rw [totalSpaceOfSpaceHomeomorph_apply, totalSpaceOfSpaceHomeomorph_apply, smul_fst, smul_snd,
    ofSpace_act_fst_apply', Homeomorph.apply_symm_apply, Prod.smul_mk]

/-- The inverse of `totalSpaceOfSpaceHomeomorph` is equivariant. -/
lemma totalSpaceOfSpaceHomeomorph_symm_smul (g : Circle) (x : X × ULift.{u} circleUniversalSpace) :
    (totalSpaceOfSpaceHomeomorph X).symm (g • x) = g • (totalSpaceOfSpaceHomeomorph X).symm x := by
  rw [Homeomorph.symm_apply_eq, totalSpaceOfSpaceHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- The orbit space $B(X)$ of the circle pair $(X, \emptyset)$ is the orbit space of the diagonal
action of `Circle` on $X \times ES^1$ given by its action on `X`: the homeomorphism that
`totalSpaceOfSpaceHomeomorph` induces on orbit spaces. -/
def baseSpaceOfSpaceHomeomorph :
    baseSpace (ofSpace (TopCat.of X)) ≃ₜ
      MulAction.orbitRel.Quotient Circle (X × ULift.{u} circleUniversalSpace) :=
  Homeomorph.orbitRelQuotientCongr (totalSpaceOfSpaceHomeomorph X)
    (totalSpaceOfSpaceHomeomorph_smul X)

/-- `baseSpaceOfSpaceHomeomorph` sends the orbit of `x` to the orbit of its image under
`totalSpaceOfSpaceHomeomorph`. -/
@[simp]
lemma baseSpaceOfSpaceHomeomorph_quotientMap (x : totalSpace (ofSpace (TopCat.of X))) :
    baseSpaceOfSpaceHomeomorph X (quotientMap _ x) =
      Quotient.mk _ (totalSpaceOfSpaceHomeomorph X x) := by
  rw [quotientMap_apply]
  exact Homeomorph.orbitRelQuotientCongr_mk _ _ x

/-- The inverse of `baseSpaceOfSpaceHomeomorph` sends the orbit of a point of $X \times ES^1$ to
the orbit of its image under the inverse of `totalSpaceOfSpaceHomeomorph`. -/
@[simp]
lemma baseSpaceOfSpaceHomeomorph_symm_mk (x : X × ULift.{u} circleUniversalSpace) :
    (baseSpaceOfSpaceHomeomorph X).symm (Quotient.mk _ x) =
      quotientMap _ ((totalSpaceOfSpaceHomeomorph X).symm x) := by
  rw [Homeomorph.symm_apply_eq, baseSpaceOfSpaceHomeomorph_quotientMap,
    Homeomorph.apply_symm_apply]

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
def totalSpaceProdHomeomorph : totalSpace (prodObj P Q) ≃ₜ totalSpace P × Q.fst :=
  Homeomorph.prodRightComm (forget.obj P).fst Q.fst (ULift.{u} circleUniversalSpace)

lemma totalSpaceProdHomeomorph_apply (y : (forget.obj P).fst) (z : Q.fst)
    (e : ULift.{u} circleUniversalSpace) :
    totalSpaceProdHomeomorph P Q ((y, z), e) = ((y, e), z) :=
  Homeomorph.prodRightComm_apply _ _ _ ((y, z), e)

-- The coordinates of `x.1`, a point of the ambient space of `forget.obj (prodObj P Q)`, are read
-- through `prodObjHomeomorph`, the form in which `act_prodObj_fst_apply'` and
-- `forget_map_prodMap_fst_apply'` leave them, so that `ext <;> simp` closes equations such as
-- `totalSpaceProdHomeomorph_smul`.
@[simp]
lemma totalSpaceProdHomeomorph_fst_fst (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).1.1 = (prodObjHomeomorph P Q x.1).1 :=
  (congrArg (·.1.1) (Homeomorph.prodRightComm_apply _ _ _ x)).trans
    (fst_prodObjHomeomorph P Q x.1).symm

@[simp]
lemma totalSpaceProdHomeomorph_fst_snd (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).1.2 = x.2 :=
  congrArg (·.1.2) (Homeomorph.prodRightComm_apply _ _ _ x)

@[simp]
lemma totalSpaceProdHomeomorph_snd (x : totalSpace (prodObj P Q)) :
    (totalSpaceProdHomeomorph P Q x).2 = (prodObjHomeomorph P Q x.1).2 :=
  (congrArg Prod.snd (Homeomorph.prodRightComm_apply _ _ _ x)).trans
    (snd_prodObjHomeomorph P Q x.1).symm

lemma totalSpaceProdHomeomorph_symm_apply (x : totalSpace P) (z : Q.fst) :
    (totalSpaceProdHomeomorph P Q).symm (x, z) = ((x.1, z), x.2) :=
  DFunLike.congr_fun (Homeomorph.prodRightComm_symm _ _ _) (x, z) |>.trans
    (Homeomorph.prodRightComm_apply _ _ _ (x, z))

-- The point of the ambient space of `forget.obj (prodObj P Q)` is given through
-- `prodObjHomeomorph`, so that `simp` cancels it against the `prodObjHomeomorph` of
-- `totalSpaceProdHomeomorph_fst_fst` and `totalSpaceProdHomeomorph_snd`.
@[simp]
lemma totalSpaceProdHomeomorph_symm_fst (x : totalSpace P × Q.fst) :
    ((totalSpaceProdHomeomorph P Q).symm x).1 = (prodObjHomeomorph P Q).symm (x.1.1, x.2) :=
  (congrArg Prod.fst (totalSpaceProdHomeomorph_symm_apply P Q x.1 x.2)).trans
    (prodObjHomeomorph_symm_apply P Q (x.1.1, x.2)).symm

@[simp]
lemma totalSpaceProdHomeomorph_symm_snd (x : totalSpace P × Q.fst) :
    ((totalSpaceProdHomeomorph P Q).symm x).2 = x.1.2 :=
  congrArg Prod.snd (totalSpaceProdHomeomorph_symm_apply P Q x.1 x.2)

/-- The homeomorphism $E(Y \times Z) \cong E(Y) \times Z$ is equivariant, for the action of
`Circle` on the factor $E(Y)$ of the target. -/
lemma totalSpaceProdHomeomorph_smul (g : Circle) (x : totalSpace (prodObj P Q)) :
    totalSpaceProdHomeomorph P Q (g • x) =
      (g • (totalSpaceProdHomeomorph P Q x).1, (totalSpaceProdHomeomorph P Q x).2) := by
  ext <;> simp

lemma totalSpaceProdHomeomorph_symm_smul (g : Circle) (x : totalSpace P × Q.fst) :
    (totalSpaceProdHomeomorph P Q).symm (g • x.1, x.2) =
      g • (totalSpaceProdHomeomorph P Q).symm x :=
  (totalSpaceProdHomeomorph P Q).injective (by ext <;> simp)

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
    (((isOpenQuotientMap_quotientMap P).prodMap IsOpenQuotientMap.id).isQuotientMap.comp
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
  exact (Set.ext_iff.1 (range_forget_obj_prodObj_map P Q) (y, z)).trans Iff.rfl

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
    refine (totalSpaceProdHomeomorph_symm_fst P Q x).trans ?_
    rw [prodObjHomeomorph_symm_apply]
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
  ext <;> simp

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

/-- The orbit projection of $E(Y)$ is a principal `Circle`-bundle. -/
theorem hasPrincipalOrbitBundle : HasPrincipalOrbitBundle Circle (totalSpace P) :=
  .intro _ (isPrincipal P)

end circleBorel

end SymplecticGeometry

end

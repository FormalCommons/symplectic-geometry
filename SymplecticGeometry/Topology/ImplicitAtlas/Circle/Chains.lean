/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import SymplecticGeometry.Topology.Category.CirclePair
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LeftAction
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle
public import TauCeti.Topology.Algebra.MulAction.ULift
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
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

## Main results

* `SymplecticGeometry.circleBorel.isPrincipal`: $\pi : E(Y) \to B(Y)$ is a principal
  `Circle`-bundle.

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
abbrev totalSpace : TopCat.{u} :=
  TopCat.of ((forget.obj P).fst × ULift.{u} circleUniversalSpace)

/-- The subspace $E(Y') = Y' \times ES^1$ of `totalSpace P`, for the subspace $Y'$ of `P`. -/
def totalSubset : Set (totalSpace P) := Prod.fst ⁻¹' Set.range (forget.obj P).map

lemma mem_totalSubset_iff {P : CirclePair.{u}} (x : totalSpace P) :
    x ∈ totalSubset P ↔ x.1 ∈ Set.range (forget.obj P).map :=
  Iff.rfl

lemma smul_fst (g : Circle) (x : totalSpace P) :
    (g • x).1 = TopPair.Hom.fst (act P g) x.1 :=
  smul_def P g x.1

lemma mapsTo_smul_totalSubset (g : Circle) :
    Set.MapsTo (g • ·) (totalSubset P) (totalSubset P) :=
  fun x hx ↦ by
    rw [mem_totalSubset_iff, smul_fst]
    exact mapsTo_act_range P g hx

/-- The orbit space $B(Y) = E(Y)/S^1$, the Borel construction of the ambient space of `P`. -/
abbrev baseSpace : TopCat.{u} :=
  TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))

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
  rw [quotientMap_apply, quotientMap_apply, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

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

@[simp]
lemma totalSpaceMap_apply (f : P ⟶ Q) (x : totalSpace P) :
    totalSpaceMap f x = (TopPair.Hom.fst (forget.map f) x.1, x.2) :=
  (rfl)

lemma totalSpaceMap_smul (f : P ⟶ Q) (g : Circle) (x : totalSpace P) :
    totalSpaceMap f (g • x) = g • totalSpaceMap f x :=
  Prod.ext (by
    rw [totalSpaceMap_apply, totalSpaceMap_apply, smul_fst, smul_fst]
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

/-- The map $B(Y) \to B(Z)$ induced on orbit spaces by a morphism of circle pairs `f`. -/
def baseSpaceMap (f : P ⟶ Q) : baseSpace P ⟶ baseSpace Q :=
  TopCat.ofHom ⟨(totalSpaceMulActionHom f).orbitRelQuotientMap,
    (totalSpaceMulActionHom f).continuous_orbitRelQuotientMap (totalSpaceMap f).hom.continuous⟩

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
  ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [totalSpaceMap_apply, CategoryTheory.Functor.map_id, TopPair.Hom.fst_id, TopCat.id_app,
      TopCat.id_app]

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
      TopCat.id_app, id_eq]

@[simp]
lemma baseSpaceMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    baseSpaceMap (f ≫ f') = baseSpaceMap f ≫ baseSpaceMap f' :=
  ConcreteCategory.hom_ext _ _ fun y ↦ by
    rw [baseSpaceMap_apply, totalSpaceMulActionHom_comp, MulActionHom.orbitRelQuotientMap_comp,
      TopCat.comp_app, baseSpaceMap_apply, baseSpaceMap_apply, Function.comp_apply]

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

lemma base_map_fst (f : P ⟶ Q) : TopPair.Hom.fst (base.map f) = baseSpaceMap f :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
lemma base_map_fst_apply (f : P ⟶ Q) (x : (base.obj P).fst) :
    TopPair.Hom.fst (base.map f) x = baseSpaceMap f x :=
  ConcreteCategory.congr_hom (base_map_fst f) x

variable (P) in
lemma app_fst : TopPair.Hom.fst (circleBorel.app P) = quotientMap P :=
  TopPair.ofSubsetMap_fst _ _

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

/-! ### The Borel projection is a principal bundle -/

namespace circleBorel

open CategoryTheory CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable (P : CirclePair.{u})

/-- The projection $E(Y) \to ES^1$ to the second factor is equivariant. -/
lemma smul_snd_down (g : Circle) (x : totalSpace P) : (g • x).2.down = g • x.2.down := by
  rw [Prod.smul_snd, ULift.smul_down]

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
the charts of `circleBorel.atlas` and with `Circle` acting on the right as it acts on $E(Y)$. -/
theorem isPrincipal :
    letI := (atlas P).fiberBundle
    letI := MulAction.toMulOpposite Circle (totalSpace P)
    letI := TauCeti.MapFiber.mulAction
      (MulAction.quotientMk_toMulOpposite_smul (G := Circle) (X := totalSpace P))
    TauCeti.PrincipalBundle Circle
      (TauCeti.MapFiber (Quotient.mk (MulAction.orbitRel Circle (totalSpace P)))) :=
  principalBundle_milnorOrbitAtlas _ _ _

end circleBorel

end SymplecticGeometry

end

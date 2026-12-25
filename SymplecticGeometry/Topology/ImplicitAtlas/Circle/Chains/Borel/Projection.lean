/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic

/-!
# The projection of the Borel total pair is a homotopy equivalence of pairs

For a circle pair `P` with pair $(Y, Y')$, the projection
$p : (E(Y), E(Y')) \to (Y, Y')$, $(y, e') \mapsto y$ (`SymplecticGeometry.circleBorel.proj`), is a
homotopy equivalence of pairs, since $E(Y) = Y \times ES^1$ and Tau Ceti's Milnor model of $ES^1$
is contractible (`TauCeti.MilnorTotalSpace.instContractibleSpace`). For a point $e$ of $ES^1$:

* the map of pairs $s_e : (Y, Y') \to (E(Y), E(Y'))$, $y \mapsto (y, e)$
  (`SymplecticGeometry.circleBorel.projSection`), is a section of $p$
  (`SymplecticGeometry.circleBorel.projSection_comp_proj_app`);
* a contraction of $ES^1$ to $e$, applied to the second factor, is a homotopy of maps of pairs
  from $s_e \circ p$ to the identity of $(E(Y), E(Y'))$
  (`SymplecticGeometry.circleBorel.projHomotopy`), which keeps $E(Y')$ inside $E(Y')$ since it
  does not move the first factor. It is `TopPair.prodRightHomotopy`, the homotopy that deforms
  the product of any pair with a contractible space onto a slice, carried to $(E(Y), E(Y'))$ by
  Tau Ceti's `TopPair.ofSubsetProdRightIso`, since $E(Y')$ is the subset of $E(Y) = Y \times ES^1$
  over $Y'$.

So, by `TopPair.singularChainComplexHomotopyEquiv`, the relative singular chain maps of $p$ and
$s_e$ are inverse chain homotopy equivalences, with coefficients in any object of a preadditive
category with coproducts (`SymplecticGeometry.circleBorel.projChainHomotopyEquiv`), and both are
quasi-isomorphisms (`SymplecticGeometry.circleBorel.quasiIso_singularChainComplexMap_proj`,
`SymplecticGeometry.circleBorel.quasiIso_singularChainComplexMap_projSection`): the projection
induces isomorphisms on the homology of relative singular chains in every degree, also when
those chains are read in cochain degrees
(`SymplecticGeometry.circleChains.quasiIso_chainsFunctor_map_proj`). The
argument is that of `SymplecticGeometry.circleBorel.lineBundleZeroSectionChainHomotopyEquiv` for
the Borel line bundle. On ambient spaces alone, the homotopy equivalence $Y \simeq Y \times ES^1$
is Tau Ceti's `ContinuousMap.HomotopyEquiv.prodContractibleAt`; here it is needed as a homotopy
equivalence of pairs.

## Main definitions

* `SymplecticGeometry.circleBorel.totalIsoProdRight`: the Borel total pair $(E(Y), E(Y'))$ as
  the product pair $(Y \times ES^1, Y' \times ES^1)$.
* `SymplecticGeometry.circleBorel.projSection`: the section $y \mapsto (y, e)$ of the projection,
  as a map of pairs.
* `SymplecticGeometry.circleBorel.projHomotopy`: the homotopy of maps of pairs from the projection
  followed by the section to the identity.
* `SymplecticGeometry.circleBorel.projChainHomotopyEquiv`: the chain homotopy equivalence of
  relative singular chains given by the projection and the section.

## Main results

* `SymplecticGeometry.circleBorel.quasiIso_singularChainComplexMap_proj`: the projection
  $E(Y) \to Y$ induces a quasi-isomorphism of relative singular chains.
* `SymplecticGeometry.circleChains.quasiIso_chainsFunctor_map_proj`: the same for the chains
  `circleChains.chainsFunctor`, read in cochain degrees.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits

namespace SymplecticGeometry

namespace circleBorel

open CirclePair

variable (P : CirclePair.{u}) (e : circleUniversalSpace)

/-! ### The Borel total pair as a product pair -/

/-- **The Borel total pair is a product pair**: $(E(Y), E(Y'))$ is the product
$(Y \times ES^1, Y' \times ES^1)$ of the pair $(Y, Y')$, taken as a pair of a subset, with
$ES^1$ (Tau Ceti's `TopPair.prodRight`). It is Tau Ceti's `TopPair.ofSubsetProdRightIso`, read
on `totalSubset P` through `mem_totalSubset_iff`, and is the identity on points. -/
def totalIsoProdRight :
    (TopPair.ofSubset (Set.range (forget.obj P).map)).prodRight
        (TopCat.of (ULift.{u} circleUniversalSpace)) ≅ forget.obj (total.obj P) :=
  -- The pair `forget.obj (total.obj P)` is `TopPair.ofSubset (totalSubset P)`
  -- (`forget_obj_total`), and `totalSubset P` is the preimage of `Set.range (forget.obj P).map`
  -- (`mem_totalSubset_iff`).
  TopPair.ofSubsetProdRightIso _ _ ≪≫
    TopPair.ofSubsetIso (B' := totalSubset P) (Homeomorph.refl _)
      fun x ↦ (mem_totalSubset_iff x).symm

@[simp]
theorem totalIsoProdRight_hom_fst_apply
    (x : ((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRight
      (TopCat.of (ULift.{u} circleUniversalSpace))).fst) :
    Eq (α := ((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRight
      (TopCat.of (ULift.{u} circleUniversalSpace))).fst)
      (TopPair.Hom.fst (totalIsoProdRight P).hom x) x :=
  -- The composite of the two isomorphisms is applied pointwise by definition.
  (TopPair.ofSubsetIso_hom_fst_apply (Homeomorph.refl _) _ _).trans
    (TopPair.ofSubsetProdRightIso_hom_fst_apply _ _ x)

@[simp]
theorem totalIsoProdRight_inv_fst_apply (x : (forget.obj (total.obj P)).fst) :
    Eq (α := (forget.obj (total.obj P)).fst) (TopPair.Hom.fst (totalIsoProdRight P).inv x) x :=
  -- As in `totalIsoProdRight_hom_fst_apply`.
  (TopPair.ofSubsetProdRightIso_inv_fst_apply _ _ _).trans
    (TopPair.ofSubsetIso_inv_fst_apply (Homeomorph.refl _) _ x)

/-- `totalIsoProdRight_hom_fst_apply` for `x` typed as a point of the target, such as the right
side of `totalIsoProdRight_inv_fst_apply`: with it, `simp` proves that `hom` undoes `inv` on
points. -/
@[simp]
theorem totalIsoProdRight_hom_fst_apply' (x : (forget.obj (total.obj P)).fst) :
    Eq (α := (forget.obj (total.obj P)).fst) (TopPair.Hom.fst (totalIsoProdRight P).hom x) x :=
  totalIsoProdRight_hom_fst_apply P x

/-- `totalIsoProdRight_inv_fst_apply` for `x` typed as a point of the source, such as the right
side of `totalIsoProdRight_hom_fst_apply`: with it, `simp` proves that `inv` undoes `hom` on
points. -/
@[simp]
theorem totalIsoProdRight_inv_fst_apply'
    (x : ((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRight
      (TopCat.of (ULift.{u} circleUniversalSpace))).fst) :
    Eq (α := ((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRight
      (TopCat.of (ULift.{u} circleUniversalSpace))).fst)
      (TopPair.Hom.fst (totalIsoProdRight P).inv x) x :=
  totalIsoProdRight_inv_fst_apply P x

/-! ### The section of the projection -/

/-- **The section of the projection $E(Y) \to Y$ at a point $e$ of $ES^1$**: the map of pairs
$(Y, Y') \to (E(Y), E(Y'))$, $y \mapsto (y, e)$. It is not equivariant when $Y$ is nonempty, since
`Circle` acts freely on $ES^1$. -/
def projSection : forget.obj P ⟶ forget.obj (total.obj P) :=
  -- The pair `forget.obj (total.obj P)` is `TopPair.ofSubset (totalSubset P)`
  -- (`forget_obj_total`), and `(y, e)` lies in `totalSubset P` when `y` lies in the range of
  -- `(forget.obj P).map` (`mem_totalSubset_iff`).
  TopPair.toOfSubset (B' := totalSubset P)
    (TopCat.ofHom ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (ULift.up e))))
    fun y hy ↦ (mem_totalSubset_iff (y, ULift.up e)).2 hy

@[simp]
theorem projSection_fst_apply (y : (forget.obj P).fst) :
    Eq (α := (forget.obj P).fst × ULift.{u} circleUniversalSpace)
      (TopPair.Hom.fst (projSection P e) y) (y, ULift.up e) :=
  -- `projSection` is `TopPair.toOfSubset` by definition, and the map it is built from sends `y`
  -- to `(y, e)` by definition.
  TopPair.toOfSubset_fst_apply (B' := totalSubset P) _ _ y

/-- The section $y \mapsto (y, e)$ followed by the projection $E(Y) \to Y$ is the identity of the
pair $(Y, Y')$. -/
@[reassoc (attr := simp)]
theorem projSection_comp_proj_app :
    projSection P e ≫ forget.map (proj.app P) = 𝟙 (forget.obj P) :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun y ↦ by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, projSection_fst_apply, TopPair.Hom.fst_id,
      TopCat.id_app]
    exact proj_app_fst_apply _

/-- The projection $E(Y) \to Y$ followed by the section $y \mapsto (y, e)$ sends $(y, e')$ to
$(y, e)$. -/
theorem proj_app_comp_projSection_fst_apply (x : (forget.obj (total.obj P)).fst) :
    TopPair.Hom.fst (forget.map (proj.app P) ≫ projSection P e) x =
      (((x : totalSpace P).1, ULift.up e) : totalSpace P) := by
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, proj_app_fst_apply, projSection_fst_apply]

/-! ### The contraction of the second factor -/

/-- The projection $E(Y) \to Y$ followed by the section at $e$ is the projection of the product
pair followed by its section, read on $(E(Y), E(Y'))$ through `totalIsoProdRight`. -/
private theorem proj_app_comp_projSection_eq :
    forget.map (proj.app P) ≫ projSection P e =
      ((totalIsoProdRight P).inv ≫
        ((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRightFst
            (TopCat.of (ULift.{u} circleUniversalSpace)) ≫
          (TopPair.ofSubset (Set.range (forget.obj P).map)).prodRightSection
            (TopCat.of (ULift.{u} circleUniversalSpace)) (ULift.up e))) ≫
        (totalIsoProdRight P).hom := by
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [projSection_fst_apply, proj_app_fst_apply]
  -- The right side, step by step; `rw` cannot see through the product's types here.
  exact ((congrArg (fun z ↦ ((z, ULift.up e) : totalSpace P))
    ((TopPair.prodRightFst_fst_apply (TopPair.ofSubset (Set.range (forget.obj P).map))
      (TopCat.of (ULift.{u} circleUniversalSpace)) _).trans
      (congrArg Prod.fst (totalIsoProdRight_inv_fst_apply P x)))).symm.trans
    (TopPair.prodRightSection_fst_apply (TopPair.ofSubset (Set.range (forget.obj P).map))
      (TopCat.of (ULift.{u} circleUniversalSpace)) _ _).symm).trans
    (totalIsoProdRight_hom_fst_apply P _).symm

/-- **The contraction of the Borel total pair onto the section at $e$**: the homotopy of maps of
pairs from the projection $E(Y) \to Y$ followed by the section $y \mapsto (y, e)$ to the
identity of $(E(Y), E(Y'))$, which contracts the second factor $ES^1$ to $e$ and does not move
the first. It is the homotopy `TopPair.prodRightHomotopy` of the product pair, read on
$(E(Y), E(Y'))$ through `totalIsoProdRight`. -/
def projHomotopy :
    TopPair.Homotopy (forget.map (proj.app P) ≫ projSection P e) (𝟙 (forget.obj (total.obj P))) :=
  (TopPair.Homotopy.ofEq (proj_app_comp_projSection_eq P e)).trans <|
    ((TopPair.Homotopy.refl (totalIsoProdRight P).hom).comp
      (((TopPair.ofSubset (Set.range (forget.obj P).map)).prodRightHomotopy
          (TopCat.of (ULift.{u} circleUniversalSpace)) (ULift.up e)).comp
        (TopPair.Homotopy.refl (totalIsoProdRight P).inv))).trans
      (.ofEq ((congrArg (· ≫ (totalIsoProdRight P).hom) (Category.comp_id _)).trans
        (totalIsoProdRight P).inv_hom_id))

/-- On ambient spaces, the contraction does not move the first coordinate. -/
@[simp]
theorem projHomotopy_fst_apply_fst (p : unitInterval × (forget.obj (total.obj P)).fst) :
    ((projHomotopy P e).fst p : totalSpace P).1 = (p.2 : totalSpace P).1 := by
  -- Each of the three pieces of the homotopy fixes the first coordinate.
  rw [projHomotopy, TopPair.Homotopy.trans_fst, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · rw [TopPair.Homotopy.ofEq_fst_apply]
    exact (congrArg Prod.fst (projSection_fst_apply P e _)).trans (proj_app_fst_apply _)
  · rw [TopPair.Homotopy.trans_fst, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact ((congrArg Prod.fst (totalIsoProdRight_hom_fst_apply P _)).trans
        (TopPair.prodRightHomotopy_fst_apply_fst _ _ _ _)).trans
        (congrArg Prod.fst (totalIsoProdRight_inv_fst_apply P _))
    · -- The last piece is the constant homotopy of `totalIsoProdRight` followed by its inverse.
      rw [TopPair.Homotopy.ofEq_fst_apply]
      exact (congrArg Prod.fst (totalIsoProdRight_hom_fst_apply P _)).trans
        (congrArg Prod.fst (totalIsoProdRight_inv_fst_apply P _))

/-! ### The chain homotopy equivalence -/

section Chains

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- **The projection of the Borel total pair is a chain homotopy equivalence** of relative
singular chains, from those of $(E(Y), E(Y'))$ to those of $(Y, Y')$, with inverse the chain map
of the section $y \mapsto (y, e)$: the projection after the section is the identity, and the
section after the projection is deformed into the identity by `projHomotopy P e`. -/
def projChainHomotopyEquiv :
    HomotopyEquiv ((forget.obj (total.obj P)).singularChainComplex R)
      ((forget.obj P).singularChainComplex R) :=
  TopPair.singularChainComplexHomotopyEquiv (forget.map (proj.app P)) (projSection P e)
    (projHomotopy P e)
    (.ofEq (projSection_comp_proj_app P e))
    R

@[simp]
theorem projChainHomotopyEquiv_hom :
    (projChainHomotopyEquiv P e R).hom =
      TopPair.singularChainComplexMap (forget.map (proj.app P)) R := by
  rw [projChainHomotopyEquiv, TopPair.singularChainComplexHomotopyEquiv_hom]

@[simp]
theorem projChainHomotopyEquiv_inv :
    (projChainHomotopyEquiv P e R).inv = TopPair.singularChainComplexMap (projSection P e) R := by
  rw [projChainHomotopyEquiv, TopPair.singularChainComplexHomotopyEquiv_inv]

variable [CategoryWithHomology C]

/-- **The projection $E(Y) \to Y$ induces a quasi-isomorphism** from the relative singular chains
of $(E(Y), E(Y'))$ to those of $(Y, Y')$, with coefficients in `R`: an isomorphism on their
homology in every degree. -/
theorem quasiIso_singularChainComplexMap_proj :
    QuasiIso (TopPair.singularChainComplexMap (forget.map (proj.app P)) R) := by
  rw [← projChainHomotopyEquiv_hom P (Classical.arbitrary _)]
  exact (projChainHomotopyEquiv P _ R).quasiIso_hom

/-- **The section $y \mapsto (y, e)$ of the projection induces a quasi-isomorphism** from the
relative singular chains of $(Y, Y')$ to those of $(E(Y), E(Y'))$. -/
theorem quasiIso_singularChainComplexMap_projSection :
    QuasiIso (TopPair.singularChainComplexMap (projSection P e) R) := by
  rw [← projChainHomotopyEquiv_inv]
  exact (projChainHomotopyEquiv P e R).quasiIso_inv

end Chains

end circleBorel

namespace circleChains

open CirclePair
open scoped CategoryTheory.Prod

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [CategoryWithHomology C]

/-- **The projection $E(Y) \to Y$ is a quasi-isomorphism on the chains `chainsFunctor C N`**: the
map from the chains of $(E(Y), E(Y'))$ to those of $(Y, Y')$ that the Borel projection
`circleBorel.proj` induces is an isomorphism on homology in every degree
(`circleBorel.quasiIso_singularChainComplexMap_proj`). -/
instance quasiIso_chainsFunctor_map_proj (N : ℤ) (M : C) (P : CirclePair.{u}) :
    QuasiIso ((chainsFunctor C N).map (𝟙 M ×ₘ forget.map (circleBorel.proj.app P))) := by
  have := circleBorel.quasiIso_singularChainComplexMap_proj P M
  rw [chainsFunctor_map_id_prod, TopPair.singularChainComplexFunctor_obj_map]
  infer_instance

end circleChains

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
import TauCeti.Topology.Homotopy.Contractible

/-!
# The projection of the Borel total pair is a homotopy equivalence of pairs

For a circle pair `P` with pair $(Y, Y')$, the projection
$p : (E(Y), E(Y')) \to (Y, Y')$, $(y, e') \mapsto y$ (`SymplecticGeometry.circleBorel.proj`), is a
homotopy equivalence of pairs, since $E(Y) = Y \times ES^1$ and Tau Ceti's Milnor model of $ES^1$
is contractible (`TauCeti.MilnorTotalSpace.instContractibleSpace`). For a point $e$ of $ES^1$:

* the map of pairs $s_e : (Y, Y') \to (E(Y), E(Y'))$, $y \mapsto (y, e)$
  (`SymplecticGeometry.circleBorel.projSection`), is a section of $p$
  (`SymplecticGeometry.circleBorel.projSection_comp_proj_app`);
* a contraction of $ES^1$ to $e$ (Tau Ceti's `ContinuousMap.homotopic_of_contractibleSpace`),
  applied to the second factor, is a homotopy of maps of pairs
  from $s_e \circ p$ to the identity of $(E(Y), E(Y'))$
  (`SymplecticGeometry.circleBorel.projHomotopy`), which keeps $E(Y')$ inside $E(Y')$ since it
  does not move the first factor.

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

/-! ### The section of the projection -/

/-- The map $y \mapsto (y, e)$ from $Y$ to $E(Y)$. -/
private def projSectionHom : (forget.obj P).fst ⟶ totalSpace P :=
  TopCat.ofHom ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (ULift.up e)))

private lemma mapsTo_projSectionHom :
    Set.MapsTo (projSectionHom P e) (Set.range (forget.obj P).map) (totalSubset P) :=
  fun _ hy ↦ (mem_totalSubset_iff _).2 hy

/-- **The section of the projection $E(Y) \to Y$ at a point $e$ of $ES^1$**: the map of pairs
$(Y, Y') \to (E(Y), E(Y'))$, $y \mapsto (y, e)$. It is not equivariant when $Y$ is nonempty, since
`Circle` acts freely on $ES^1$. -/
def projSection : forget.obj P ⟶ forget.obj (total.obj P) :=
  (TopPair.isoOfSubsetRange (forget.obj P)).hom ≫
    TopPair.ofSubsetMap (B' := totalSubset P) (projSectionHom P e)
      (mapsTo_projSectionHom P e)

@[simp]
theorem projSection_fst_apply (y : (forget.obj P).fst) :
    TopPair.Hom.fst (projSection P e) y = ((y, ULift.up e) : totalSpace P) :=
  -- `projSectionHom` is private to this file and is `y ↦ (y, e)` by definition.
  (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (B' := totalSubset P) (projSectionHom P e)
    (mapsTo_projSectionHom P e))) (TopPair.isoOfSubsetRange_hom_fst_apply _ y)).trans
    (TopPair.ofSubsetMap_fst_apply _ _ y)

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

/-- The contraction of $E(Y) = Y \times ES^1$ onto $Y \times \{e\}$, on the second factor: a
homotopy on $ES^1$ from the constant map at $e$ to the identity, which exists since $ES^1$ is
contractible (`ContinuousMap.homotopic_of_contractibleSpace`), taken in product with the constant
homotopy on $Y$ (`ContinuousMap.Homotopy.prodMap`). -/
private def totalSpaceContraction :
    ((ContinuousMap.id (forget.obj P).fst).prodMap
      (ContinuousMap.const (ULift.{u} circleUniversalSpace) (ULift.up e))).Homotopy
      (ContinuousMap.id _) :=
  (ContinuousMap.Homotopy.refl _).prodMap
    (ContinuousMap.homotopic_of_contractibleSpace _ (ContinuousMap.id _)).some

/-- **The contraction of the Borel total pair onto the section at $e$**: the homotopy of maps of
pairs from the projection $E(Y) \to Y$ followed by the section $y \mapsto (y, e)$ to the
identity of $(E(Y), E(Y'))$, which contracts the second factor $ES^1$ to $e$ and does not move
the first. -/
def projHomotopy :
    TopPair.Homotopy (forget.map (proj.app P) ≫ projSection P e) (𝟙 (forget.obj (total.obj P))) :=
  TopPair.Homotopy.ofHomotopyFst (A := totalSubset P)
    ((totalSpaceContraction P e).cast
      (ContinuousMap.ext fun x ↦ (proj_app_comp_projSection_fst_apply P e x).symm)
      (ContinuousMap.ext fun x ↦
        (ConcreteCategory.congr_hom (TopPair.Hom.fst_id (forget.obj (total.obj P))) x).symm))
    fun _ s ↦ (mem_totalSubset_iff _).2 ((mem_totalSubset_iff s.val).1 s.property)

/-- On ambient spaces, the contraction does not move the first coordinate. -/
@[simp]
theorem projHomotopy_fst_apply_fst (p : unitInterval × (forget.obj (total.obj P)).fst) :
    ((projHomotopy P e).fst p : totalSpace P).1 = (p.2 : totalSpace P).1 := by
  -- The contraction `totalSpaceContraction` is private to this file and fixes the first factor
  -- by definition.
  have h : (projHomotopy P e).fst p = totalSpaceContraction P e p :=
    (TopPair.Homotopy.ofHomotopyFst_fst_apply _ _ p).trans
      (ContinuousMap.Homotopy.cast_apply _ _ _ p)
  exact (congrArg (fun x : totalSpace P ↦ x.1) h).trans rfl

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
    (by
      -- The constant homotopy, transported along the identity `s ≫ p = 𝟙`.
      rw [projSection_comp_proj_app]
      exact .refl _)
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
theorem quasiIso_chainsFunctor_map_proj (N : ℤ) (M : C) (P : CirclePair.{u}) :
    QuasiIso ((chainsFunctor C N).map (𝟙 M ×ₘ forget.map (circleBorel.proj.app P))) := by
  have := circleBorel.quasiIso_singularChainComplexMap_proj P M
  rw [chainsFunctor_map_id_prod, TopPair.singularChainComplexFunctor_obj_map]
  infer_instance

end circleChains

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.QuasiIso
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Universal
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Homology
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Extension
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The homology of a saturated circle MF-set is equivariant homology

Let `Y : CircleMFSet.{0}` be saturated, `X` a space with a continuous action of `Circle` and `R`
a commutative ring. The homology of the equivariant chains `Y.chains X R` is the singular homology
of the Borel construction $B(X) = (X \times ES^1)/S^1$
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel`), and hence the cohomology of the
equivariant chains `(circleChains R).obj (CirclePair.ofSpace X)` of the circle pair $(X, \emptyset)$
in cochain degree $-(n+1)$ (`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso`).

The first isomorphism is the map on homology of `CircleMFSet.chainsToSingular τ hτ X R`, to the
singular homology of $(X \times E)/S^1$ with $E$ = `Y.space`, which is an isomorphism since the
chain map is a homotopy equivalence
(`SymplecticGeometry.CircleMFSet.IsSaturated.chainsToSingularHomotopyEquiv`), followed by the
comparison `circleBorel.universalChainsHomologyIso` of the two Borel constructions, which applies
since `E` is contractible. The second follows it by Tau Ceti's identification
`TopPair.singularHomologyIsoOfIsEmpty` of the homology of $B(X)$ with that of the pair
$(B(X), B(\emptyset))$ and by the inverse of `circleChains.homologyIso`.

Neither depends on the choices made: the map on homology of `chainsToSingular τ hτ X R` is the
same for every ordered triangulation `τ` of `Y.base`
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyMap_chainsToSingular_eq`), and its inverse
is the map on homology of the inverse of `CircleMFSet.simplicialChainsIso` followed by the map of
chains of any `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `Y.space` as
map of spaces (`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_inv`). Both
isomorphisms are natural in continuous equivariant maps of `X`
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_hom_naturality`,
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso_hom_naturality`).

The pattern is that of `SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular`, for MF-sets.
This is the library's form of [Pardon2016, Lemma 8.7.10]. Its saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` is not Pardon's, since the library's cells are wider
than his PL manifolds with cells and its circle cells differ from his: see the entries *Cells of
MF-sets are wider than Pardon's PL manifolds with cells* and *Circle cells of $S^1$-MF-sets are
trivial circle bundles* of `ERRATA.md`.

## Main results

* `SymplecticGeometry.CircleMFSet.IsSaturated.homologyMap_chainsToSingular_eq`: the map on homology
  of `chainsToSingular τ hτ X R` does not depend on `τ`.
* `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel`: the isomorphism
  $H_n(\mathcal Y(X); R) \cong H_n(B(X); R)$, with `homologyIsoBorel_hom`, `homologyIsoBorel_inv`
  and `homologyIsoBorel_hom_naturality`.
* `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso`: the isomorphism with the cohomology of
  `(circleChains R).obj (CirclePair.ofSpace X)` in degree $-(n+1)$, with `homologyIso_hom`,
  `homologyIso_inv` and `homologyIso_hom_naturality`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, Lemma 8.7.10
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

open SymplecticGeometry.CirclePair SymplecticGeometry.circleBorel

variable {Y : CircleMFSet.{0}} (hY : Y.IsSaturated)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (R : Type) [CommRing R]

include hY

variable {X R}

/-- **The map on homology of `chainsToSingular` does not depend on the triangulation.** For a
saturated circle MF-set `Y` and ordered triangulations `τ` and `τ'` of `Y.base`, the maps on
homology of `CircleMFSet.chainsToSingular τ hτ X R` and `CircleMFSet.chainsToSingular τ' hτ' X R`
agree: both are inverse to the map on homology of the pushforward along a morphism
`simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity as map of spaces. -/
theorem IsSaturated.homologyMap_chainsToSingular_eq (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
    (τ' : Y.base.Triangulation) (hτ' : τ'.IsOrdered) (n : ℕ) :
    HomologicalComplex.homologyMap (chainsToSingular τ hτ X R) n =
      HomologicalComplex.homologyMap (chainsToSingular τ' hτ' X R) n := by
  obtain ⟨F, hF⟩ := hY.exists_simplicial_hom_spaceMap_eq_id
  have h := ((hY.chainsPushforwardHomotopyEquiv τ hτ X R F hF).toHomologyIso n).inv_hom_id
  have h' := ((hY.chainsPushforwardHomotopyEquiv τ' hτ' X R F hF).toHomologyIso n).hom_inv_id
  simp only [HomotopyEquiv.toHomologyIso_hom, HomotopyEquiv.toHomologyIso_inv,
    chainsPushforwardHomotopyEquiv_hom, chainsPushforwardHomotopyEquiv_inv] at h h'
  rw [← Category.comp_id (HomologicalComplex.homologyMap (chainsToSingular τ hτ X R) n), ← h',
    reassoc_of% h]

/-! ### The isomorphism with the homology of the Borel construction -/

variable (X R) in
/-- **The homology of a saturated circle MF-set is the homology of the Borel construction.** For
a saturated circle MF-set `Y`, a space `X` with a continuous action of `Circle`, a commutative
ring `R` and `n : ℕ`, the isomorphism from the homology in degree `n` of the equivariant chains
`Y.chains X R` to the singular homology with coefficients in `R`, as the homology of
`singularChains R`, of the Borel construction
$B(X) = (X \times ES^1)/S^1$ of the circle pair $(X, \emptyset)$: the map on homology of
`CircleMFSet.chainsToSingular τ hτ X R` for an ordered triangulation `τ` of `Y.base`, followed
by `circleBorel.universalChainsHomologyIso` with `E = Y.space`. It does not depend on `τ`
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_hom`), and its inverse is the map
on homology of the pushforward along any `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the
identity as map of spaces (`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_inv`).

This is the library's form of [Pardon2016, Lemma 8.7.10], for the saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` of this library, which is not Pardon's: see the
entries *Cells of MF-sets are wider than Pardon's PL manifolds with cells* and *Circle cells of
$S^1$-MF-sets are trivial circle bundles* of `ERRATA.md`. -/
def IsSaturated.homologyIsoBorel (n : ℕ) :
    (Y.chains X R).homology n ≅
      ((singularChains R).obj (baseSpace (ofSpace (TopCat.of X)))).homology n :=
  have := hY.contractibleSpace
  (hY.chainsToSingularHomotopyEquiv hY.hasCollaredCells.exists_triangulation_isOrdered.choose
      hY.hasCollaredCells.exists_triangulation_isOrdered.choose_spec X R).toHomologyIso n ≪≫
    universalChainsHomologyIso X Y.space n Y.hasPrincipalOrbitBundle R

/-- **`homologyIsoBorel` does not depend on the triangulation.** For every ordered triangulation
`τ` of `Y.base`, the isomorphism
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel` is the map on homology of
`CircleMFSet.chainsToSingular τ hτ X R` followed by `circleBorel.universalChainsHomologyIso`. -/
theorem IsSaturated.homologyIsoBorel_hom (τ : Y.base.Triangulation) (hτ : τ.IsOrdered) (n : ℕ) :
    haveI := hY.contractibleSpace
    (hY.homologyIsoBorel X R n).hom =
      HomologicalComplex.homologyMap (chainsToSingular τ hτ X R) n ≫
        (universalChainsHomologyIso X Y.space n Y.hasPrincipalOrbitBundle R).hom := by
  rw [homologyIsoBorel, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    chainsToSingularHomotopyEquiv_hom, hY.homologyMap_chainsToSingular_eq _ _ τ hτ n]

/-- **`homologyIsoBorel` does not depend on the morphism from the simplicial circle MF-set.** For
every `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `Y.space` as map of
spaces, the inverse of `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel` is the
inverse of `circleBorel.universalChainsHomologyIso` followed by the map on homology of the inverse
of `CircleMFSet.simplicialChainsIso` and the map of chains of `F`. Only morphisms with the
identity as map of spaces are claimed here. -/
theorem IsSaturated.homologyIsoBorel_inv (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) (n : ℕ) :
    haveI := hY.contractibleSpace
    (hY.homologyIsoBorel X R n).inv =
      (universalChainsHomologyIso X Y.space n Y.hasPrincipalOrbitBundle R).inv ≫
        HomologicalComplex.homologyMap
          ((simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F)
          n := by
  obtain ⟨τ, hτ⟩ := hY.hasCollaredCells.exists_triangulation_isOrdered
  have h := ((hY.chainsPushforwardHomotopyEquiv τ hτ X R F hF).toHomologyIso n).inv_hom_id
  simp only [HomotopyEquiv.toHomologyIso_hom, HomotopyEquiv.toHomologyIso_inv,
    chainsPushforwardHomotopyEquiv_hom, chainsPushforwardHomotopyEquiv_inv] at h
  rw [← cancel_epi (hY.homologyIsoBorel X R n).hom, Iso.hom_inv_id, hY.homologyIsoBorel_hom τ hτ,
    Category.assoc, Iso.hom_inv_id_assoc, h]

variable {X' : Type} [TopologicalSpace X'] [MulAction Circle X'] [ContinuousSMul Circle X']

/-- **Naturality of `homologyIsoBorel` in the space.** For a continuous equivariant map
`f : X → X'`, the isomorphisms
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel` of `X` and `X'` commute with the
map on homology of the map of equivariant chains induced by `f` and the map on the homology of
singular chains of the map of Borel constructions `circleBorel.baseSpaceMap` induced by `f`. -/
@[reassoc]
theorem IsSaturated.homologyIsoBorel_hom_naturality (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    HomologicalComplex.homologyMap (MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf)) n ≫
        (hY.homologyIsoBorel X' R n).hom =
      (hY.homologyIsoBorel X R n).hom ≫
        HomologicalComplex.homologyMap
          ((singularChains R).map (baseSpaceMap (ofSpaceHom (TopCat.ofHom f) hf))) n := by
  have := hY.contractibleSpace
  obtain ⟨τ, hτ⟩ := hY.hasCollaredCells.exists_triangulation_isOrdered
  rw [hY.homologyIsoBorel_hom τ hτ, hY.homologyIsoBorel_hom τ hτ, Category.assoc,
    ← universalChainsHomologyIso_hom_naturality, ← HomologicalComplex.homologyMap_comp_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, chainsMap_comp_chainsToSingular]

/-! ### The isomorphism with the equivariant chains of the circle pair `(X, ∅)` -/

variable (X R) in
/-- **The homology of a saturated circle MF-set is equivariant homology.** For a saturated circle
MF-set `Y`, a space `X` with a continuous action of `Circle`, a commutative ring `R` and `n : ℕ`,
the isomorphism from the homology in degree `n` of the equivariant chains `Y.chains X R` to the
cohomology in cochain degree $-(n+1)$ of the equivariant chains
`(circleChains R).obj (CirclePair.ofSpace X)` of the circle pair $(X, \emptyset)$:
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel`, followed by the identification
`TopPair.singularHomologyIsoOfIsEmpty` of the homology of $B(X)$ with the relative homology of
the pair $(B(X), \emptyset)$ and by the inverse of `circleChains.homologyIso`. Like
`homologyIsoBorel`, it does not depend on the ordered triangulation of `Y.base`: it is
`homologyIsoBorel` followed by isomorphisms that involve no triangulation
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso_hom`), and `homologyIsoBorel` is the same
for every ordered triangulation (`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_hom`);
and its inverse ends with the map
on homology of the pushforward along any `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the
identity of `Y.space` as map of spaces
(`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso_inv`);
independence of `F` is claimed only among such morphisms.

This is the library's form of [Pardon2016, Lemma 8.7.10], for the saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` of this library, which is not Pardon's: see the
entries *Cells of MF-sets are wider than Pardon's PL manifolds with cells* and *Circle cells of
$S^1$-MF-sets are trivial circle bundles* of `ERRATA.md`. -/
def IsSaturated.homologyIso (n : ℕ) :
    (Y.chains X R).homology n ≅
      ((circleChains R).obj (ofSpace (TopCat.of X))).homology (-((n : ℤ) + 1)) :=
  hY.homologyIsoBorel X R n ≪≫
    (circleBorel.base.obj (ofSpace (TopCat.of X))).singularHomologyIsoOfIsEmpty
      (ModuleCat.of R R) n ≪≫
    eqToIso (TopPair.singularHomologyFunctor_obj (circleBorel.base.obj (ofSpace (TopCat.of X)))
      (ModuleCat.of R R) n).symm ≪≫
    ((circleChains.homologyIso R n).app (ofSpace (TopCat.of X))).symm

/-- `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso` is
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel`, followed by
`TopPair.singularHomologyIsoOfIsEmpty` for the Borel pair of $(X, \emptyset)$, the identification
of its relative homology with the value of `TopPair.singularHomologyFunctor`
(`TopPair.singularHomologyFunctor_obj`), and the inverse of `circleChains.homologyIso`. -/
theorem IsSaturated.homologyIso_hom (n : ℕ) :
    (hY.homologyIso X R n).hom =
      (hY.homologyIsoBorel X R n).hom ≫
        ((circleBorel.base.obj (ofSpace (TopCat.of X))).singularHomologyIsoOfIsEmpty
          (ModuleCat.of R R) n).hom ≫
          eqToHom (TopPair.singularHomologyFunctor_obj
            (circleBorel.base.obj (ofSpace (TopCat.of X))) (ModuleCat.of R R) n).symm ≫
            (circleChains.homologyIso R n).inv.app (ofSpace (TopCat.of X)) :=
  -- `(rfl)` rather than `simp only [Iso.trans_hom]`: the target of `homologyIsoBorel`, the
  -- homology of `singularChains R`, is the source of `TopPair.singularHomologyIsoOfIsEmpty`, a
  -- value of `AlgebraicTopology.singularHomologyFunctor`, only after unfolding that functor, so the
  -- composite is not type-correct at the transparency at which `simp` and `rw` check rewrites.
  (rfl)

/-- **`homologyIso` does not depend on the morphism from the simplicial circle MF-set.** For
every `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `Y.space` as map of
spaces, the inverse of `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso` is
`circleChains.homologyIso`, followed by the inverses of the identifications of
`TopPair.singularHomologyFunctor` with relative homology and of the relative homology of
$(B(X), \emptyset)$ with that of $B(X)$, the inverse of
`circleBorel.universalChainsHomologyIso`, and the map on homology of the inverse of
`CircleMFSet.simplicialChainsIso` followed by the map of chains of `F`. Only morphisms with the
identity as map of spaces are claimed here. -/
theorem IsSaturated.homologyIso_inv (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) (n : ℕ) :
    haveI := hY.contractibleSpace
    (hY.homologyIso X R n).inv =
      (circleChains.homologyIso R n).hom.app (ofSpace (TopCat.of X)) ≫
        eqToHom (TopPair.singularHomologyFunctor_obj
          (circleBorel.base.obj (ofSpace (TopCat.of X))) (ModuleCat.of R R) n) ≫
        ((circleBorel.base.obj (ofSpace (TopCat.of X))).singularHomologyIsoOfIsEmpty
          (ModuleCat.of R R) n).inv ≫
        (universalChainsHomologyIso X Y.space n Y.hasPrincipalOrbitBundle R).inv ≫
        HomologicalComplex.homologyMap
          ((simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F)
          n :=
  -- The inverse of the composite `homologyIso` is the composite of the inverses by definition;
  -- the last of them is rewritten by `homologyIsoBorel_inv`.
  congrArg (fun φ ↦ (circleChains.homologyIso R n).hom.app (ofSpace (TopCat.of X)) ≫
    eqToHom (TopPair.singularHomologyFunctor_obj
      (circleBorel.base.obj (ofSpace (TopCat.of X))) (ModuleCat.of R R) n) ≫
    ((circleBorel.base.obj (ofSpace (TopCat.of X))).singularHomologyIsoOfIsEmpty
      (ModuleCat.of R R) n).inv ≫ φ) (hY.homologyIsoBorel_inv F hF n)

/-- **Naturality of `homologyIso` in the space.** For a continuous equivariant map `f : X → X'`,
the isomorphisms `SymplecticGeometry.CircleMFSet.IsSaturated.homologyIso` of `X` and `X'` commute
with the map on homology of the map of equivariant chains induced by `f` and the map on
cohomology of the map of `circleChains R` induced by the morphism of circle pairs
`CirclePair.ofSpaceHom f`. -/
@[reassoc]
theorem IsSaturated.homologyIso_hom_naturality (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    HomologicalComplex.homologyMap (MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf)) n ≫
        (hY.homologyIso X' R n).hom =
      (hY.homologyIso X R n).hom ≫
        HomologicalComplex.homologyMap ((circleChains R).map (ofSpaceHom (TopCat.ofHom f) hf))
          (-((n : ℤ) + 1)) := by
  rw [homologyIso_hom, homologyIso_hom, hY.homologyIsoBorel_hom_naturality_assoc, Category.assoc]
  congr 1
  -- One rebracketing by a term, at the seam named at `homologyIso_hom` between the homology of
  -- `singularChains R` and the source of `TopPair.singularHomologyIsoOfIsEmpty`.
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  simp only [Category.assoc]
  -- The quotient maps to relative homology commute with the maps of Borel constructions
  -- (`TopPair.singularHomologyπ_naturality`), and `circleChains.homologyIso` is natural.
  have hπ := TopPair.singularHomologyπ_naturality
    (circleBorel.base.map (ofSpaceHom (TopCat.ofHom f) hf)) (ModuleCat.of R R) n
  rw [base_map_fst] at hπ
  have hH := (circleChains.homologyIso R n).inv.naturality (ofSpaceHom (TopCat.ofHom f) hf)
  simp only [Functor.comp_map, TopPair.singularHomologyFunctor_map,
    HomologicalComplex.homologyFunctor_map, Category.assoc] at hH
  rw [← hH, TopPair.singularHomologyIsoOfIsEmpty_hom, TopPair.singularHomologyIsoOfIsEmpty_hom]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- `hπ` is about the map of `SSet.homologyMap`, which is that on the homology of
  -- `singularChains R` in the goal only after unfolding, so it closes the goal by `exact`.
  exact (Category.assoc _ _ _).symm.trans ((hπ =≫ _).trans (Category.assoc _ _ _))

end SymplecticGeometry.CircleMFSet

end

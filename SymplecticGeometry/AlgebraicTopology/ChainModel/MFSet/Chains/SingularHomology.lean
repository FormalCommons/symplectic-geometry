/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.Functor.QuasiIso
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Homotopy
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.QuasiIso
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FromSimplicial

/-!
# The homology of a saturated MF-set is singular homology

For a saturated MF-set `Y` and a commutative ring `R`, the homology of the chains `Y.chains X R`
is the singular homology of the space `X` with coefficients in `R`, naturally in `X`
(`SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular`).

The isomorphism is induced by the pushforward `SymplecticGeometry.MFSet.chainsPushforward` along
a morphism `f : MFSet.simplicial ⟶ Y`, which exists
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), after the identification
`SymplecticGeometry.MFSet.simplicialChainsNatIso` of the chains of the standard simplicial MF-set
with the singular chains. That pushforward is a quasi-isomorphism
(`SymplecticGeometry.MFSet.IsSaturated.quasiIso_chainsPushforward`), and two such pushforwards
are chain homotopic (`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`),
so they induce the same map on homology
(`SymplecticGeometry.MFSet.IsSaturated.homologyMap_chainsPushforward_eq`): the isomorphism does
not depend on the choice of `f`
(`SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular_inv_app`).

For a pair of spaces `P`, the homology of the relative chains `Y.relChains P R` is likewise the
relative singular homology of `P` (`SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular`),
naturally in maps of pairs. The pushforward of relative chains along `f` is a quasi-isomorphism
(`SymplecticGeometry.MFSet.IsSaturated.quasiIso_relChainsPushforward`) by the five lemma for
relative chains, `SymplecticGeometry.MFSet.quasiIso_relChainsPushforward`, which rests on
Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃`. Two such pushforwards are chain
homotopic (`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_relChainsPushforward`), so this
isomorphism does not depend on the choice of `f` either
(`SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular_inv_app`).

This is the library's form of [Pardon2016, Lemma 8.7.7]. Its saturation
`SymplecticGeometry.MFSet.IsSaturated` is not comparable with Pardon's, since the library's cells
are wider than his PL manifolds with cells: see the entry *Cells of MF-sets are wider than
Pardon's PL manifolds with cells* of `ERRATA.md`.

## Main results

* `SymplecticGeometry.MFSet.chainsHomologyNatTrans`: the map from singular homology to the
  homology of the chains of `Y` induced by a morphism `simplicial ⟶ Y`, natural in the space.
* `SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular`: for `Y` saturated, the natural
  isomorphism between the homology of the chains of `Y` and singular homology.
* `SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular_inv_app`: its inverse at `X` is
  induced by the pushforward along any morphism `simplicial ⟶ Y`.
* `SymplecticGeometry.MFSet.IsSaturated.quasiIso_relChainsPushforward`: for `Y` saturated, the
  pushforward of relative chains along a morphism `simplicial ⟶ Y` is a quasi-isomorphism.
* `SymplecticGeometry.MFSet.relChainsHomologyNatTrans`: the map from relative singular homology to
  the homology of the relative chains of `Y` induced by a morphism `simplicial ⟶ Y`, natural in
  the pair.
* `SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular`: for `Y` saturated, the natural
  isomorphism between the homology of the relative chains of `Y` and relative singular homology.
* `SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular_inv_app`: its inverse at a pair is
  induced by the pushforward of relative chains along any morphism `simplicial ⟶ Y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, Lemma 8.7.7
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace MFSet

universe u

variable {Y : MFSet.{u}} (R : Type u) [CommRing R]

/-- For a morphism `f : MFSet.simplicial ⟶ Y`, the map from the singular chains of a space to the
chains of `Y` given by `SymplecticGeometry.MFSet.chainsPushforward` along `f` after the
identification `SymplecticGeometry.MFSet.simplicialChainsNatIso` of the singular chains with the
chains of the standard simplicial MF-set, as a natural transformation of functors of the space. -/
def singularToChainsNatTrans (f : simplicial.{u} ⟶ Y) :
    singularChains R ⟶ chainsFunctor.{u, u, u} Y R :=
  (simplicialChainsNatIso R).inv ≫ chainsPushforwardNatTrans R f

/-- The component at `X` of `SymplecticGeometry.MFSet.singularToChainsNatTrans`. -/
@[simp]
theorem singularToChainsNatTrans_app (f : simplicial.{u} ⟶ Y) (X : TopCat.{u}) :
    (singularToChainsNatTrans R f).app X =
      (simplicialChainsIso X R).inv ≫ chainsPushforward X R f := by
  simp [singularToChainsNatTrans]

/-- For a morphism `f : MFSet.simplicial ⟶ Y`, the map in degree `n` from singular homology to the
homology of the chains of `Y` induced by `SymplecticGeometry.MFSet.singularToChainsNatTrans`,
natural in the space. -/
def chainsHomologyNatTrans (f : simplicial.{u} ⟶ Y) (n : ℕ) :
    singularChains R ⋙ HomologicalComplex.homologyFunctor _ _ n ⟶
      chainsFunctor.{u, u, u} Y R ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  Functor.whiskerRight (singularToChainsNatTrans R f) _

/-- The component at `X` of `SymplecticGeometry.MFSet.chainsHomologyNatTrans` is the map on
homology of the pushforward along `f`, after the identification of the singular chains with the
chains of the standard simplicial MF-set. -/
@[simp]
theorem chainsHomologyNatTrans_app (f : simplicial.{u} ⟶ Y) (n : ℕ) (X : TopCat.{u}) :
    (chainsHomologyNatTrans R f n).app X =
      HomologicalComplex.homologyMap ((simplicialChainsIso X R).inv ≫ chainsPushforward X R f)
        n := by
  simp [chainsHomologyNatTrans]

variable {R}

/-- For a saturated MF-set `Y`, the maps on homology induced by the pushforwards of chains along
two morphisms `f g : simplicial ⟶ Y` agree, since the pushforwards are chain homotopic. -/
theorem IsSaturated.homologyMap_chainsPushforward_eq (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) (X : TopCat.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (chainsPushforward X R f) n =
      HomologicalComplex.homologyMap (chainsPushforward X R g) n :=
  (hY.nonempty_homotopy_chainsPushforward X R f g).some.homologyMap_eq n

/-- For a saturated MF-set `Y`, the natural transformation
`SymplecticGeometry.MFSet.chainsHomologyNatTrans` does not depend on the morphism
`simplicial ⟶ Y`. -/
theorem IsSaturated.chainsHomologyNatTrans_eq (hY : Y.IsSaturated) (f g : simplicial.{u} ⟶ Y)
    (n : ℕ) : chainsHomologyNatTrans R f n = chainsHomologyNatTrans R g n := by
  ext X : 2
  simp only [chainsHomologyNatTrans_app, HomologicalComplex.homologyMap_comp,
    hY.homologyMap_chainsPushforward_eq f g]

/-- For a saturated MF-set `Y`, the natural transformation
`SymplecticGeometry.MFSet.chainsHomologyNatTrans` is an isomorphism, since the pushforward from
the chains of the standard simplicial MF-set is a quasi-isomorphism. -/
theorem IsSaturated.isIso_chainsHomologyNatTrans (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (n : ℕ) : IsIso (chainsHomologyNatTrans R f n) := by
  have : ∀ X : TopCat.{u}, IsIso ((chainsHomologyNatTrans R f n).app X) := fun X => by
    have := hY.quasiIso_chainsPushforward f X R
    rw [chainsHomologyNatTrans_app, HomologicalComplex.homologyMap_comp]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable (R) in
/-- **The homology of a saturated MF-set is singular homology.** For a saturated MF-set `Y`, a
commutative ring `R` and `n : ℕ`, the isomorphism, natural in the space `X`, between the
homology in degree `n` of the chains `Y.chains X R` and the singular homology of `X` in degree
`n` with coefficients in `R`. Its inverse is induced by the pushforward of chains along a
morphism `simplicial ⟶ Y`, and does not depend on that morphism
(`SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular_inv_app`).

This is the library's form of [Pardon2016, Lemma 8.7.7], for the saturation
`SymplecticGeometry.MFSet.IsSaturated` of this library, which is not comparable with Pardon's:
see the entry *Cells of MF-sets are wider than Pardon's PL manifolds with cells* of
`ERRATA.md`. -/
def IsSaturated.homologyIsoSingular (hY : Y.IsSaturated) (n : ℕ) :
    chainsFunctor.{u, u, u} Y R ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      singularChains R ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  have := hY.isIso_chainsHomologyNatTrans (R := R) hY.nonempty_simplicial_hom.some n
  (asIso (chainsHomologyNatTrans R hY.nonempty_simplicial_hom.some n)).symm

/-- **The isomorphism `homologyIsoSingular` does not depend on the choice of a morphism.** For a
saturated MF-set `Y` and every morphism `f : simplicial ⟶ Y`, the inverse of
`SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular` is
`SymplecticGeometry.MFSet.chainsHomologyNatTrans` of `f`. -/
theorem IsSaturated.homologyIsoSingular_inv (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (n : ℕ) : (hY.homologyIsoSingular R n).inv = chainsHomologyNatTrans R f n := by
  rw [homologyIsoSingular, Iso.symm_inv, asIso_hom]
  exact hY.chainsHomologyNatTrans_eq _ f n

/-- For a saturated MF-set `Y` and every morphism `f : simplicial ⟶ Y`, the component at `X` of
the inverse of `SymplecticGeometry.MFSet.IsSaturated.homologyIsoSingular` is the map on homology
of the pushforward of chains along `f`, after the identification of the singular chains with the
chains of the standard simplicial MF-set. -/
theorem IsSaturated.homologyIsoSingular_inv_app (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (n : ℕ) (X : TopCat.{u}) :
    (hY.homologyIsoSingular R n).inv.app X =
      HomologicalComplex.homologyMap ((simplicialChainsIso X R).inv ≫ chainsPushforward X R f)
        n := by
  rw [hY.homologyIsoSingular_inv f, chainsHomologyNatTrans_app]

/-- **Naturality of `homologyIsoSingular` in the space**: for a continuous map `g : X ⟶ X'`, the
isomorphism commutes with the maps on homology induced by `g` on the chains of `Y` and on the
singular chains. -/
@[reassoc]
theorem IsSaturated.homologyIsoSingular_hom_naturality (hY : Y.IsSaturated) (n : ℕ)
    {X X' : TopCat.{u}} (g : X ⟶ X') :
    HomologicalComplex.homologyMap (chainsMap R g.hom) n ≫ (hY.homologyIsoSingular R n).hom.app X' =
      (hY.homologyIsoSingular R n).hom.app X ≫
        HomologicalComplex.homologyMap ((singularChains R).map g) n :=
  (hY.homologyIsoSingular R n).hom.naturality g

/-! ### Relative homology of pairs -/

section Relative

variable (R) in
/-- **The pushforward of relative chains from the standard simplicial MF-set into a saturated one
is a quasi-isomorphism.** For a saturated MF-set `Y`, a morphism `f : simplicial ⟶ Y` and a pair
`P`, the map `SymplecticGeometry.MFSet.relChainsPushforward P R f` induces isomorphisms on
homology, by the five lemma `SymplecticGeometry.MFSet.quasiIso_relChainsPushforward`, since the
pushforwards of the chains on both spaces of `P` are quasi-isomorphisms
(`SymplecticGeometry.MFSet.IsSaturated.quasiIso_chainsPushforward`). -/
theorem IsSaturated.quasiIso_relChainsPushforward (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (P : TopPair.{u}) : QuasiIso (relChainsPushforward P R f) :=
  have := hY.quasiIso_chainsPushforward f P.fst R
  have := hY.quasiIso_chainsPushforward f P.snd R
  MFSet.quasiIso_relChainsPushforward P R f

variable (R)

/-- For a morphism `f : MFSet.simplicial ⟶ Y`, the map from the relative singular chains of a
pair to the relative chains of `Y` given by `SymplecticGeometry.MFSet.relChainsPushforward` along
`f` after the identification `SymplecticGeometry.MFSet.simplicialRelChainsNatIso` of the relative
singular chains with the relative chains of the standard simplicial MF-set, as a natural
transformation of functors of the pair. -/
def singularToRelChainsNatTrans (f : simplicial.{u} ⟶ Y) :
    (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⟶
      Y.relChainsFunctor R :=
  (simplicialRelChainsNatIso R).inv ≫ relChainsPushforwardNatTrans R f

/-- The component at a pair `P` of `SymplecticGeometry.MFSet.singularToRelChainsNatTrans`. -/
@[simp]
theorem singularToRelChainsNatTrans_app (f : simplicial.{u} ⟶ Y) (P : TopPair.{u}) :
    (singularToRelChainsNatTrans R f).app P =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj P (ModuleCat.of R R)) ≫
        (simplicialRelChainsIso R P).inv ≫ relChainsPushforward P R f := by
  rw [singularToRelChainsNatTrans, NatTrans.comp_app, simplicialRelChainsNatIso_inv_app,
    relChainsPushforwardNatTrans_app]
  -- `rw [Category.assoc]` fails: the middle object is `(simplicial.relChainsFunctor R).obj P` on
  -- the left and `simplicial.relChains P R` on the right, which agree only after unfolding
  -- `relChainsFunctor`, beyond the transparency at which `rw` matches.
  exact Category.assoc _ _ _

/-- For a morphism `f : MFSet.simplicial ⟶ Y`, the map in degree `n` from relative singular
homology to the homology of the relative chains of `Y` induced by
`SymplecticGeometry.MFSet.singularToRelChainsNatTrans`, natural in the pair. -/
def relChainsHomologyNatTrans (f : simplicial.{u} ⟶ Y) (n : ℕ) :
    (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
        HomologicalComplex.homologyFunctor _ _ n ⟶
      Y.relChainsFunctor R ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  Functor.whiskerRight (singularToRelChainsNatTrans R f) _

/-- The component at a pair `P` of `SymplecticGeometry.MFSet.relChainsHomologyNatTrans` is the
map on homology of the pushforward of relative chains along `f`, after the identification of the
relative singular chains with the relative chains of the standard simplicial MF-set. -/
@[simp]
theorem relChainsHomologyNatTrans_app (f : simplicial.{u} ⟶ Y) (n : ℕ) (P : TopPair.{u}) :
    (relChainsHomologyNatTrans R f n).app P =
      HomologicalComplex.homologyMap
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj P (ModuleCat.of R R)) ≫
          (simplicialRelChainsIso R P).inv ≫ relChainsPushforward P R f) n := by
  rw [relChainsHomologyNatTrans, Functor.whiskerRight_app, singularToRelChainsNatTrans_app]
  -- As above, the target of the map is `(Y.relChainsFunctor R).obj P` on the left and
  -- `Y.relChains P R` on the right, so `rw [HomologicalComplex.homologyFunctor_map]` fails.
  exact HomologicalComplex.homologyFunctor_map _ _ _ _

variable {R}

/-- For a saturated MF-set `Y` and a pair `P`, the maps on homology induced by the pushforwards
of relative chains along two morphisms `f g : simplicial ⟶ Y` agree, since the pushforwards are
chain homotopic. -/
theorem IsSaturated.homologyMap_relChainsPushforward_eq (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) (P : TopPair.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (relChainsPushforward P R f) n =
      HomologicalComplex.homologyMap (relChainsPushforward P R g) n :=
  (hY.nonempty_homotopy_relChainsPushforward R f g P).some.homologyMap_eq n

/-- For a saturated MF-set `Y`, the natural transformation
`SymplecticGeometry.MFSet.relChainsHomologyNatTrans` does not depend on the morphism
`simplicial ⟶ Y`. -/
theorem IsSaturated.relChainsHomologyNatTrans_eq (hY : Y.IsSaturated) (f g : simplicial.{u} ⟶ Y)
    (n : ℕ) : relChainsHomologyNatTrans R f n = relChainsHomologyNatTrans R g n := by
  ext P : 2
  rw [relChainsHomologyNatTrans_app, relChainsHomologyNatTrans_app,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    hY.homologyMap_relChainsPushforward_eq f g]

/-- For a saturated MF-set `Y`, the natural transformation
`SymplecticGeometry.MFSet.relChainsHomologyNatTrans` is an isomorphism, since the pushforward of
relative chains from the standard simplicial MF-set is a quasi-isomorphism. -/
theorem IsSaturated.isIso_relChainsHomologyNatTrans (hY : Y.IsSaturated)
    (f : simplicial.{u} ⟶ Y) (n : ℕ) : IsIso (relChainsHomologyNatTrans R f n) := by
  refine (NatTrans.isIso_whiskerRight_homologyFunctor_iff _ n).2 fun P => ?_
  have : QuasiIso ((relChainsPushforwardNatTrans R f).app P) :=
    hY.quasiIso_relChainsPushforward R f P
  rw [singularToRelChainsNatTrans, NatTrans.comp_app]
  infer_instance

variable (R) in
/-- **The relative homology of a saturated MF-set is relative singular homology.** For a
saturated MF-set `Y`, a commutative ring `R` and `n : ℕ`, the isomorphism, natural in the pair
`P`, between the homology in degree `n` of the relative chains `Y.relChains P R` and the relative
singular homology of `P` in degree `n` with coefficients in `R`. Its inverse is induced by the
pushforward of relative chains along a morphism `simplicial ⟶ Y`, and does not depend on that
morphism (`SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular_inv_app`).

This is the library's form of the relative version of [Pardon2016, Lemma 8.7.7], for the
saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not comparable with
Pardon's: see the entry *Cells of MF-sets are wider than Pardon's PL manifolds with cells* of
`ERRATA.md`. -/
def IsSaturated.relHomologyIsoSingular (hY : Y.IsSaturated) (n : ℕ) :
    Y.relChainsFunctor R ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
        HomologicalComplex.homologyFunctor _ _ n :=
  have := hY.isIso_relChainsHomologyNatTrans (R := R) hY.nonempty_simplicial_hom.some n
  (asIso (relChainsHomologyNatTrans R hY.nonempty_simplicial_hom.some n)).symm

/-- **The isomorphism `relHomologyIsoSingular` does not depend on the choice of a morphism.** For
a saturated MF-set `Y` and every morphism `f : simplicial ⟶ Y`, the inverse of
`SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular` is
`SymplecticGeometry.MFSet.relChainsHomologyNatTrans` of `f`. -/
theorem IsSaturated.relHomologyIsoSingular_inv (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (n : ℕ) : (hY.relHomologyIsoSingular R n).inv = relChainsHomologyNatTrans R f n := by
  rw [relHomologyIsoSingular, Iso.symm_inv, asIso_hom]
  exact hY.relChainsHomologyNatTrans_eq _ f n

/-- For a saturated MF-set `Y` and every morphism `f : simplicial ⟶ Y`, the component at a pair
`P` of the inverse of `SymplecticGeometry.MFSet.IsSaturated.relHomologyIsoSingular` is the map on
homology of the pushforward of relative chains along `f`, after the identification of the
relative singular chains with the relative chains of the standard simplicial MF-set. -/
theorem IsSaturated.relHomologyIsoSingular_inv_app (hY : Y.IsSaturated) (f : simplicial.{u} ⟶ Y)
    (n : ℕ) (P : TopPair.{u}) :
    (hY.relHomologyIsoSingular R n).inv.app P =
      HomologicalComplex.homologyMap
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj P (ModuleCat.of R R)) ≫
          (simplicialRelChainsIso R P).inv ≫ relChainsPushforward P R f) n := by
  rw [hY.relHomologyIsoSingular_inv f, relChainsHomologyNatTrans_app]

/-- **Naturality of `relHomologyIsoSingular` in the pair**: for a map of pairs `φ : P ⟶ P'`, the
isomorphism commutes with the maps on homology induced by `φ` on the relative chains of `Y` and on
the relative singular chains. -/
theorem IsSaturated.relHomologyIsoSingular_hom_naturality (hY : Y.IsSaturated) (n : ℕ)
    {P P' : TopPair.{u}} (φ : P ⟶ P') :
    HomologicalComplex.homologyMap (Y.relChainsMap R φ) n ≫
        (hY.relHomologyIsoSingular R n).hom.app P' =
      (hY.relHomologyIsoSingular R n).hom.app P ≫
        HomologicalComplex.homologyMap
          (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map φ)
          n :=
  (hY.relHomologyIsoSingular R n).hom.naturality φ

/-- `MFSet.IsSaturated.relHomologyIsoSingular_hom_naturality` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem IsSaturated.relHomologyIsoSingular_hom_naturality_assoc (hY : Y.IsSaturated) (n : ℕ)
    {P P' : TopPair.{u}} (φ : P ⟶ P') {Z : ModuleCat.{u} R} (h : _ ⟶ Z) :
    HomologicalComplex.homologyMap (Y.relChainsMap R φ) n ≫
        (hY.relHomologyIsoSingular R n).hom.app P' ≫ h =
      (hY.relHomologyIsoSingular R n).hom.app P ≫
        HomologicalComplex.homologyMap
          (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map φ)
          n ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (hY.relHomologyIsoSingular_hom_naturality n φ) h).trans (Category.assoc _ _ _)

end Relative

end MFSet

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Homotopy
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.QuasiIso
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FromSimplicial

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

end MFSet

end SymplecticGeometry

end

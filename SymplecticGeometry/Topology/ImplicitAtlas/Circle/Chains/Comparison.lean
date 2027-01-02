/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.RelativePushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.QuasiIso
import SymplecticGeometry.Topology.VectorBundle.EulerClass
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# The comparison map from the cone of the Borel projection to the chains of the orbit pair

For a circle pair `P` with pair $(Y, Y')$ and a commutative ring `R`, this file defines a morphism
of cochain complexes, natural in `P`,

`SymplecticGeometry.circleChains.thomComparison R`: `circleChains R ⟶ circleChains.baseChains R`,

from the cone of $\pi_* : C_\bullet(E(Y), E(Y')) \to C_\bullet(B(Y), B(Y'))$ (`circleChains R`,
chain degree $m$ read in cochain degree $1 - m$) to the relative singular chains of the Borel pair
$(B(Y), B(Y'))$ placed so that $C_j(B(Y), B(Y'); R)$ sits in cochain degree $-(j+1)$
(`circleChains.baseChains R`). In that degree the cone is
$C_{j+1}(E(Y), E(Y')) \oplus C_{j+2}(B(Y), B(Y'))$ and holds the equivariant chains $C^{S^1}_j$, so
the map sends equivariant chain degree $j$ to chain degree $j$ of the orbit pair.

The map is built from the Borel line bundle $L_Y$ (`Circle/LineBundle/`) and its Thom cocycle
$\tau$ (`SymplecticGeometry.circleBorel.thomCocycle`), read as an absolute cochain of the total
space (`SymplecticGeometry.circleBorel.thomCochain`). Capping relative chains of the pair
$(L_Y, L_Y|_{B(Y')})$ with it and pushing forward along the projection
(`TopPair.absolutePushforwardCapChainMap`) gives `circleChains.thomCapMap`,
$x \mapsto (-1)^{2j} p_*(x ⌢ \tau) = p_*(x ⌢ \tau)$ from degree $j + 2$ to degree $j$: the sign
$(-1)^{n j}$ of Tau Ceti's `TopPair.pushforwardCapChainMap` is $1$ here, since $\tau$ has the even
degree `finrank ℝ (ULift ℂ) = 2`. Then, by `CochainComplex.mappingCone.desc`:

* on the chains of the orbit pair, the map is the zero section $s$ followed by this cap
  (`circleChains.thomComparisonInr`), $y \mapsto p_*(s_* y ⌢ \tau)$, which on the relative chain
  of a singular chain of $B(Y)$ is `thomCapMap` after $s_*$
  (`circleChains.thomComparisonInr_f_chainsFunctorπ_f_extendXIso_inv`);
* on the chains of the total pair, it is the chain homotopy of the fibrewise homotopy
  `circleBorel.sphereBundleHomotopy` from $s \circ \pi$ to the inclusion of $E(Y)$ as the unit
  circle bundle, followed by the cap (`circleChains.thomComparisonHomotopy`, extended to cochain
  complexes indexed by `ℤ` by Mathlib's `Homotopy.extend` and read as a cochain of degree $-1$
  by `CochainComplex.HomComplex.Cochain.ofHomotopy`).

The equation that `desc` asks for holds because capping with $\tau$ vanishes on chains of the
circle bundle (`circleBorel.chainComplexMap_sphereBundleIncl_comp_thomCochain`): the unit circle
bundle lies in the complement of the zero section, on which the relative cocycle $\tau$ vanishes.
The signs of the cone are Mathlib's (`CochainComplex.mappingCone.desc_f`).

The map is natural in equivariant maps of circle pairs (`circleChains.thomComparisonApp_naturality`)
since the Thom cocycle is natural on the nose (`circleBorel.cyclesMap_thomCocycle`), the cap is
natural (`TopPair.absolutePushforwardCapChainMap_naturality`), and so are the zero section and the
chain homotopies of the fibrewise homotopies
(`circleBorel.sphereBundleHomotopy_singularChainComplexMap_hom_comm`).

## Main definitions

* `SymplecticGeometry.circleBorel.thomCochain`: the Thom cocycle as an absolute cochain of $L_Y$.
* `SymplecticGeometry.circleChains.thomCapMap`: capping with it and pushing forward to the base.
* `SymplecticGeometry.circleChains.baseChains`: the target functor.
* `SymplecticGeometry.circleChains.thomComparison`: the comparison map, as a natural
  transformation.

## Main results

* `SymplecticGeometry.circleChains.thomCapMap_eq_pushforwardCapChainMap_thomPair`: when the
  subspace of `P` is empty, `thomCapMap` is the map into the Thom pair
  (`circleBorel.lineBundlePairToThomPair`), then Tau Ceti's `TopPair.pushforwardCapChainMap` for
  the relative Thom cocycle, then the quotient map to relative chains of the Borel pair. It follows
  from `TopPair.absolutePushforwardCapChainMap_chainComplexMap_comp_singularChainComplexπ`.
* `circleChains.homologyMap_map_lineBundleZeroSection_comp_thomCapMap_comp_extendHomologyIso_hom`:
  on homology, the map of `thomComparisonInr`, the zero section followed by `thomCapMap`, is the
  cap product `TopPair.absoluteSingularCap` with the Euler class `TauCeti.eulerClass` of the Thom
  cocycle, with sign `+1`. By the naturality of `TopPair.absolutePushforwardCapChainMap` along the
  zero section $s$ and $p \circ s = \mathrm{id}$, it is capping with $s^* \tau$, which
  `TopPair.homologyMap_absolutePushforwardCapChainMap_comp_extendHomologyIso_hom` computes on
  homology; the class of $s^* \tau$ is the Euler class by `TauCeti.eulerClass_def`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom isomorphism, as capping with the Thom class; the Euler
  class, as the Thom class restricted to the zero section).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Limits Module TauCeti HomologicalComplex
open scoped CategoryTheory.Prod

namespace SymplecticGeometry

namespace circleBorel

variable (R : Type u) [CommRing R]

/-- **The Thom cocycle as an absolute cochain.** The cochain of degree `finrank ℝ (ULift ℂ)`, that
is `2`, of the total space of the Borel line bundle of `P` with coefficients in `R`: the image of
the relative cocycle `thomCocycle R P` of the Thom pair under the quotient map from absolute to
relative chains. So it vanishes on chains of the complement of the zero section, such as those of
the unit circle bundle (`chainComplexMap_sphereBundleIncl_comp_thomCochain`). -/
def thomCochain (P : CirclePair.{u}) :
    ((TopCat.toSSet.obj (lineBundlePair.obj P).fst).chainComplex (ModuleCat.of R R)).X
      (finrank ℝ (ULift.{u} ℂ)) ⟶ ModuleCat.of R R :=
  ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplexπ (ModuleCat.of R R)).f _ ≫
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
      (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P)

theorem thomCochain_def (P : CirclePair.{u}) :
    thomCochain R P =
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplexπ (ModuleCat.of R R)).f _ ≫
        ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P) :=
  (rfl)

/-- **The Thom cochain on the zero section.** The pull-back of `thomCochain R P` along the zero
section of the Borel line bundle, a cochain of `(base.obj P).fst`, is the image of the Thom cocycle
under the cochain map of Tau Ceti's `zeroSectionHom`. The right side keeps `zeroSectionHom`, a map
from `TopCat.of` of the orbit space, because it is the form that `TauCeti.eulerClass_homologyπ`
takes in the proof of
`homologyMap_map_lineBundleZeroSection_comp_thomCapMap_comp_extendHomologyIso_hom`; the zero
section as a map from `(base.obj P).fst` is the left side's `lineBundleZeroSection.app P`, equal to
`zeroSectionHom` by `lineBundleZeroSection_app_fst`. -/
theorem chainComplexMap_lineBundleZeroSection_comp_thomCochain (P : CirclePair.{u}) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleZeroSection.app P)))
        (ModuleCat.of R R)).f _ ≫ thomCochain R P =
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplexShortComplex
          (ModuleCat.of R R) R (ModuleCat.of R R)).f ≫
        TopCat.singularCochainComplexMap
          (zeroSectionHom (ULift.{u} ℂ) (lineBundle P))).f _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P)) := by
  rw [← lineBundleZeroSection_app_fst P]
  -- Both sides now precompose the Thom cocycle with the chain map of the zero section. They differ
  -- in writing the total space of the bundle as `(lineBundlePair.obj P).fst` or as the ambient
  -- space of the Thom pair, which agree by definition (`lineBundlePair_obj`), and in writing the
  -- base as `(base.obj P).fst` or as `TopCat.of` of the orbit space, equal by `base_obj_fst`.
  rfl

/-- The cochain `thomCochain R P` is a cocycle. -/
theorem d_comp_thomCochain (P : CirclePair.{u}) :
    ((TopCat.toSSet.obj (lineBundlePair.obj P).fst).chainComplex (ModuleCat.of R R)).d
      (finrank ℝ (ULift.{u} ℂ) + 1) (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R P = 0 :=
  d_comp_f_comp_eq_zero _ (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P))

/-- **The Thom cochain vanishes on the circle bundle**: chains of $E(Y)$, pushed into the Borel
line bundle by the inclusion of the unit circle bundle, pair to zero with `thomCochain R P`, since
the circle bundle lies in the complement of the zero section. -/
theorem chainComplexMap_sphereBundleIncl_comp_thomCochain (P : CirclePair.{u}) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (sphereBundleIncl.app P)))
      (ModuleCat.of R R)).f (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R P = 0 := by
  -- The inclusion of the circle bundle factors through the complement of the zero section.
  have h := HomologicalComplex.congr_hom
    (TopPair.chainComplexMap_comp_singularChainComplexπ_of_fac (ModuleCat.of R R)
      (thomPair (ULift.{u} ℂ) (lineBundle P)) _ (sphereBundleComplIncl P)
      (sphereBundleComplIncl_comp_map P)) (finrank ℝ (ULift.{u} ℂ))
  rw [HomologicalComplex.comp_f, zero_f] at h
  rw [sphereBundleIncl_app_fst, thomCochain]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)

variable {R} in
/-- **Naturality of the Thom cochain**: for an equivariant map of circle pairs `f : P ⟶ Q`, the
pull-back of `thomCochain R Q` along the map of Borel line bundles is `thomCochain R P`. -/
@[reassoc (attr := simp)]
theorem chainComplexMap_lineBundlePair_map_comp_thomCochain {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundlePair.map f)))
      (ModuleCat.of R R)).f (finrank ℝ (ULift.{u} ℂ)) ≫ thomCochain R Q = thomCochain R P := by
  have h := HomologicalComplex.congr_hom
    (TopPair.singularChainComplexπ_pair_naturality (thomPairMap f) (ModuleCat.of R R))
    (finrank ℝ (ULift.{u} ℂ))
  have h' := singularCochainComplexMap_f_iCycles_thomCocycle R f
  rw [TopPair.singularCochainComplexMap_f_apply] at h'
  rw [lineBundlePair_map_fst, thomCochain, thomCochain]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (((HomologicalComplex.comp_f _ _ _).symm.trans h).trans
      (HomologicalComplex.comp_f _ _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h'))

end circleBorel

namespace circleChains

open circleBorel CirclePair

variable (R : Type u) [CommRing R]

/-- **Capping with the Thom cochain**: the chain map from the relative singular chains of the pair
$(L_Y, L_Y|_{B(Y')})$ of the Borel line bundle to those of the Borel pair $(B(Y), B(Y'))$, placed
`finrank ℝ (ULift ℂ) = 2` degrees higher, which sends `x` to `p_*(x ⌢ thomCochain R P)` for the
projection `p` (`TopPair.absolutePushforwardCapChainMap`, whose sign `(-1)^(2 j)` is `1`). The
complexes are written as values of `TopPair.singularChainComplexFunctor`, as in
`circleChains.chainsFunctor`. -/
def thomCapMap (P : CirclePair.{u}) :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (lineBundlePair.obj P) ⟶
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ))) :=
  eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
    TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
      (thomCochain R P) (d_comp_thomCochain R P) ≫
    extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _

theorem thomCapMap_def (P : CirclePair.{u}) :
    thomCapMap R P = eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
      TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
        (thomCochain R P) (d_comp_thomCochain R P) ≫
      extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ :=
  (rfl)

/-- **`thomCapMap` through the Thom pair**, when the subspace $Y'$ of `P` is empty: the identity of
$L_Y$, as a map of pairs from $(L_Y, \emptyset)$ to the Thom pair $(L_Y, L_Y \setminus 0)$
(`circleBorel.lineBundlePairToThomPair`), followed by Tau Ceti's `TopPair.pushforwardCapChainMap`
of the Thom pair along the projection for the relative cocycle `thomCocycle R P`, and by the
quotient map from the absolute chains of $B(Y)$ to the relative chains of $(B(Y), B(Y'))$. -/
theorem thomCapMap_eq_pushforwardCapChainMap_thomPair (P : CirclePair.{u})
    [IsEmpty (CirclePair.forget.obj P).snd] :
    thomCapMap R P = eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
      TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R) ≫
      (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
        (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of R R) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
        (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P)) ≫
      extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ ≫
      extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ := by
  have h := TopPair.absolutePushforwardCapChainMap_chainComplexMap_comp_singularChainComplexπ
    (ModuleCat.of R R) _ (lineBundlePairToThomPair P) (lineBundleProj.app P)
    (thomPairProj (ULift.{u} ℂ) (lineBundle P))
    (by rw [lineBundlePairToThomPair_fst, lineBundleProj_app_fst]; exact Category.id_comp _)
    (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
      (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
    (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P))
  -- The two cochains agree, since on total spaces the map into the Thom pair is the identity,
  -- and the proofs that they are cocycles are irrelevant.
  have h' : TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
      (thomCochain R P) (d_comp_thomCochain R P) =
        TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R) ≫
        (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
          (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of R R) _
          (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
            (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
          (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P)) ≫
        extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ := by
    convert h using 2
    exact ((congrArg (fun g ↦ g.f _ ≫ _)
      (chainComplexMap_lineBundlePairToThomPair_fst P (ModuleCat.of R R))).trans
      ((Category.id_comp _).trans (thomCochain_def R P).symm)).symm
  -- The composites differ only in how their intermediate objects are written, so they are
  -- reassociated by terms rather than by `rw`.
  rw [thomCapMap_def]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) h').trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- **`thomCapMap` through the Thom pair, on the absolute chains**, when the subspace $Y'$ of `P`
is empty: `thomCapMap_eq_pushforwardCapChainMap_thomPair` with its first `eqToHom` moved to the
left side, so that `thomCapMap`, read on the singular chains of $L_Y$, is the identity of $L_Y$
into the Thom pair, then Tau Ceti's `TopPair.pushforwardCapChainMap` for `thomCocycle R P`, then
the quotient map to the relative chains of $(B(Y), B(Y'))$. -/
theorem eqToHom_comp_thomCapMap (P : CirclePair.{u}) [IsEmpty (CirclePair.forget.obj P).snd] :
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P =
      TopPair.singularChainComplexMap (lineBundlePairToThomPair P) (ModuleCat.of R R) ≫
        (thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
          (Y := (base.obj P).fst) (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of R R) _
          (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
            (ModuleCat.of R R) R (ModuleCat.of R R)).iCycles _ (thomCocycle R P))
          (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle R P)) ≫
        extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ ≫
        extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ := by
  rw [thomCapMap_eq_pushforwardCapChainMap_thomPair, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- **The chains of the orbit pair, shifted against the cone.** The relative singular chains of the
Borel pair $(B(Y), B(Y'))$ with coefficients in `R`, with chain degree $j$ read in cochain degree
$-(j+1)$: extended first along `ComplexShape.embeddingDownAdd 2` (`2 = finrank ℝ (ULift ℂ)`)
and then along `ComplexShape.embeddingUpIntLE 1`, as `circleChains.chainsFunctor` places the
complexes of the cone `circleChains R`. -/
-- Exposed so that its values are definitionally extensions of relative singular chains, the target
-- of `thomCapMap` extended: the statements of `baseChains_map` and `thomComparisonInr` typecheck
-- only then.
@[expose]
def baseChains : CirclePair.{u} ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
    (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ))).extendFunctor _ ⋙
      (ComplexShape.embeddingUpIntLE 1).extendFunctor _

theorem baseChains_obj (P : CirclePair.{u}) :
    (baseChains R).obj P = ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).obj (base.obj P)).extend
        (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ)))).extend
          (ComplexShape.embeddingUpIntLE 1) :=
  (rfl)

theorem baseChains_map {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (baseChains R).map f = extendMap (extendMap (((TopPair.singularChainComplexFunctor
      (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (base.map f)) _) _ :=
  (rfl)

/-- **The comparison map on the chains of the orbit pair**: the zero section of the Borel line
bundle followed by capping with the Thom cochain (`thomCapMap`), `y ↦ p_*(s_* y ⌢ thomCochain R P)`,
from $C_{j+2}(B(Y), B(Y'))$ in cochain degree $-(j+1)$ to $C_j(B(Y), B(Y'))$. -/
def thomComparisonInr (P : CirclePair.{u}) :
    (chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P) ⟶
      (baseChains R).obj P :=
  extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P) _

theorem thomComparisonInr_def (P : CirclePair.{u}) :
    thomComparisonInr R P = extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P) _ :=
  (rfl)

/-- **`thomComparisonInr` on the image of a singular chain**: for a singular chain `x` of degree
`j + 2` of $B(Y)$, read in cochain degree `p` through `chainsFunctorπ`, the comparison map sends it
to the image of its relative chain under the zero section followed by `thomCapMap R P` (with the
identification `TopPair.singularChainComplexFunctor_obj_obj` of the two forms of the relative
chains), read in the same cochain degree. -/
theorem thomComparisonInr_f_chainsFunctorπ_f_extendXIso_inv (P : CirclePair.{u}) (j : ℕ) {p : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE 1).f (j + 2) = p)
    (x : ((TauCeti.singularChains R).obj (base.obj P).fst).X (j + 2)) :
    (thomComparisonInr R P).f p ((chainsFunctorπ R 1 (base.obj P)).f p
      ((((TauCeti.singularChains R).obj (base.obj P).fst).extendXIso _ hq).inv x)) =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) hq).inv
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P).f
          (j + 2)
          ((TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R)).f
            (j + 2) (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f (j + 2) x))) := by
  rw [thomComparisonInr_def, extendMap_f _ _ hq]
  -- `erw`: the composite starts at the extended relative chains written through
  -- `TopPair.singularChainComplexFunctor`, while its argument lies in `(chainsFunctor R 1).obj _`;
  -- the two agree only after unfolding `chainsFunctor`, so `rw` finds no match.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  rw [extendXIso_hom_chainsFunctorπ_f_extendXIso_inv, TopPair.singularChainComplexFunctor_obj_map]
  congr 1
  -- The source of `TopPair.singularChainComplexFunctorπ` is the singular chains of the ambient
  -- space, where `x` lies, only up to unfolding `singularChains`, so
  -- `rw [ConcreteCategory.comp_apply]` does not match at `x`; the two uses of that lemma below
  -- are checked up to the unfolding.
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  rw [TopPair.singularChainComplexFunctorπ_f]
  simp only [comp_f, eqToHom_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ConcreteCategory.comp_apply _ _ _

/-- **The homotopy behind the comparison map**: the chain homotopy of the fibrewise homotopy
`circleBorel.sphereBundleHomotopy P`, from the Borel projection followed by the zero section to
the inclusion of the unit circle bundle, followed by capping with the Thom cochain (`thomCapMap`).
It is a homotopy of chain maps from the relative chains of $(E(Y), E(Y'))$, and the second chain
map is zero (`sphereBundleIncl_comp_thomCapMap_eq_zero`). -/
def thomComparisonHomotopy (P : CirclePair.{u}) :
    Homotopy ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
          (ModuleCat.of R R)) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
      ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (sphereBundleIncl.app P) (ModuleCat.of R R)) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P) :=
  (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _))).compRight
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)

theorem thomComparisonHomotopy_def (P : CirclePair.{u}) :
    thomComparisonHomotopy R P =
      (((sphereBundleHomotopy P).singularChainComplexMap (ModuleCat.of R R)).compLeft
          (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _))).compRight
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P) :=
  (rfl)

/-- The Borel projection followed by the comparison map on the chains of the orbit pair is the
extension of the first chain map of `thomComparisonHomotopy`. -/
theorem borelChainMap_app_comp_thomComparisonInr (P : CirclePair.{u}) :
    (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ≫ thomComparisonInr R P =
      extendMap ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (circleBorel.app P ≫ lineBundleZeroSection.app P)
          (ModuleCat.of R R)) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P)
        (ComplexShape.embeddingUpIntLE 1) := by
  rw [borelChainMap_app, chainsFunctor_map_id_prod, thomComparisonInr]
  refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · _) ?_)
  rw [← Category.assoc, ← Functor.map_comp, TopPair.singularChainComplexFunctor_obj_map]
  simp only [Category.assoc]

/-- The second chain map of `thomComparisonHomotopy` vanishes: capping with the Thom cochain is
zero on chains of the unit circle bundle (`chainComplexMap_sphereBundleIncl_comp_thomCochain`). -/
theorem sphereBundleIncl_comp_thomCapMap_eq_zero (P : CirclePair.{u}) :
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.singularChainComplexMap (sphereBundleIncl.app P) (ModuleCat.of R R)) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P = 0 := by
  rw [thomCapMap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
    ← Category.assoc (TopPair.singularChainComplexMap _ _),
    TopPair.singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero _ _ _ _ _ _
      (chainComplexMap_sphereBundleIncl_comp_thomCochain R P), zero_comp, comp_zero]

variable {R} in
/-- **Naturality of `thomCapMap`** in equivariant maps of circle pairs `f : P ⟶ Q`: it commutes
with the chain maps of the map of Borel line bundle pairs and of the map of Borel pairs. -/
@[reassoc]
theorem thomCapMap_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (lineBundlePair.map f) ≫ thomCapMap R Q =
      thomCapMap R P ≫ extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (base.map f)) _ := by
  have h := TopPair.absolutePushforwardCapChainMap_naturality (lineBundleProj.app Q)
    (ModuleCat.of R R) _ (lineBundlePair.map f) (lineBundleProj.app P) (base.map f)
    (lineBundleProj.naturality f) (thomCochain R Q) (d_comp_thomCochain R Q)
  simp only [chainComplexMap_lineBundlePair_map_comp_thomCochain] at h
  rw [thomCapMap, thomCapMap, TopPair.singularChainComplexFunctor_obj_map,
    TopPair.singularChainComplexFunctor_obj_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← extendMap_comp, reassoc_of% h]

variable {R} in
/-- **Naturality of `thomComparisonInr`** in equivariant maps of circle pairs. -/
@[reassoc]
theorem thomComparisonInr_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f) ≫
        thomComparisonInr R Q =
      thomComparisonInr R P ≫ (baseChains R).map f := by
  rw [chainsFunctor_map_id_prod, thomComparisonInr, thomComparisonInr, baseChains_map]
  refine (extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · _) ?_).trans (extendMap_comp _ _ _))
  rw [← Category.assoc, ← Functor.map_comp, lineBundleZeroSection.naturality, Functor.map_comp,
    Category.assoc, thomCapMap_naturality, Category.assoc]

/-- **The comparison map at a circle pair**: the morphism out of the cone of the Borel projection
given by `CochainComplex.mappingCone.desc` from the cochain of degree `-1` of the extended
homotopy `thomComparisonHomotopy R P` and the chain map `thomComparisonInr R P`. Its source is
written as `(circleChains R).obj P`, so that it composes with maps typed by `circleChains R`. -/
def thomComparisonApp (P : CirclePair.{u}) : (circleChains R).obj P ⟶ (baseChains R).obj P :=
  CochainComplex.mappingCone.desc ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))
    (CochainComplex.HomComplex.Cochain.ofHomotopy
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)))
    (thomComparisonInr R P) (by
      refine (CochainComplex.HomComplex.δ_ofHomotopy _).trans ?_
      rw [sphereBundleIncl_comp_thomCapMap_eq_zero, extendMap_zero]
      exact (congrArg (_ - ·)
        (CochainComplex.HomComplex.Cochain.ofHom_zero _ _)).trans <| (sub_zero _).trans
        (congrArg _ (borelChainMap_app_comp_thomComparisonInr R P).symm))

/-- On the chains of the total pair, from cochain degree `p + 1` to `p`, the comparison map
`thomComparisonApp R P` is the component of the extended homotopy `thomComparisonHomotopy R P`. -/
@[reassoc]
theorem inl_v_thomComparisonApp_f (P : CirclePair.{u}) (p : ℤ) :
    (inl R P).v (p + 1) p (add_neg_cancel_right p 1) ≫ (thomComparisonApp R P).f p =
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom (p + 1) p := by
  rw [inl_v, thomComparisonApp]
  -- `inl_v_desc_f` writes the composite through the cone, which is `(circleChains R).obj P` only
  -- by definition, so `rw` cannot use it.
  refine (CochainComplex.mappingCone.inl_v_desc_f _ _ _ _ _ _ _).trans ?_
  simp only [CochainComplex.HomComplex.Cochain.ofHomotopy, CochainComplex.HomComplex.Cochain.mk_v]

/-- On the chains of the orbit pair, the comparison map `thomComparisonApp R P` is
`thomComparisonInr R P`. -/
@[reassoc]
theorem inr_thomComparisonApp (P : CirclePair.{u}) :
    inr R P ≫ thomComparisonApp R P = thomComparisonInr R P := by
  rw [inr_def, thomComparisonApp]
  -- As for `inl_v_thomComparisonApp_f`, `inr_desc` writes the target of `inr` as the cone.
  exact CochainComplex.mappingCone.inr_desc _ _ _ _

variable {R} in
/-- **Naturality of `thomComparisonHomotopy`**: in each pair of degrees, it commutes with the chain
maps that an equivariant map of circle pairs induces on the relative chains of the total pairs and
on those of the Borel pairs. -/
@[reassoc]
theorem thomComparisonHomotopy_hom_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) (i j : ℕ) :
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (CirclePair.forget.map (total.map f))).f i ≫ (thomComparisonHomotopy R Q).hom i j =
      (thomComparisonHomotopy R P).hom i j ≫
        (extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)) _).f j := by
  rw [thomComparisonHomotopy, thomComparisonHomotopy, Homotopy.compRight_hom,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, Homotopy.compLeft_hom]
  have h₁ := TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom (C := ModuleCat.{u} R)
    (CirclePair.forget.map (total.map f)) (ModuleCat.of R R)
  have h₂ : TopPair.singularChainComplexMap (lineBundlePair.map f) (ModuleCat.of R R) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R Q =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm ≫ thomCapMap R P) ≫
        extendMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)) _ := by
    rw [Category.assoc, ← thomCapMap_naturality, TopPair.singularChainComplexFunctor_obj_map]
    simp
  rw [← Category.assoc, ← HomologicalComplex.comp_f_assoc, h₁, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, Category.assoc,
    sphereBundleHomotopy_singularChainComplexMap_hom_comm_assoc, ← HomologicalComplex.comp_f, h₂,
    HomologicalComplex.comp_f, Category.assoc]

variable {R} in
/-- **Naturality of the comparison map** in equivariant maps of circle pairs. -/
@[reassoc]
theorem thomComparisonApp_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f ≫ thomComparisonApp R Q =
      thomComparisonApp R P ≫ (baseChains R).map f := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ext_from (p + 1) p rfl ?_ ?_
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, inl_v_naturality_assoc,
      inl_v_thomComparisonApp_f, inl_v_thomComparisonApp_f_assoc, chainsFunctor_map_id_prod,
      baseChains_map]
    exact Homotopy.extend_hom_comm _ _ _ _ _ (thomComparisonHomotopy_hom_naturality f) _ _
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, inr_naturality_assoc,
      inr_thomComparisonApp, inr_thomComparisonApp_assoc, thomComparisonInr_naturality]

/-- **The comparison map from the cone of the Borel projection to the chains of the orbit pair**,
natural in the circle pair: at `P` with pair $(Y, Y')$, the morphism `thomComparisonApp R P` from
`(circleChains R).obj P` to the relative singular chains of $(B(Y), B(Y'))$ with chain degree $j$ in
cochain degree $-(j+1)$. On the chains of the orbit pair it is `y ↦ p_*(s_* y ⌢ τ)` for the zero
section `s`, the projection `p` and the Thom cocycle `τ` of the Borel line bundle; on the chains
of the total pair it is the chain homotopy from `s ∘ π` to the inclusion of the circle bundle,
followed by `p_*(· ⌢ τ)`. -/
def thomComparison : circleChains R ⟶ baseChains R where
  app := thomComparisonApp R
  naturality _ _ f := thomComparisonApp_naturality f

-- The `simp` normal form of the comparison map at a pair is `(thomComparison R).app P`, the form
-- in which later files state their results: `inr_thomComparison_app` and
-- `inl_v_thomComparison_app_f_assoc` below are `@[simp]`, and their twins about
-- `thomComparisonApp`, which the proofs above use, are not.
theorem thomComparison_app (P : CirclePair.{u}) :
    (thomComparison R).app P = thomComparisonApp R P :=
  (rfl)

/-- On the chains of the orbit pair, the comparison map is `thomComparisonInr`. -/
@[reassoc (attr := simp)]
theorem inr_thomComparison_app (P : CirclePair.{u}) :
    inr R P ≫ (thomComparison R).app P = thomComparisonInr R P := by
  rw [thomComparison_app, inr_thomComparisonApp]

-- Only the `_assoc` form is `@[simp]`: the type of the right-hand side agrees with the type of
-- the equation only after unfolding definitions, not reducibly, so rewriting with this form
-- leaves a goal `a = a` that simp does not close.
/-- On the chains of the total pair, from cochain degree `p + 1` to `p`, the comparison map is the
component of the extended homotopy `thomComparisonHomotopy R P`. -/
@[reassoc]
theorem inl_v_thomComparison_app_f (P : CirclePair.{u}) (p : ℤ) :
    (inl R P).v (p + 1) p (add_neg_cancel_right p 1) ≫ ((thomComparison R).app P).f p =
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom (p + 1) p := by
  rw [thomComparison_app, inl_v_thomComparisonApp_f]

attribute [simp] inl_v_thomComparison_app_f_assoc

/-- Pointwise form of `inl_v_thomComparison_app_f`, for any cochain degrees `p` and `q` with
`p + -1 = q`: the comparison map sends the image under `inl R P` of a chain `x` of the total pair
to the image of `x` under the component of the extended homotopy `thomComparisonHomotopy R P`. -/
theorem inl_v_thomComparison_app_f_apply (P : CirclePair.{u}) {p q : ℤ} (hpq : p + -1 = q)
    (x : ((chainsFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R, forget.obj (total.obj P))).X p) :
    ((thomComparison R).app P).f q ((inl R P).v p q hpq x) =
      ((thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom p q x := by
  obtain rfl : p = q + 1 := by omega
  exact ConcreteCategory.congr_hom (inl_v_thomComparison_app_f R P q) x

open MonoidalCategory in
/-- **The zero section followed by `thomCapMap` is the cap product with the Euler class.** For a
circle pair `P` with pair $(Y, Y')$, the chain map $y \mapsto p_*(s_* y ⌢ \tau)$ of
`thomComparisonInr`, for the zero section $s$, the projection $p$ and the Thom cochain $\tau$ of
the Borel line bundle $L_Y$, induces on homology, from degree `m = 2 + j` to degree `j` (read
through `extendHomologyIso`), the cap product `TopPair.absoluteSingularCap` with the Euler class
`TauCeti.eulerClass` of the class of `circleBorel.thomCocycle R P`, an element of
$H^2(B(Y); R)$ written as the class `lineBundleEulerClass R P` of `(base.obj P).fst`, as a
map $H_m(B(Y), B(Y'); R) \to H_j(B(Y), B(Y'); R)$. The sign is `+1`: the sign `(-1)^(2 j)` of
`TopPair.absolutePushforwardCapChainMap` is `1`. The homology of the relative chains written as a
value of `TopPair.singularChainComplexFunctor` is identified with singular homology by `eqToHom`
on both sides. -/
theorem homologyMap_map_lineBundleZeroSection_comp_thomCapMap_comp_extendHomologyIso_hom
    (P : CirclePair.{u}) (j m : ℕ) (h : finrank ℝ (ULift.{u} ℂ) + j = m) :
    homologyMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P) m ≫
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extendHomologyIso
          (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{u} ℂ)))
          ((ComplexShape.embeddingDownAdd_f _ j).trans (by omega))).hom =
    homologyMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) m ≫
      (base.obj P).absoluteSingularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        (finrank ℝ (ULift.{u} ℂ)) j m h
        (lineBundleEulerClass R P) ≫
      homologyMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) j := by
  have hs : lineBundleZeroSection.app P ≫ lineBundleProj.app P = 𝟙 _ ≫ 𝟙 _ := by
    rw [Category.comp_id, ← NatTrans.comp_app, lineBundleZeroSection_comp_lineBundleProj,
      NatTrans.id_app]
  -- Capping with the Thom cochain after the zero section is capping with its pull-back.
  have hnat := TopPair.absolutePushforwardCapChainMap_naturality (lineBundleProj.app P)
    (ModuleCat.of R R) _ (lineBundleZeroSection.app P) (𝟙 _) (𝟙 _) hs
    (thomCochain R P) (d_comp_thomCochain R P)
  rw [TopPair.singularChainComplexMap_id, extendMap_id, Category.comp_id] at hnat
  -- The pull-back of the Thom cochain along the zero section, as a cocycle of the base.
  let ψ : ((base.obj P).fst.singularCochainComplex (ModuleCat.of R R) R
      (ModuleCat.of R R)).cycles (finrank ℝ (ULift.{u} ℂ)) :=
    cyclesMap (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplexShortComplex
        (ModuleCat.of R R) R (ModuleCat.of R R)).f ≫
    TopCat.singularCochainComplexMap
      (zeroSectionHom (ULift.{u} ℂ) (lineBundle P)))
    (finrank ℝ (ULift.{u} ℂ)) (thomCocycle R P)
  have hψ : ((base.obj P).fst.singularCochainComplex (ModuleCat.of R R) R
      (ModuleCat.of R R)).iCycles _ ψ = (SSet.chainComplexMap (TopCat.toSSet.map
        (TopPair.Hom.fst (lineBundleZeroSection.app P))) (ModuleCat.of R R)).f _ ≫
        thomCochain R P := by
    rw [chainComplexMap_lineBundleZeroSection_comp_thomCochain]
    exact ConcreteCategory.congr_hom (cyclesMap_i _ _) (thomCocycle R P)
  have hcap : ∀ (φ₁ φ₂ : ((TopCat.toSSet.obj (base.obj P).fst).chainComplex
      (ModuleCat.of R R)).X (finrank ℝ (ULift.{u} ℂ)) ⟶ ModuleCat.of R R)
      h₁ h₂, φ₁ = φ₂ →
      TopPair.absolutePushforwardCapChainMap (𝟙 _) (ModuleCat.of R R) _ φ₁ h₁ =
        TopPair.absolutePushforwardCapChainMap (𝟙 _) (ModuleCat.of R R) _ φ₂ h₂ :=
    fun _ _ _ _ h ↦ h ▸ rfl
  have h1 : ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (lineBundleZeroSection.app P) ≫ thomCapMap R P =
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        TopPair.absolutePushforwardCapChainMap (𝟙 _) (ModuleCat.of R R) _
          (((base.obj P).fst.singularCochainComplex (ModuleCat.of R R) R
            (ModuleCat.of R R)).iCycles _ ψ)
          (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ ψ) ≫
        extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ := by
    rw [thomCapMap_def, TopPair.singularChainComplexFunctor_obj_map,
      hcap _ _ _ (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) hψ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% hnat]
  have hsign : ((-1 : ℤ) ^ (finrank ℝ (ULift.{u} ℂ) * j)) = 1 := by
    rw [show finrank ℝ (ULift.{u} ℂ) = 2 by simp]
    exact (even_two_mul j).neg_one_pow
  rw [h1, homologyMap_comp, homologyMap_comp, Category.assoc, Category.assoc,
    extendHomologyIso_hom_naturality, reassoc_of%
      TopPair.homologyMap_absolutePushforwardCapChainMap_comp_extendHomologyIso_hom (h := h),
    hsign, one_smul, TopPair.singularHomologyMap_id, Category.comp_id]
  -- The class of `ψ` is the Euler class (`eulerClass_homologyπ`). The `rfl` unfolds the `let` of
  -- `ψ`, which gives that cocycle the base `(base.obj P).fst` where `eulerClass_homologyπ` has
  -- `TopCat.of` of the orbit space, the same space by `base_obj_fst`.
  rw [lineBundleEulerClass_def, eulerClass_homologyπ]
  rfl


end circleChains

end SymplecticGeometry

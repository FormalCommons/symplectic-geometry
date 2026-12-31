/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairIntCast
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ModelThomCycle
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass.Complex

/-!
# The Thom generator of $(\mathbb C, \mathbb C \setminus 0)$ on the model cycle

Orient `ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let
$\tau$ be the integral generator of $H^2(\mathbb C, \mathbb C \setminus 0; \mathbb Z)$ that this
orientation selects (`Orientation.modelThomGenerator`). For `w` in the orientation module of the
model circle, this file defines $k(w) \in \mathbb Z$, the degree of the orbit cycle
`orbitCycle _ (ULift ℤ) 1 w` of the unit circle $S$ (the space `ULift Circle`) with coefficients
in the ring `ULift ℤ` (`circleChains.orbitCycleDegree`): the integral value of
`Circle.uliftSingularHomologyOneIso` on its class in $H_1(S; ULift ℤ)$. It then
proves that $\tau$ takes the value $+k(w)$ on the class of the model relative cycle
`circleChains.modelThomCycle` of `Circle/Chains/ModelThomCycle.lean`, and so does its image over
every commutative ring `K` (`TopPair.singularCohomologyIntCast`) on the class of the model cycle
over `K`, as the cast of $k(w)$ to `K`. The sign is $\varepsilon = +1$, fixed over the integers.

The model cycle has coefficients in a ring, while $\tau$ pairs with homology computed with
coefficients in the `ℤ`-module `ULift ℤ`. Every relative cycle over the ring `ULift ℤ` is the cast
of an integral one (`SSetPair.exists_intCastChainMap_f_iCycles_eq`); let $x$ be the class of such
an integral cycle for the model cycle. Its degree (connecting morphism, radial projection onto $S$,
then `Circle.uliftSingularHomologyOneIso`), cast to `ULift ℤ`, is the degree of the model cycle
over the ring `ULift ℤ`
(`singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap`), which is $k(w)$ since the
connecting morphism followed by radial projection sends the class of the model cycle to that of
the orbit cycle (`circleChains.uliftRadialProjection_singularHomologyδ_modelThomCycle`). So
$\tau$ pairs with $x$ to $k(w)$
(`singularKronecker_modelThomGenerator_ulift_complexOrientation`). Over `K`, the cast of the
integral cycle to `K` is the model cycle over `K`
(`circleChains.restrictScalarsChainMap_f_modelThomCycle`), and the image of $\tau$ over `K`
pairs with the cast of $x$ to the cast of the integral value
(`TopPair.singularKronecker_singularCohomologyIntCast_intCastHomologyMap`).

## Main definitions

* `SymplecticGeometry.circleChains.orbitCycleDegree`: the degree $k(w)$ of the orbit cycle of `w`
  in the unit circle.

## Main results

* `SymplecticGeometry.circleChains.singularKronecker_modelThomGenerator_modelThomCycle`: the
  integral generator pairs to $k(w)$ with every integral class whose cast to `ULift ℤ` is the class
  of the model cycle.
* `SymplecticGeometry.circleChains.singularKronecker_singularCohomologyIntCast_modelThomCycle`:
  over a commutative ring `K`, the image of the generator pairs with the class of the model cycle
  to $k(w)$ cast to `K`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 2.1 (the connecting map
  of a pair), 3.1 and 3.A (change of coefficients) and 3.3 (local orientations).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry.circleChains

open CategoryTheory TauCeti HomologicalComplex AlgebraicTopology PLCell

/-- **The degree of the orbit cycle.** For `w` in the orientation module of the model circle, the
integer that `Circle.uliftSingularHomologyOneIso` assigns to the class in
`H₁(ULift Circle; ULift ℤ)` of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle
through the point `1`, with coefficients in the ring `ULift ℤ`. -/
def orbitCycleDegree (w : circle.orientation ⊤) : ℤ :=
  ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
    (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
      (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
        (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
        (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down

theorem orbitCycleDegree_def (w : circle.orientation ⊤) :
    orbitCycleDegree.{u} w =
      ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down :=
  (rfl)

/-- **The integral Thom generator on the model cycle.** Orient `ULift.{u} ℂ` by
`Complex.orientation` carried along `ContinuousLinearEquiv.ulift`. Let `x` be a class of
`H₂(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module `ULift ℤ`, whose cast to the
ring `ULift ℤ` (`SSetPair.intCastHomologyMap`) is the class of the model cycle
`modelThomCycle (ULift ℤ) w`. Then the integral generator of `H²(ULift ℂ, ULift ℂ ∖ {0})` selected
by the orientation pairs with `x` to the degree `orbitCycleDegree w` of the orbit cycle of `w`:
the sign is `+1`. -/
theorem singularKronecker_modelThomGenerator_modelThomCycle (w : circle.orientation ⊤)
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ))
    (hx : SSetPair.intCastHomologyMap (ULift.{u} ℤ)
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))) 2 x =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ 2
        (moduleCatCyclesMk
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) (n := 2) (modelThomCycle (ULift.{u} ℤ) w)
          1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w))) :
    (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularKronecker ℤ 2
      ((Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv).modelThomGenerator
          (finrank_ulift.trans Complex.finrank_real_complex))).hom x).down =
      orbitCycleDegree.{u} w := by
  refine singularKronecker_modelThomGenerator_ulift_complexOrientation x _ ?_
  have h := singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap (ULift.{u} ℤ) x
  rw [hx, uliftRadialProjection_singularHomologyδ_modelThomCycle] at h
  rw [orbitCycleDegree_def, h, ULift.down_intCast, Int.cast_id]

variable (K : Type u) [CommRing K]

/-- **The Thom generator over a ring on the model cycle.** Orient `ULift.{u} ℂ` by
`Complex.orientation` carried along `ContinuousLinearEquiv.ulift`. Then for every commutative ring
`K`, the image over `K`
(`TopPair.singularCohomologyIntCast`) of the integral generator of
`H²(ULift ℂ, ULift ℂ ∖ {0})` selected by the orientation pairs with the class of the model cycle
`modelThomCycle K w` to the cast to `K` of the degree `orbitCycleDegree w` of the orbit cycle of
`w`: the sign is `+1`. -/
theorem singularKronecker_singularCohomologyIntCast_modelThomCycle (w : circle.orientation ⊤) :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularKronecker K 2
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCohomologyIntCast K 2
        ((Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv).modelThomGenerator
            (finrank_ulift.trans Complex.finrank_real_complex)))).hom
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
        (ModuleCat.of K K)).homologyπ 2
        (moduleCatCyclesMk
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
            (ModuleCat.of K K)) (n := 2) (modelThomCycle K w)
          1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w))) =
      (orbitCycleDegree.{u} w : K) := by
  set P := TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))
  -- An integral relative cycle whose cast to the ring `ULift ℤ` is the model cycle.
  obtain ⟨z, hz⟩ := SSetPair.exists_intCastChainMap_f_iCycles_eq P 2
    (moduleCatCyclesMk (P.chainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) (n := 2)
      (modelThomCycle (ULift.{u} ℤ) w) 1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w))
  -- Its classes over `K` and over `ULift ℤ` are the casts of its integral class.
  have hK := SSetPair.intCastHomologyMap_homologyπ_of_intCastChainMap_f_iCycles_eq
    (c := moduleCatCyclesMk (P.chainComplex (ModuleCat.of K K)) (n := 2)
      (modelThomCycle K w) 1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w)) <| by
    rw [← SSetPair.restrictScalarsChainMap_f_intCastChainMap_f
      ((Int.castRingHom K).comp (ULift.ringEquiv (R := ℤ)).toRingHom), hz,
      iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
      restrictScalarsChainMap_f_modelThomCycle]
  have hU := SSetPair.intCastHomologyMap_homologyπ_of_intCastChainMap_f_iCycles_eq hz
  refine (congrArg _ hK).symm.trans <|
    (TopPair.singularKronecker_singularCohomologyIntCast_intCastHomologyMap K _ 2 _ _).trans ?_
  rw [singularKronecker_modelThomGenerator_modelThomCycle w _ hU]

end SymplecticGeometry.circleChains

end

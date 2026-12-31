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
model circle, let $k(w) \in \mathbb Z$ be the degree of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w`
of the unit circle $S$ (the space `ULift Circle`) with coefficients in the ring `ULift ℤ`: the
integral value of `Circle.uliftSingularHomologyOneIso` on its class in $H_1(S; ULift ℤ)$.
This file proves that $\tau$ takes the value $+k(w)$ on the class of the model relative cycle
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

/-- **The integral Thom generator on the model cycle.** Orient `ULift.{u} ℂ` by
`Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let `k` be the degree of the
orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle, read through
`Circle.uliftSingularHomologyOneIso`. Let `x` be a class of
`H₂(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module `ULift ℤ`, whose cast to the
ring `ULift ℤ` (`SSetPair.intCastHomologyMap`) is the class of the model cycle
`modelThomCycle (ULift ℤ) w`. Then the integral generator of `H²(ULift ℂ, ULift ℂ ∖ {0})` selected
by the orientation pairs with `x` to `k`: the sign is `+1`. -/
theorem singularKronecker_modelThomGenerator_modelThomCycle (w : circle.orientation ⊤) (k : ℤ)
    (hk : ((Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down = k)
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
          (finrank_ulift.trans Complex.finrank_real_complex))).hom x).down = k := by
  refine singularKronecker_modelThomGenerator_ulift_complexOrientation x k ?_
  have h := singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap (ULift.{u} ℤ) x
  rw [hx, uliftRadialProjection_singularHomologyδ_modelThomCycle] at h
  rw [← hk, h, ULift.down_intCast, Int.cast_id]

variable (K : Type u) [CommRing K]

/-- **The Thom generator over a ring on the model cycle.** Orient `ULift.{u} ℂ` by
`Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let `k` be the degree of the
orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle, read through
`Circle.uliftSingularHomologyOneIso`. Then for every commutative ring `K`, the image over `K`
(`TopPair.singularCohomologyIntCast`) of the integral generator of
`H²(ULift ℂ, ULift ℂ ∖ {0})` selected by the orientation pairs with the class of the model cycle
`modelThomCycle K w` to `(k : K)`: the sign is `+1`. -/
theorem singularKronecker_singularCohomologyIntCast_modelThomCycle (w : circle.orientation ⊤)
    (k : ℤ)
    (hk : ((Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down = k) :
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
          1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w))) = (k : K) := by
  set P := TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))
  -- An integral relative cycle whose cast to the ring `ULift ℤ` is the model cycle.
  obtain ⟨z, hz⟩ := SSetPair.exists_intCastChainMap_f_iCycles_eq P 2
    (moduleCatCyclesMk (P.chainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) (n := 2)
      (modelThomCycle (ULift.{u} ℤ) w) 1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w))
  rw [iCycles_moduleCatCyclesMk] at hz
  -- Its cast to a ring `L` is, as a class, the model cycle over `L` once it is so as a chain.
  have hcast (L : Type u) [CommRing L]
      (hL : (SSetPair.intCastChainMap L P).f 2
        ((P.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).iCycles 2 z) =
        modelThomCycle L w) :
      SSetPair.intCastHomologyMap L P 2
        ((P.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ 2 z) =
        (P.chainComplex (ModuleCat.of L L)).homologyπ 2
          (moduleCatCyclesMk (P.chainComplex (ModuleCat.of L L)) (n := 2)
            (modelThomCycle L w) 1 (ChainComplex.next_nat_succ 1) (d_modelThomCycle w)) := by
    refine (ConcreteCategory.congr_hom (SSetPair.homologyπ_intCastHomologyMap (k := L) P 2)
      z).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
    refine (ModuleCat.restrictScalars.map_apply _ _ _).trans (congrArg _ ?_)
    refine (ModuleCat.mono_iff_injective ((P.chainComplex (ModuleCat.of L L)).iCycles 2)).1
      inferInstance ?_
    rw [iCycles_moduleCatCyclesMk, ← hL]
    exact (ModuleCat.restrictScalars.map_apply _ _ _).symm.trans
      (SSetPair.intCastCyclesMap_iCycles_apply (k := L) P 2 z)
  have hK := hcast K <| by
    rw [← SSetPair.restrictScalarsChainMap_f_intCastChainMap_f
      ((Int.castRingHom K).comp (ULift.ringEquiv (R := ℤ)).toRingHom), hz,
      restrictScalarsChainMap_f_modelThomCycle]
  have hU := hcast (ULift.{u} ℤ) hz
  refine (congrArg _ hK).symm.trans <|
    (TopPair.singularKronecker_singularCohomologyIntCast_intCastHomologyMap K _ 2 _ _).trans ?_
  rw [singularKronecker_modelThomGenerator_modelThomCycle w k hk _ hU]

end SymplecticGeometry.circleChains

end

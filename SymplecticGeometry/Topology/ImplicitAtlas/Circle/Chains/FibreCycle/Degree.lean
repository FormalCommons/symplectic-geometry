/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycle.Class
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Generator
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ModelThomPairing
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberOrientation

/-!
# The integer of a fibre circle is the degree of its orbit cycle

For `w` in the orientation module of the model circle, let $k(w) \in \mathbb Z$ be the degree
`SymplecticGeometry.orbitCycleDegree w` of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the
unit circle `ULift Circle`, the integral value of `Circle.uliftSingularHomologyOneIso` on its class
(`AlgebraicTopology/Singular/Circle/OrbitCycle/Degree.lean`).
This file proves that the integer
`circleChains.fibreCycleCoeff w` of `Circle/Chains/FibreCycle/Class.lean` is $+k(w)$
(`circleChains.fibreCycleCoeff_eq`): the sign is $\varepsilon = +1$, fixed over the integers.

The integer is the value of the Thom cocycle `circleBorel.thomCocycle` on the relative cycle
`circleChains.thomFibreCycle` of the Thom pair over a fibre circle
(`circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle`), and over every
commutative ring `K` and at every circle pair with empty subspace and every point $v$ that value
is the cast of $k(w)$ (`circleChains.iCycles_thomCocycle_thomFibreCycle`). Indeed:

* the cycle is the image of the model relative cycle `circleChains.modelThomCycle K w` of
  $(\mathbb C, \mathbb C \setminus 0)$ under the fibre map through $v$, as a map of pairs
  (`circleChains.singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle`), so the value
  is that of the pull-back of the Thom cocycle on the model cycle;
* the class of the Thom cocycle is the image over `K` of the integral canonical Thom class of the
  complex orientation (`circleBorel.homologyπ_thomCocycle_eq_singularCohomologyIntCast`), and the
  fibre map pulls that class back to the generator selected by `Complex.orientation`
  (`circleBorel.singularCohomologyMap_fiberEquivThomPairMap_canonicalThomClass`), since it is
  complex linear;
* that generator, over `K`, pairs with the class of the model cycle to the cast of $k(w)$
  (`circleChains.singularKronecker_singularCohomologyIntCast_modelThomCycle`).

## Main results

All names below are in the namespace `SymplecticGeometry`.

* `circleChains.iCycles_thomCocycle_thomFibreCycle`: the Thom cocycle takes the value $k(w)$, cast
  to the ring, on the relative cycle over a fibre circle.
* `circleChains.fibreCycleCoeff_eq`: the integer $c(w)$ of the cycle of a fibre circle is $k(w)$.
* `circleChains.fibreCycleCoeff_complexCircleOrientation`: for the generator
  `circleChains.complexCircleOrientation = -PLCell.circleOrientation` of
  `Circle/Chains/Generator.lean` the integer is `1`; for `PLCell.circleOrientation` it is `-1`
  (`circleChains.fibreCycleCoeff_circleOrientation`).
* `circleChains.exists_d_eq_thomComparison_app_f_fibreCycle_complexCircleOrientation_sub`: over
  every commutative ring, at a circle pair with empty subspace, the comparison map on the cycle of
  the fibre circle through $v$ taken with `complexCircleOrientation` is homologous to the class of
  the point $\pi(v)$.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 3.1 (the Kronecker
  pairing and its naturality) and 3.3 (local orientations).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Thom class restricted to a fibre).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti HomologicalComplex AlgebraicTopology Module

namespace SymplecticGeometry.circleChains

open CirclePair circleBorel PLCell

variable (K : Type u) [CommRing K]

/-- A cocycle of $(\mathbb C, \mathbb C \setminus 0)$ over `K`, of a degree `n` equal to `2`,
whose class is the image over `K` of the integral generator selected by `Complex.orientation`,
takes on the model cycle the value `orbitCycleDegree w`, the degree of the orbit cycle, cast to
`K`. -/
private lemma iCycles_apply_modelThomCycle {n : ℕ} (hn : 2 = n)
    (c : ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
        ({0}ᶜ : Set (ULift.{u} ℂ))).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hc : ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
        ({0}ᶜ : Set (ULift.{u} ℂ))).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n c =
      (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
          ({0}ᶜ : Set (ULift.{u} ℂ))).singularCohomologyIntCast K n
        (Orientation.modelThomGenerator (Orientation.reindex ℝ (ULift.{u} ℂ) (finCongr hn)
          (Complex.orientation.map (Fin 2)
            (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv))
          (hn ▸ finrank_ulift.trans Complex.finrank_real_complex)))
    (w : circle.orientation ⊤) :
    ((((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
        ({0}ᶜ : Set (ULift.{u} ℂ))).singularChainComplex
        (ModuleCat.of K K)).XIsoOfEq hn).hom ≫
      ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
          ({0}ᶜ : Set (ULift.{u} ℂ))).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n c) (modelThomCycle K w) =
      orbitCycleDegree.{u} w := by
  subst hn
  rw [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hc
  have h := singularKronecker_singularCohomologyIntCast_modelThomCycle K w
  rw [← hc, ← ConcreteCategory.comp_apply, TopPair.singularKronecker_homologyπ,
    ConcreteCategory.comp_apply, iCycles_moduleCatCyclesMk] at h
  exact h

variable {P : CirclePair.{u}} [IsEmpty (CirclePair.forget.obj P).snd]

/-- **The Thom cocycle on the relative cycle over a fibre circle.** For a circle pair `P` with
empty subspace, a point `v` of $E(Y)$, `w` in the orientation module of the model circle and a
commutative ring `K`, the Thom cocycle `thomCocycle K P` takes the value `orbitCycleDegree w`, the
degree of the orbit cycle of `w`, cast to `K`, on the relative `2`-cycle `thomFibreCycle K P v w` of
the Thom pair (read in degree `finrank ℝ (ULift ℂ)`, which is `2`). -/
theorem iCycles_thomCocycle_thomFibreCycle (v : (forget.obj (total.obj P)).fst)
    (w : circle.orientation ⊤) :
    ((((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of K K)).XIsoOfEq
          (by simp : 2 = finrank ℝ (ULift.{u} ℂ))).hom ≫
        ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).iCycles _ (thomCocycle K P)) (thomFibreCycle K P v w) =
      orbitCycleDegree.{u} w := by
  -- The cycle is the image of the model cycle, so the value is that of the pulled-back cocycle.
  have e : (TopPair.singularChainComplexMap (fiberEquivThomPairMap P v) (ModuleCat.of K K)).f _ ≫
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K)).iCycles _ (thomCocycle K P) =
      ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ))
          ({0}ᶜ : Set (ULift.{u} ℂ))).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _
        (cyclesMap (TopPair.singularCochainComplexMap (fiberEquivThomPairMap P v)) _
          (thomCocycle K P)) :=
    (TopPair.singularCochainComplexMap_f_apply _ _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans <|
        (ConcreteCategory.congr_hom (cyclesMap_i _ _) _).symm.trans
          (ConcreteCategory.comp_apply _ _ _))
  rw [← singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ ((TopPair.singularChainComplex _ _).XIsoOfEq _).hom,
    XIsoOfEq_hom_naturality, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _ _, e,
    ← ConcreteCategory.comp_apply]
  refine iCycles_apply_modelThomCycle K _ _ ?_ w
  -- The class of the pulled-back cocycle is the pull-back of the Thom class.
  rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, ConcreteCategory.comp_apply,
    homologyπ_thomCocycle_eq_singularCohomologyIntCast]
  -- `erw`: the pull-back over `K` is read here through `ModuleCat.restrictScalars`.
  erw [← TopPair.singularCohomologyIntCast_naturality_apply]
  congr 1
  exact singularCohomologyMap_fiberEquivThomPairMap_canonicalThomClass v

/-- **The integer of a fibre circle is the degree of its orbit cycle**: for `w` in the
orientation module of the model circle, `fibreCycleCoeff w` is the degree `orbitCycleDegree w` of
the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle. So the sign relating the two is
`+1`. -/
theorem fibreCycleCoeff_eq (w : circle.orientation ⊤) :
    fibreCycleCoeff.{u} w = orbitCycleDegree.{u} w := by
  rw [fibreCycleCoeff_apply, baseChainsAugmentation_thomComparison_app_f_fibreCycle,
    iCycles_thomCocycle_thomFibreCycle (ULift.{u} ℤ) _ w, ULift.down_intCast, Int.cast_id]

/-- The integer of a fibre circle taken with the generator `complexCircleOrientation`, the one
whose orbit cycle has the class of the complex orientation, is `1`. -/
@[simp]
theorem fibreCycleCoeff_complexCircleOrientation :
    fibreCycleCoeff.{u} complexCircleOrientation = 1 := by
  rw [fibreCycleCoeff_eq, complexCircleOrientation_def, orbitCycleDegree_neg_circleOrientation]

/-- The integer of a fibre circle taken with the standard generator `PLCell.circleOrientation`,
the negative of `complexCircleOrientation`, is `-1`. -/
@[simp]
theorem fibreCycleCoeff_circleOrientation : fibreCycleCoeff.{u} circleOrientation = -1 := by
  rw [← neg_complexCircleOrientation, fibreCycleCoeff_neg,
    fibreCycleCoeff_complexCircleOrientation]

variable {K} in
/-- **The cycle of a fibre circle with the complex generator is homologous to a point**: for a
commutative ring `K`, a circle pair `P` with empty subspace and a point `v` of $E(Y)$, the image
under `thomComparison K` of `fibreCycle K P v complexCircleOrientation` differs from the class
`baseChainsPointClass K P (quotientMap P v) 1` of the point $\pi(v)$ of $B(Y)$ by the
differential of an element of `(baseChains K).obj P` in degree `-2`. -/
theorem exists_d_eq_thomComparison_app_f_fibreCycle_complexCircleOrientation_sub
    (v : (forget.obj (total.obj P)).fst) :
    ∃ y : ((baseChains K).obj P).X (-2), ((baseChains K).obj P).d (-2) (-1) y =
      ((thomComparison K).app P).f (-1) (fibreCycle K P v complexCircleOrientation) -
        baseChainsPointClass K P (quotientMap P v) 1 := by
  simpa only [fibreCycleCoeff_complexCircleOrientation, Int.cast_one, one_smul] using
    exists_d_eq_thomComparison_app_f_fibreCycle_sub (K := K) v complexCircleOrientation

end SymplecticGeometry.circleChains

end

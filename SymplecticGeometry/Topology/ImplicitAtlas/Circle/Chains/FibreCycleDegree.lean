/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.FibreCycleClass
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ModelThomPairing
import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberOrientation

/-!
# The integer of a fibre circle is the degree of its orbit cycle

For `w` in the orientation module of the model circle, let $k(w) \in \mathbb Z$ be the degree of
the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle `ULift Circle`, the integral value
of `Circle.uliftSingularHomologyOneIso` on its class. This file proves that the integer
`circleChains.fibreCycleCoeff w` of `Circle/Chains/FibreCycleClass.lean` is $+k(w)$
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
takes the value `(k : K)` on the model cycle, `k` being the degree of the orbit cycle. -/
private lemma iCycles_apply_modelThomCycle {n : ℕ} (hn : 2 = n)
    (c : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hc : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n c =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCohomologyIntCast K n
        (Orientation.modelThomGenerator (Orientation.reindex ℝ (ULift.{u} ℂ) (finCongr hn)
          (Complex.orientation.map (Fin 2)
            (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv))
          (hn ▸ finrank_ulift.trans Complex.finrank_real_complex)))
    (w : circle.orientation ⊤) (k : ℤ)
    (hk : ((Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down = k) :
    ((((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
        (ModuleCat.of K K)).XIsoOfEq hn).hom ≫
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n c) (modelThomCycle K w) = k := by
  subst hn
  rw [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hc
  have h := singularKronecker_singularCohomologyIntCast_modelThomCycle K w k hk
  rw [← hc, ← ConcreteCategory.comp_apply, TopPair.singularKronecker_homologyπ,
    ConcreteCategory.comp_apply, iCycles_moduleCatCyclesMk] at h
  exact h

variable {P : CirclePair.{u}} [IsEmpty (CirclePair.forget.obj P).snd]

/-- **The Thom cocycle on the relative cycle over a fibre circle.** For a circle pair `P` with
empty subspace, a point `v` of $E(Y)$, `w` in the orientation module of the model circle and a
commutative ring `K`, let `k` be the degree of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the
unit circle, read through `Circle.uliftSingularHomologyOneIso`. Then the Thom cocycle
`thomCocycle K P` takes the value `(k : K)` on the relative `2`-cycle `thomFibreCycle K P v w` of
the Thom pair (read in degree `finrank ℝ (ULift ℂ)`, which is `2`). -/
theorem iCycles_thomCocycle_thomFibreCycle (v : (forget.obj (total.obj P)).fst)
    (w : circle.orientation ⊤) (k : ℤ)
    (hk : ((Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down = k) :
    ((((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex (ModuleCat.of K K)).XIsoOfEq
          (by simp : 2 = finrank ℝ (ULift.{u} ℂ))).hom ≫
        ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).iCycles _ (thomCocycle K P)) (thomFibreCycle K P v w) = k := by
  -- The cycle is the image of the model cycle, so the value is that of the pulled-back cocycle.
  have e : (TopPair.singularChainComplexMap (fiberEquivThomPairMap P v) (ModuleCat.of K K)).f _ ≫
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K)).iCycles _ (thomCocycle K P) =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _
        (cyclesMap (TopPair.singularCochainComplexMap (fiberEquivThomPairMap P v)) _
          (thomCocycle K P)) :=
    (ChainComplex.linearYonedaFunctor_map_f_hom_apply _ _ _ _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans <|
        (ConcreteCategory.congr_hom (cyclesMap_i _ _) _).symm.trans
          (ConcreteCategory.comp_apply _ _ _))
  rw [← singularChainComplexMap_fiberEquivThomPairMap_f_modelThomCycle, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ ((TopPair.singularChainComplex _ _).XIsoOfEq _).hom,
    XIsoOfEq_hom_naturality, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _ _, e,
    ← ConcreteCategory.comp_apply]
  refine iCycles_apply_modelThomCycle K _ _ ?_ w k hk
  -- The class of the pulled-back cocycle is the pull-back of the Thom class.
  rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, ConcreteCategory.comp_apply,
    homologyπ_thomCocycle_eq_singularCohomologyIntCast]
  -- `erw`: the pull-back over `K` is read here through `ModuleCat.restrictScalars`.
  erw [← TopPair.singularCohomologyIntCast_naturality_apply]
  congr 1
  exact singularCohomologyMap_fiberEquivThomPairMap_canonicalThomClass v

/-- **The integer of a fibre circle is the degree of its orbit cycle**: for `w` in the
orientation module of the model circle, if `k` is the degree of the orbit cycle
`orbitCycle _ (ULift ℤ) 1 w` of the unit circle, read through
`Circle.uliftSingularHomologyOneIso`, then `fibreCycleCoeff w = k`. So the sign relating the two
is `+1`. -/
theorem fibreCycleCoeff_eq (w : circle.orientation ⊤) (k : ℤ)
    (hk : ((Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down = k) :
    fibreCycleCoeff.{u} w = k := by
  rw [fibreCycleCoeff_apply, baseChainsAugmentation_thomComparison_app_f_fibreCycle,
    iCycles_thomCocycle_thomFibreCycle (ULift.{u} ℤ) _ w k hk, ULift.down_intCast, Int.cast_id]

end SymplecticGeometry.circleChains

end

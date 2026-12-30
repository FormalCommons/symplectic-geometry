/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairIntegralChains
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntCast
import SymplecticGeometry.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# The image of an integral cohomology class of a pair over a commutative ring

For a topological pair `P = (X, A)` in `TopPair.{w}` and a commutative ring `K : Type w`, the map
`TopPair.singularCohomologyIntCast K : Hⁿ(X, A; ULift ℤ) ⟶ F (Hⁿ(X, A; K))`, with `F` the
restriction of scalars along `ℤ → K`, is the counterpart for pairs of
`TopCat.singularCohomologyIntCast K` (`IntCast.lean`). It changes the values of integral
relative cocycles along Tau Ceti's `TauCeti.uliftIntHom (1 : K) : ULift ℤ → K`, which sends `m`
to `m.down • 1`, the cast of `m.down` (`TopPair.singularCohomologyValueMap`), and then reads the
class, computed from integral chains with values in `K`, as a class computed from chains over
`K`, through the inverse of `TopPair.singularCohomologyIntChainsIso K` (`PairIntegralChains.lean`).
At `K = ℝ` it is the real image of an integral class of a pair.

## Main definitions

* `TopPair.singularCohomologyIntCast K`: the map `Hⁿ(X, A; ULift ℤ) → Hⁿ(X, A; K)`.

## Main results

* `TopPair.singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom`: computed from
  integral chains, the map is the change of values along `ℤ → K`.
* `TopPair.singularCohomologyIntCast_neg`: the map commutes with negation.
* `TopPair.singularKronecker_singularCohomologyIntCast`: read through integral chains, the image
  of a class pairs with integral homology as the integral class does, followed by the cast
  `ℤ → K`, and `TopPair.singularKronecker_singularCohomologyIntCast_intCastHomologyMap`: the
  image of a class evaluates on the image of an integral homology class over `K` to the cast of
  the integral value.
* `TopPair.iCycles_apply_intCastChainMap_f_iCycles`: on cochains, a cocycle over `K` whose class is
  the image of an integral class takes on an integral relative cycle, cast to `K`, the cast of the
  integral value, and `TopPair.iCycles_apply_restrictScalarsChainMap_f_iCycles`: two cocycles,
  over `K` and over `ULift ℤ`, representing the images of one integral class agree on relative
  cycles over `ULift ℤ`, up to the change of coefficients along `ULift ℤ →+* K`, and
  `TopPair.XIsoOfEq_hom_comp_iCycles_apply_restrictScalarsChainMap_f`: the same on a relative
  chain `z` with `d z = 0`, in a degree equal to that of the cocycles.
* `TopPair.singularCohomologyIntCast_naturality`: the map commutes with the maps induced by maps
  of pairs.
* `TopPair.singularCohomologyπ_singularCohomologyIntCast`: the map commutes with the map
  `TopPair.singularCohomologyπ` from the cohomology of the pair to that of `X`.

The proofs follow those of `TopCat.singularCohomologyIntCast_naturality` and its neighbours,
with the lemmas for pairs of `PairChangeOfCoefficients.lean` and `PairIntegralChains.lean` in
place of those for spaces.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w

namespace TopPair

variable (K : Type w) [CommRing K] (P : TopPair.{w}) (n : ℕ)

/-- The **image over `K`** of an integral class of a pair `(X, A)`: the map
`Hⁿ(X, A; ULift ℤ) → Hⁿ(X, A; K)` of abelian groups that casts the values of integral relative
cocycles to `K`, and reads the result, a class computed from integral chains, as a class
computed from chains over `K`. -/
def singularCohomologyIntCast :
    P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).obj
        (P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
  P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (TauCeti.uliftIntHom (N := ModuleCat.of ℤ K) 1) n ≫
    (P.singularCohomologyIntChainsIso K n).inv

/-- The image over `K` of a class of a pair is the change of values along `ℤ → K` followed by the
inverse comparison of cohomology computed from integral chains with cohomology over `K`. -/
theorem singularCohomologyIntCast_def :
    P.singularCohomologyIntCast K n =
      P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (TauCeti.uliftIntHom (N := ModuleCat.of ℤ K) 1) n ≫
        (P.singularCohomologyIntChainsIso K n).inv :=
  (rfl)

/-- Read through integral chains, the image over `K` of a class of a pair is its change of values
along `ℤ → K`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom :
    P.singularCohomologyIntCast K n ≫ (P.singularCohomologyIntChainsIso K n).hom =
      P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (TauCeti.uliftIntHom (N := ModuleCat.of ℤ K) 1) n := by
  rw [singularCohomologyIntCast_def, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The image over `K` of the negative of an integral class is the negative, in cohomology over
`K`, of its image. -/
theorem singularCohomologyIntCast_neg
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n) :
    P.singularCohomologyIntCast K n (-x) =
      Neg.neg (α := P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
        (P.singularCohomologyIntCast K n x) :=
  -- The negation of `(ModuleCat.restrictScalars _).obj _` is that of cohomology over `K`.
  map_neg _ x

/-- **The image over `K` under the Kronecker pairing.** Read through integral chains, the image
over `K` of an integral class `x` of a pair evaluates on integral relative homology as `x` does,
followed by the cast `ℤ → K`. -/
theorem singularKronecker_singularCohomologyIntCast
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n) :
    P.singularKronecker ℤ n ((P.singularCohomologyIntChainsIso K n).hom
        (P.singularCohomologyIntCast K n x)) =
      P.singularKronecker ℤ n x ≫ TauCeti.uliftIntHom (N := ModuleCat.of ℤ K) 1 := by
  simp [singularKronecker_coefficient_naturality]

/-- **The image over `K` pairs as the integral class does.** For an integral class `x` of a pair
and an integral relative homology class `z`, the image over `K` of `x` evaluates on the image of
`z` in homology with coefficients in `K` to the cast to `K` of the value of `x` on `z`. -/
theorem singularKronecker_singularCohomologyIntCast_intCastHomologyMap
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    (z : P.singularHomology (C := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) n) :
    (P.singularKronecker K n (P.singularCohomologyIntCast K n x)).hom
        ((SSetPair.intCastHomologyMap K (toSSetPair.obj P) n).hom z) =
      (((P.singularKronecker ℤ n x).hom z).down : K) := by
  -- The image over `K` lies in the restriction of scalars of cohomology over `K`, whose carrier
  -- is that of cohomology over `K` only up to unfolding, so the pairing lemma is applied as a term.
  refine (P.singularKronecker_singularCohomologyIntChainsIso_hom_apply K n _ z).symm.trans ?_
  rw [singularKronecker_singularCohomologyIntCast]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [TauCeti.uliftIntHom_apply, zsmul_one]

variable {P n} in
/-- **A cocycle representing the image over `K` evaluates as the integral class.** Let `φ` be a
relative cocycle over `K` whose class is the image over `K` of an integral class `x`. Then the
value of `φ` on an integral relative cycle `z`, with its coefficients cast to `K`, is the cast to
`K` of the value of `x` on the class of `z`. -/
theorem iCycles_apply_intCastChainMap_f_iCycles
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    (φ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hφ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ =
      P.singularCohomologyIntCast K n x)
    (z : (P.singularChainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles n) :
    ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ).hom
        ((SSetPair.intCastChainMap K (toSSetPair.obj P)).f n
          ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles n z)) =
      (((P.singularKronecker ℤ n x).hom
        ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ n z)).down : K) := by
  rw [← singularKronecker_singularCohomologyIntCast_intCastHomologyMap, ← hφ]
  have h₁ := ConcreteCategory.congr_hom
    (SSetPair.homologyπ_intCastHomologyMap (k := K) (toSSetPair.obj P) n) z
  have h₂ := SSetPair.intCastCyclesMap_iCycles_apply (k := K) (toSSetPair.obj P) n z
  simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h₁ h₂
  -- `h₁` and the pairing lemma are stated for the relative chains of `toSSetPair.obj P` and of `P`,
  -- which agree only up to unfolding `TopPair.singularChainComplex`.
  erw [h₁, ConcreteCategory.congr_hom (singularKronecker_homologyπ P K n φ)]
  exact (congrArg
    ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ).hom h₂).symm

variable {P n} in
/-- **Two cocycles representing images of one integral class agree on cycles over `ULift ℤ`.**
Let `f : ULift ℤ →+* K` be a ring homomorphism (necessarily the cast), `x` an integral class, `φ`
a relative cocycle over `K` whose class is the image of `x` over `K`, and `ψ` a relative cocycle
over the ring `ULift ℤ` whose class is the image of `x` over `ULift ℤ`. Then on a relative cycle
`z` over `ULift ℤ`, with its coefficients changed along `f`, `φ` takes the image under `f` of the
value of `ψ` on `z`. -/
theorem iCycles_apply_restrictScalarsChainMap_f_iCycles (f : ULift.{w} ℤ →+* K)
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    (φ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hφ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ =
      P.singularCohomologyIntCast K n x)
    (ψ : (P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).cycles n)
    (hψ : (P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).homologyπ n ψ =
        P.singularCohomologyIntCast (ULift.{w} ℤ) n x)
    (z : (P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).cycles n) :
    ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ).hom
        ((SSetPair.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
          (toSSetPair.obj P)).f n
          ((P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).iCycles n z)) =
      f (((P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
          (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).iCycles n ψ).hom
        ((P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).iCycles n z)) := by
  obtain ⟨z', hz'⟩ := SSetPair.exists_intCastChainMap_f_iCycles_eq _ _ z
  rw [← hz', SSetPair.restrictScalarsChainMap_f_intCastChainMap_f,
    iCycles_apply_intCastChainMap_f_iCycles K x φ hφ,
    iCycles_apply_intCastChainMap_f_iCycles (ULift.{w} ℤ) x ψ hψ, map_intCast]

variable {P n} in
/-- The form of `TopPair.iCycles_apply_restrictScalarsChainMap_f_iCycles` for a relative chain
`z` over `ULift ℤ` in degree `m` with `d z = 0`, the cocycles being read in a degree `n` equal to
`m`. If the cocycles `φ` over `K` and `ψ` over `ULift ℤ` represent the images of one integral
class `x`, then `φ` takes on `z`, with its coefficients changed along `f`, the image under `f` of
the value of `ψ` on `z`. -/
theorem XIsoOfEq_hom_comp_iCycles_apply_restrictScalarsChainMap_f (f : ULift.{w} ℤ →+* K)
    (x : P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    (φ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hφ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ =
      P.singularCohomologyIntCast K n x)
    (ψ : (P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).cycles n)
    (hψ : (P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).homologyπ n ψ =
        P.singularCohomologyIntCast (ULift.{w} ℤ) n x)
    {m j : ℕ} (h : m = n) (hj : (ComplexShape.down ℕ).next m = j)
    (z : (P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).X m)
    (hz : (P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).d m j z = 0) :
    (((P.singularChainComplex (ModuleCat.of K K)).XIsoOfEq h).hom ≫
        (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ)
      ((SSetPair.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
        (toSSetPair.obj P)).f m z) =
      f ((((P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).XIsoOfEq h).hom ≫
        (P.singularCochainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) (ULift.{w} ℤ)
          (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).iCycles n ψ) z) := by
  subst h
  have hc := HomologicalComplex.i_cyclesMk
    (P.singularChainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))) z j hj hz
  rw [HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_hom, Category.id_comp, Category.id_comp]
  exact (congrArg _ (congrArg _ hc)).symm.trans
    ((iCycles_apply_restrictScalarsChainMap_f_iCycles K f x φ hφ ψ hψ _).trans
      (congrArg _ (congrArg _ hc)))

variable {P} in
/-- **Naturality of the image over `K` of a pair**: for a map of pairs `f : P ⟶ P'`, the image of
the pull-back `f^* c` of an integral class is the pull-back of the image of `c`. -/
@[reassoc, elementwise]
theorem singularCohomologyIntCast_naturality {P' : TopPair.{w}} (f : P ⟶ P') :
    TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{w} ℤ)) f n ≫ P.singularCohomologyIntCast K n =
      P'.singularCohomologyIntCast K n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).map
          (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K) f n) := by
  rw [singularCohomologyIntCast_def, singularCohomologyIntCast_def, ← Category.assoc,
    Iso.comp_inv_eq, Category.assoc, Category.assoc,
    singularCohomologyIntChainsIso_hom_naturality, Iso.inv_hom_id_assoc,
    singularCohomologyMap_comp_homologyMap_linearYonedaObjMap]

/-- The image over `K` commutes with the map from the cohomology of a pair `(X, A)` to that of
`X`: sending an integral class of the pair to `X` and taking its image there
(`TopCat.singularCohomologyIntCast`) is taking its image as a class of the pair and then
sending that to `X`. -/
@[reassoc, elementwise]
theorem singularCohomologyπ_singularCohomologyIntCast :
    P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n ≫
        P.fst.singularCohomologyIntCast K n =
      P.singularCohomologyIntCast K n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).map
          (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  rw [TopCat.singularCohomologyIntCast_def, singularCohomologyIntCast_def, ← Category.assoc,
    Iso.comp_inv_eq, Category.assoc, Category.assoc,
    singularCohomologyπ_singularCohomologyIntChainsIso_hom, Iso.inv_hom_id_assoc,
    singularCohomologyπ_comp_homologyMap_linearYonedaObjMap]

end TopPair

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairIntegralChains
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntCast

/-!
# The image of an integral cohomology class of a pair over a commutative ring

For a topological pair `P = (X, A)` in `TopPair.{w}` and a commutative ring `K : Type w`, the map
`TopPair.singularCohomologyIntCast K : Hⁿ(X, A; ULift ℤ) ⟶ F (Hⁿ(X, A; K))`, with `F` the
restriction of scalars along `ℤ → K`, is the counterpart for pairs of
`TopCat.singularCohomologyIntCast K` (`IntCast.lean`). It changes the values of integral
relative cocycles along the cast `ModuleCat.uliftIntCastHom K : ULift ℤ → K`
(`TopPair.singularCohomologyValueMap`), and then reads the class, computed from integral chains
with values in `K`, as a class computed from chains over `K`, through the inverse of
`TopPair.singularCohomologyIntChainsIso K` (`PairIntegralChains.lean`). At `K = ℝ` it is the real
image of an integral class of a pair.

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
  P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.uliftIntCastHom K) n ≫
    (P.singularCohomologyIntChainsIso K n).inv

/-- The image over `K` of a class of a pair is the change of values along `ℤ → K` followed by the
inverse comparison of cohomology computed from integral chains with cohomology over `K`. -/
theorem singularCohomologyIntCast_def :
    P.singularCohomologyIntCast K n =
      P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (ModuleCat.uliftIntCastHom K) n ≫
        (P.singularCohomologyIntChainsIso K n).inv :=
  (rfl)

/-- Read through integral chains, the image over `K` of a class of a pair is its change of values
along `ℤ → K`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom :
    P.singularCohomologyIntCast K n ≫ (P.singularCohomologyIntChainsIso K n).hom =
      P.singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.uliftIntCastHom K) n := by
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
      P.singularKronecker ℤ n x ≫ ModuleCat.uliftIntCastHom K := by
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
  have hk := congrArg (fun f ↦ f.hom z) (singularKronecker_singularCohomologyIntCast K P n x)
  have hk' := congrArg (fun f ↦ f.hom z)
    (P.singularKronecker_singularCohomologyIntChainsIso_hom K n (P.singularCohomologyIntCast K n x))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hk hk'
  refine Eq.trans ?_ ((hk'.symm.trans hk).trans ?_)
  · -- The identification of `K` with the restricted `K`-module `K`, and the restriction of
    -- scalars of a morphism, are the identity on elements, but their evaluation lemmas are stated
    -- for the underlying types, which `rw` does not identify with the carriers here.
    erw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply,
      ModuleCat.restrictScalars.map_apply (algebraMap ℤ K)]
  · simp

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

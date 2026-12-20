/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.ChangeOfValues
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.FundamentalClass

/-!
# The image of an integral cohomology class over a commutative ring

Tau Ceti's integral classes, such as `TauCeti.complexEulerClass`, live in
`Hⁿ(X; ULift ℤ)`, the cohomology of integral chains with values in `ULift ℤ`, while cohomology
over a commutative ring `K`, such as the target `Hⁿ(X; ℝ)` of the de Rham homomorphism
`TauCeti.deRhamHom`, is computed from chains over `K`. For a space `X : TopCat.{w}` and a
commutative ring `K : Type w`, the map `TopCat.singularCohomologyIntCast K` joins the two: it
changes the values along the cast `ModuleCat.uliftIntCastHom K : ULift ℤ → K`
(`TopCat.singularCohomologyValueMap`), and then reads the class, computed from integral chains
with values in `K`, as a class of `Hⁿ(X; K)` through the inverse of
`TopCat.singularCohomologyIntChainsIso K`. As that comparison is an isomorphism of abelian
groups, the map is `ℤ`-linear, with target `Hⁿ(X; K)` read as an abelian group. Its additive
form `TopCat.singularCohomologyIntCastAddMonoidHom K` has `Hⁿ(X; K)` itself as codomain, so that
its values add to other classes over `K` with `+`. At `K = ℝ` it is the real image of an integral
class.

## Main definitions

* `ModuleCat.uliftIntCastHom K`: the cast `ULift ℤ → K`, as a morphism of abelian groups.
* `TopCat.singularCohomologyIntCast K`: the map `Hⁿ(X; ULift ℤ) → Hⁿ(X; K)`.
* `TopCat.singularCohomologyIntCastAddMonoidHom K`: the same map as an additive map into
  `Hⁿ(X; K)`.

## Main results

* `TopCat.singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom`: computed from
  integral chains, the map is the change of values along `ℤ → K`.
* `TopCat.singularCohomologyIntCast_naturality`: the map commutes with the maps induced
  by continuous maps; `TopCat.singularCohomologyIntCastAddMonoidHom_naturality` is its
  additive form.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyIntCast`: the
  evaluation with values in `K` of the image of `c` on `f_*[N]`, read through integral
  chains, is the cast of the evaluation of `c`.
* `TauCeti.HomologicalOrientation.singularCohomologyIntCastAddMonoidHom_ne_zero`: over a ring of
  characteristic zero, a class that evaluates to a nonzero integer on `f_*[N]` has a nonzero
  image.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1 (change of
  coefficients) and Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti

universe w

namespace ModuleCat

variable (K : Type w) [Ring K]

/-- The cast `ULift ℤ → K` of integers into a ring, as a morphism of abelian groups. -/
def uliftIntCastHom : ModuleCat.of ℤ (ULift.{w} ℤ) ⟶ ModuleCat.of ℤ K :=
  ModuleCat.ofHom ((Int.castAddHom K).toIntLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)

variable {K} in
/-- The morphism `ModuleCat.uliftIntCastHom K` is the cast of integers into `K`. -/
@[simp]
theorem uliftIntCastHom_apply (m : ULift.{w} ℤ) : uliftIntCastHom K m = (m.down : K) :=
  (rfl)

end ModuleCat

namespace TopCat

variable (K : Type w) [CommRing K] (X : TopCat.{w}) (n : ℕ)

/-- The **image over `K`** of an integral class: the map `Hⁿ(X; ULift ℤ) → Hⁿ(X; K)` of abelian
groups that casts the values of integral cocycles to `K`, and reads the result, a class computed
from integral chains, as a class computed from chains over `K`. -/
def singularCohomologyIntCast :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).obj
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
  X.singularCohomologyValueMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.uliftIntCastHom K) n ≫
    (X.singularCohomologyIntChainsIso K n).inv

/-- The image over `K` is the change of values along `ℤ → K` followed by the inverse comparison
of cohomology computed from integral chains with cohomology over `K`. -/
theorem singularCohomologyIntCast_def :
    X.singularCohomologyIntCast K n =
      X.singularCohomologyValueMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (ModuleCat.uliftIntCastHom K) n ≫
        (X.singularCohomologyIntChainsIso K n).inv :=
  (rfl)

/-- Read through integral chains, the image over `K` of a class is its change of values along
`ℤ → K`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom :
    X.singularCohomologyIntCast K n ≫ (X.singularCohomologyIntChainsIso K n).hom =
      X.singularCohomologyValueMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.uliftIntCastHom K) n := by
  rw [singularCohomologyIntCast_def, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {X} in
/-- **Naturality of the image over `K`**: for a continuous map `f : X ⟶ Y`, the image of the
pull-back `f^* c` of an integral class is the pull-back of the image of `c`. -/
@[reassoc, elementwise]
theorem singularCohomologyIntCast_naturality {Y : TopCat.{w}} (f : X ⟶ Y) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{w} ℤ)) f n ≫ X.singularCohomologyIntCast K n =
      Y.singularCohomologyIntCast K n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K) f n) := by
  rw [singularCohomologyIntCast_def, singularCohomologyIntCast_def, ← Category.assoc,
    Iso.comp_inv_eq, Category.assoc, Category.assoc,
    singularCohomologyIntChainsIso_hom_naturality, Iso.inv_hom_id_assoc,
    singularCohomologyValueMap_naturality]

/-- The image `Hⁿ(X; ULift ℤ) → Hⁿ(X; K)` as an additive map whose codomain is cohomology over
`K` itself, rather than its restriction of scalars to `ℤ`: so its values can be added to, and
compared with, other classes over `K`, such as the image of `TauCeti.deRhamHom` for `K = ℝ`. -/
def singularCohomologyIntCastAddMonoidHom :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n →+
      X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n :=
  AddMonoidHom.mk' (X.singularCohomologyIntCast K n).hom (map_add _)

/-- The additive form of the image over `K` takes the same values as the image over `K`. -/
theorem singularCohomologyIntCastAddMonoidHom_apply
    (c : X.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n) :
    X.singularCohomologyIntCastAddMonoidHom K n c = (X.singularCohomologyIntCast K n).hom c :=
  (rfl)

variable {X} in
/-- **Naturality of the image over `K`**, in its additive form: for a continuous map
`f : X ⟶ Y`, the image of the pull-back `f^* c` of an integral class is the pull-back of the
image of `c`. -/
theorem singularCohomologyIntCastAddMonoidHom_naturality {Y : TopCat.{w}} (f : X ⟶ Y)
    (c : Y.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) n) :
    X.singularCohomologyIntCastAddMonoidHom K n
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{w} ℤ)) f n c) =
      TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f n
        (Y.singularCohomologyIntCastAddMonoidHom K n c) :=
  singularCohomologyIntCast_naturality_apply K n f c

end TopCat

namespace TauCeti.HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : finrank ℝ E = n)
  {X : Type} [TopologicalSpace X] (K : Type) [CommRing K]

/-- **Evaluation of the image over `K` on a fundamental class**: for an integral class
`c ∈ Hⁿ(X; ULift ℤ)` and `f : N → X` from a compact oriented `n`-manifold, the image of `c` over
`K`, read through integral chains, evaluates on `f_*[N]` to the cast to `K` of `⟨c, f_*[N]⟩`. -/
theorem evalFundamentalClass_singularCohomologyIntCast (f : C(N, X))
    (c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    o.evalFundamentalClass hn (ModuleCat.of ℤ K) f
        (((TopCat.of X).singularCohomologyIntChainsIso K n).hom
          ((TopCat.of X).singularCohomologyIntCast K n c)) =
      ((o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) f c).down : K) := by
  rw [TopCat.singularCohomologyIntCast_comp_singularCohomologyIntChainsIso_hom_apply,
    evalFundamentalClass_singularCohomologyValueMap, ModuleCat.uliftIntCastHom_apply]

/-- **A class with nonzero evaluation has nonzero image**: over a ring `K` of characteristic
zero, if an integral class `c ∈ Hⁿ(X; ULift ℤ)` evaluates to a nonzero integer on `f_*[N]`, for
`f : N → X` from a compact oriented `n`-manifold, then its image in `Hⁿ(X; K)` is not zero. -/
theorem singularCohomologyIntCastAddMonoidHom_ne_zero [CharZero K] (f : C(N, X))
    {c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hc : o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) f c ≠ 0) :
    (TopCat.of X).singularCohomologyIntCastAddMonoidHom K n c ≠ 0 := by
  intro h
  have h0 := o.evalFundamentalClass_singularCohomologyIntCast hn K f c
  rw [← TopCat.singularCohomologyIntCastAddMonoidHom_apply, h] at h0
  refine hc (ULift.ext ?_)
  exact_mod_cast h0.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))

end TauCeti.HomologicalOrientation

end

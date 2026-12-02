/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.IntegralKronecker
import TauCeti.Geometry.Manifold.Topology

/-!
# Evaluation on a fundamental class and change of cochain values

Tau Ceti's `TauCeti.HomologicalOrientation.evalFundamentalClass` evaluates a class of
`Hⁿ(X; M)` on the image `f_*[N]` of the fundamental class of a compact oriented `n`-manifold,
with values in the coefficient module `M`. This file shows that the evaluation commutes with a
change of cochain values `g : M ⟶ M'` (`TopCat.singularCohomologyValueMap`), since the Kronecker
pairing does (`TopCat.singularKronecker_coefficient_naturality`). In particular a class with
values in `ULift ℤ`, such as Tau Ceti's Euler classes, and its image in integral cohomology under
`TopCat.uliftIntegralCohomologyIso` have the same evaluation, read through `ULift.down`.

On a compact connected oriented manifold `N` itself, evaluation on `[N]` is a bijection
`Hⁿ(N; L) → L` for every abelian group `L`, with no injectivity hypothesis on `L` as in Tau Ceti's
`TauCeti.HomologicalOrientation.evalFundamentalClass_id_bijective`. The evaluation factors as the
cap product `c ↦ [N] ⌢ c` into `H₀(N; L)` followed by the augmentation `H₀(N; L) → L`
(`TopCat.singularCap_comp_singularHomology₀ε`). The first map is bijective by Poincaré duality
(`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`), and the second
because a connected manifold is path connected.

## Main results

* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap`:
  `⟨g_* c, f_*[N]⟩ = g ⟨c, f_*[N]⟩`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_uliftIntegralCohomologyIso_hom`: the
  evaluation of the integral class of `c` is the evaluation of `c`, read in `ℤ`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_id_eq_singularHomology₀ε`:
  `⟨c, [N]⟩ = ε([N] ⌢ c)`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_id_bijective'`: for `N` connected and any
  abelian group `L`, `c ↦ ⟨c, [N]⟩` is a bijection `Hⁿ(N; L) → L`, and
  `TauCeti.HomologicalOrientation.evalFundamentalClass_id_injective`: two classes of `Hⁿ(N; L)`
  with the same evaluation on `[N]` are equal.
* `TauCeti.HomologicalOrientation.uliftCupPairing`: for `p + q = n`, the integral cup pairing
  `(a, b) ↦ ⟨a ⌣ b, [N]⟩` on classes with values in `ULift ℤ`, read in `ℤ`; it is Tau Ceti's
  `TauCeti.HomologicalOrientation.cupPairing` through `TopCat.uliftIntegralCohomologyIso`
  (`TauCeti.HomologicalOrientation.uliftCupPairing_eq_cupPairing`), hence symmetric in even
  degree (`TauCeti.HomologicalOrientation.uliftCupPairing_comm`).
* `TauCeti.HomologicalOrientation.evalFundamentalClass_id_singularCup_self_eq_of_singularCap_eq`:
  for classes `a`, `b` with values in `ULift ℤ` and `[N] ⌢ a = [N] ⌢ b`,
  `⟨a ⌣ a, [N]⟩ = ⟨b ⌣ b, [N]⟩`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCup_of_singularCap_eq`: if
  `[N] ⌢ b = f_*[Z]` for a compact oriented `q`-manifold `Z` and `f : Z → N`, then
  `⟨c, f_*[Z]⟩ = ⟨b ⌣ c, [N]⟩` for every class `c` of degree `q`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the Kronecker pairing) and Section 3.3 (fundamental classes, the cap product and
  Poincaré duality, Theorem 3.30).
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped Manifold

namespace TauCeti.HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : finrank ℝ E = n)
  {X : Type} [TopologicalSpace X]

/-- **Evaluation on a fundamental class commutes with a change of cochain values**: for
`g : M ⟶ M'` and `c ∈ Hⁿ(X; M)`, `⟨g_* c, f_*[N]⟩ = g ⟨c, f_*[N]⟩`. -/
theorem evalFundamentalClass_singularCohomologyValueMap {M M' : ModuleCat.{0} ℤ} (g : M ⟶ M')
    (f : C(N, X))
    (c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ M n) :
    o.evalFundamentalClass hn M' f
        ((TopCat.of X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ g n c) =
      g.hom (o.evalFundamentalClass hn M f c) := by
  rw [evalFundamentalClass_apply, evalFundamentalClass_apply,
    TopCat.singularKronecker_coefficient_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- A class `c ∈ Hⁿ(X; ULift ℤ)` and its image in integral cohomology under
`TopCat.uliftIntegralCohomologyIso` have the same evaluation on `f_*[N]`, read in `ℤ`. -/
theorem evalFundamentalClass_uliftIntegralCohomologyIso_hom (f : C(N, X))
    (c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f
        (((TopCat.of X).uliftIntegralCohomologyIso n).hom c) =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) f c).down := by
  rw [TopCat.uliftIntegralCohomologyIso_hom, evalFundamentalClass_singularCohomologyValueMap,
    uliftIntIso_hom_apply]

-- The cap product over `ℤ` uses the `ℤ`-linear monoidal structure of a preadditive category, as in
-- `TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- **Evaluation on the fundamental class through the cap product**: for `c ∈ Hⁿ(N; L)`,
`⟨c, [N]⟩` is the augmentation of the cap product `[N] ⌢ c ∈ H₀(N; L)`. -/
theorem evalFundamentalClass_id_eq_singularHomology₀ε (L : ModuleCat.{0} ℤ)
    (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L n) :
    o.evalFundamentalClass hn L (ContinuousMap.id N) c =
      ((TopCat.of N).singularHomology₀ε L).hom
        (((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ L).hom n 0 n (add_zero n) c).hom
          (o.fundamentalClass hn)) := by
  rw [evalFundamentalClass_apply, mapFundamentalClass_id,
    ← TopCat.singularCap_comp_singularHomology₀ε (TopCat.of N) ℤ n (add_zero n) c,
    ModuleCat.hom_comp]
  -- `fundamentalClass` lives in the homology of the singular simplicial set, the source of the
  -- cap product in `singularHomologyFunctor`; the two agree by definition.
  exact LinearMap.comp_apply _ _ _

/-- **Evaluation on the fundamental class is an isomorphism in top degree.** For a compact
connected oriented `n`-manifold `N` and any abelian group `L`, the map `Hⁿ(N; L) → L`,
`c ↦ ⟨c, [N]⟩`, is bijective. -/
theorem evalFundamentalClass_id_bijective' [ConnectedSpace N] (L : ModuleCat.{0} ℤ) :
    Function.Bijective (o.evalFundamentalClass hn L (ContinuousMap.id N)) := by
  have : PathConnectedSpace N := 𝓘(ℝ, E).pathConnectedSpace N
  have h := (ConcreteCategory.bijective_of_isIso ((TopCat.of N).singularHomology₀ε L)).comp
    (o.bijective_singularCapAddHom_fundamentalClass hn L n 0 (add_zero n))
  convert h using 1
  funext c
  exact (o.evalFundamentalClass_id_eq_singularHomology₀ε hn L c).trans
    (congrArg _ (TopCat.singularCapAddHom_apply ..).symm)

/-- **Classes of top degree are determined by their evaluation on the fundamental class**: on a
compact connected oriented `n`-manifold `N`, two classes of `Hⁿ(N; L)`, for any abelian group `L`,
with the same value on `[N]` are equal. -/
theorem evalFundamentalClass_id_injective [ConnectedSpace N] (L : ModuleCat.{0} ℤ) :
    Function.Injective (o.evalFundamentalClass hn L (ContinuousMap.id N)) :=
  (o.evalFundamentalClass_id_bijective' hn L).1

/-- The **integral cup pairing** on the fundamental class of a compact oriented `n`-manifold
`N`, for `p + q = n`: the bilinear map `(a, b) ↦ ⟨a ⌣ b, [N]⟩ ∈ ℤ` on classes with chain
coefficients and cochain values `ULift ℤ`, the cup product taken along the diagonal
`integralCoeffComul` and the multiplication of `ULift ℤ`, and the value read in `ℤ` through
`ULift.down`.

Tau Ceti's `TauCeti.HomologicalOrientation.cupPairing` is the analogous pairing on
`TopCat.integralCohomology`, whose cochain values are `ℤ` rather than `ULift ℤ`; the two agree
through `TopCat.uliftIntegralCohomologyIso`
(`TauCeti.HomologicalOrientation.uliftCupPairing_eq_cupPairing`). The library's
`TauCeti.HomologicalOrientation.intersectionForm` is the pairing over a ring `k` with
coefficients `𝟙_ (ModuleCat k)`. -/
noncomputable def uliftCupPairing {p q : ℕ} (h : p + q = n) :
    (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) p →ₗ[ℤ]
      (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) q →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun a b ↦ (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
      ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
        p q n h a b)).down)
    (fun a a' b ↦ by simp) (fun c a b ↦ by simp) (fun a b b' ↦ by simp) (fun c a b ↦ by simp)

theorem uliftCupPairing_def {p q : ℕ} (h : p + q = n) :
    o.uliftCupPairing hn h =
      LinearMap.mk₂ ℤ
        (fun a b ↦ (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id N) ((TopCat.of N).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom p q n h a b)).down)
        (fun a a' b ↦ by simp) (fun c a b ↦ by simp) (fun a b b' ↦ by simp)
        (fun c a b ↦ by simp) :=
  (rfl)

/-- The integral cup pairing of `a` and `b` is `⟨a ⌣ b, [N]⟩`, read in `ℤ`. -/
theorem uliftCupPairing_apply {p q : ℕ} (h : p + q = n)
    (a : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    o.uliftCupPairing hn h a b =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b)).down :=
  (rfl)

/-- The integral cup pairing in degree `k`, `k + k = n`, is Tau Ceti's cup pairing
`TauCeti.HomologicalOrientation.cupPairing` of the images of the classes in integral cohomology
under `TopCat.uliftIntegralCohomologyIso`. -/
theorem uliftCupPairing_eq_cupPairing {k : ℕ} (h : k + k = n)
    (a b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k) :
    o.uliftCupPairing hn h a b =
      o.cupPairing hn (ContinuousMap.id N) k h (((TopCat.of N).uliftIntegralCohomologyIso k).hom a)
        (((TopCat.of N).uliftIntegralCohomologyIso k).hom b) := by
  rw [uliftCupPairing_apply, cupPairing_apply, ← TopCat.uliftIntegralCohomologyIso_singularCup,
    evalFundamentalClass_uliftIntegralCohomologyIso_hom]

/-- The integral cup pairing is symmetric in even degree: for `k` even and `k + k = n`,
`⟨a ⌣ b, [N]⟩ = ⟨b ⌣ a, [N]⟩`. -/
theorem uliftCupPairing_comm {k : ℕ} (hk : Even k) (h : k + k = n)
    (a b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k) :
    o.uliftCupPairing hn h a b = o.uliftCupPairing hn h b a := by
  rw [uliftCupPairing_eq_cupPairing, uliftCupPairing_eq_cupPairing]
  exact (o.isSymm_cupPairing hn (ContinuousMap.id N) hk h).eq _ _

/-- **The integral cup square on the fundamental class depends only on the cap product.** For a
compact oriented `n`-manifold `N` and classes `a`, `b` of degree `p`, `p + p = n`, with chain
coefficients and cochain values `ULift ℤ`, if `[N] ⌢ a = [N] ⌢ b` then
`⟨a ⌣ a, [N]⟩ = ⟨b ⌣ b, [N]⟩`, the cup squares taken along the diagonal and the multiplication of
`ULift ℤ`. -/
theorem evalFundamentalClass_id_singularCup_self_eq_of_singularCap_eq {p : ℕ} (h : p + p = n)
    {a b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p}
    (hab : ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h a).hom
        (o.fundamentalClass hn) =
      ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p p n h b).hom
        (o.fundamentalClass hn)) :
    o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p p n h a a) =
      o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p p n h b b) := by
  rw [evalFundamentalClass_apply, evalFundamentalClass_apply, mapFundamentalClass_id]
  exact TopCat.singularKronecker_singularCup_self_eq_of_singularCap_eq _ h hab

/-- **Evaluation on a pushed-forward fundamental class as a cup product on `[N]`.** Let `N` be a
compact oriented `n`-manifold, `Z` a compact oriented `q`-manifold, `f : Z → N` continuous, and `b`
a class of degree `p`, `p + q = n`, with chain coefficients and cochain values `ULift ℤ`. If
`[N] ⌢ b = f_*[Z]`, then `⟨c, f_*[Z]⟩ = ⟨b ⌣ c, [N]⟩` for every class `c` of degree `q`, the cup
product taken along the diagonal and the multiplication of `ULift ℤ`. -/
theorem evalFundamentalClass_singularCup_of_singularCap_eq {Z F : Type} [TopologicalSpace Z]
    [T2Space Z] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Z] [CompactSpace Z] {q : ℕ} (oZ : HomologicalOrientation Z F q)
    (hq : finrank ℝ F = q) (f : C(Z, N)) {p : ℕ} (h : p + q = n)
    {b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p}
    (hb : ((TopCat.of N).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p q n h b).hom
        (o.fundamentalClass hn) = oZ.mapFundamentalClass hq f)
    (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    oZ.evalFundamentalClass hq (ModuleCat.of ℤ (ULift.{0} ℤ)) f c =
      o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        ((TopCat.of N).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h b c) := by
  rw [evalFundamentalClass_apply, evalFundamentalClass_apply, mapFundamentalClass_id, ← hb]
  exact (TopCat.singularKronecker_singularCup_integralCoeffComul _ h b c _).symm

end TauCeti.HomologicalOrientation

end

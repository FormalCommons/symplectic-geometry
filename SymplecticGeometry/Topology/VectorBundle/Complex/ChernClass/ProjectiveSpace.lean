/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.EvenIntegralCohomology
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
public import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Tautological
public import SymplecticGeometry.Topology.Algebra.Projectivization
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import SymplecticGeometry.Algebra.Module.IntSMul
import SymplecticGeometry.AlgebraicTopology.Cohomology.ComplSingleton
import SymplecticGeometry.Topology.VectorBundle.Thom.CupEulerClass
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import TauCeti.Algebra.DirectSum.Pow

/-!
# The hyperplane class and the cohomology ring of a complex projective space

For a complex normed space `V`, the hyperplane class `h ∈ H²(ℙ ℂ V; ℤ)` is minus the Euler class
of the tautological line `Projectivization.Tautological ℂ V`, read in integral cohomology through
`TopCat.uliftIntegralCohomologyIso`: it is the first Chern class of the dual of the tautological
line, in the normalization of Bott–Tu, §20. When `finrank ℂ V = n + 1`, the even integral
cohomology ring of `ℙ ℂ V` is `ℤ[X] ⧸ (X ^ (n + 1))`, with `X` going to `h`.

## Main definitions and results

* `Projectivization.integralHyperplaneClass V`: the hyperplane class, with
  `integralHyperplaneClass_def`. Tau Ceti's `Projectivization.hyperplaneClass n` is the class of
  `ℙ ℂ (Fin (n + 1) → ℂ)` in cohomology with `ULift ℤ` coefficients, as the first Chern class of
  `twistCore 1`; this one is defined for every `V`, with values in `integralCohomology`.
* `Projectivization.integralHyperplaneClass_map`: the map of projective spaces induced by an
  injective linear map `f : V →ₗ[ℂ] W`, with `V` finite-dimensional, pulls the hyperplane class of
  `W` back to that of `V`. The tautological line of `V` is the pull-back of that of `W` by the
  fibrewise isomorphisms `Projectivization.tautologicalMapEquiv`, so this is the naturality of the
  Euler class, `TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise`, together with
  that of `TopCat.uliftIntegralCohomologyIso`.
* `Projectivization.bijective_zsmul_integralHyperplaneClass_pow`: for `k ≤ n`, `m ↦ m • h ^ k` is a
  bijection `ℤ → H^{2k}(ℙ ℂ V; ℤ)`.
* `Projectivization.bijective_zsmul_integralHyperplaneClass` and
  `Projectivization.exists_eq_zsmul_integralHyperplaneClass`: in degree two, `m ↦ m • h` is a
  bijection `ℤ → H²(ℙ ℂ V; ℤ)` for `n ≥ 1`, and for every `n` each class of `H²(ℙ ℂ V; ℤ)` is a
  multiple of `h`.
* `Projectivization.free_integralCohomology`: `Hᵐ(ℙ ℂ V; ℤ)` is a free `ℤ`-module for every `m`.
* `Projectivization.integralHyperplaneClass_pow_eq_zero`: `h ^ (n + 1) = 0`, and
  `Projectivization.evenIntegralCohomologyMap_integralHyperplaneClass_pow_eq_zero`: so
  `(f^* h) ^ (n + 1) = 0` for every continuous map `f : X → ℙ ℂ V`.
* `Projectivization.surjective_aeval_integralHyperplaneClass`: every even class is some `p(h)`, for
  `p ∈ ℤ[X]`, by Tau Ceti's `DirectSum.surjective_aeval_of_one`.
* `Projectivization.evenIntegralCohomologyEquiv`: the ring isomorphism
  `ℤ[X] ⧸ (X ^ (n + 1)) ≃+* ⨁ k, H^{2k}(ℙ ℂ V; ℤ)`, Tau Ceti's
  `DirectSum.truncatedPolynomialAlgEquiv` for the graded `ℤ`-algebra
  `TopCat.EvenIntegralCohomology.gAlgebra`, with `evenIntegralCohomologyEquiv_mk` and
  `evenIntegralCohomologyEquiv_mk_X`.
* `Projectivization.aeval_integralHyperplaneClass_eq_zero_iff`: so `p(h) = 0` exactly when
  `X ^ (n + 1)` divides `p`.

The powers of `h` are taken in `TopCat.EvenIntegralCohomology`, with `h` in the summand of index
`1`, and `h ^ k` read in the summand of index `k`, of degree `2k`.

## Proof

The argument is that of Milnor–Stasheff, §14, with the Gysin step in the form of
`TauCeti.bijective_integralCup_complexEulerClass`. The complement of the zero section of the
tautological line is the space of nonzero vectors of `V`
(`Projectivization.tautologicalComplZeroHomeomorph`), whose integral cohomology vanishes in the
degrees `1, …, 2n` (`TauCeti.isZero_singularCohomology_complSingleton_subtype_of_ne`). So cup
product with the Euler class `e`, and so with `h = -e`, is a bijection
`H^{2k}(ℙ ℂ V; ℤ) → H^{2k+2}(ℙ ℂ V; ℤ)` for `k < n`, and induction from `H⁰(ℙ ℂ V; ℤ) = ℤ`
(`TopCat.bijective_zsmul_integralCohomologyOne`) gives the classes `h ^ k`. Above degree `2n`
the cohomology vanishes (`Projectivization.isZero_integralCohomology_of_lt`).

## Implementation notes

The Euler class is that of a line, `r = 0`, of degree `2 * 0 + 2`, which is `2` by computation;
`r := 0` is given explicitly, since otherwise elaborating against the expected degree `2` must
solve `2 * ?r + 2 = 2`, which does not terminate quickly.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §20 (the
  tautological line of a projective space and the class `x = -e(S)`).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14 (the cohomology of complex projective space).
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **hyperplane class** `h ∈ H²(ℙ ℂ V; ℤ)` of a complex projective space: minus the Euler
class of the tautological line, in integral cohomology. Unlike Tau Ceti's
`Projectivization.hyperplaneClass`, it is defined for every complex normed space `V`, with values in
`integralCohomology`. -/
def integralHyperplaneClass : (TopCat.of (ℙ ℂ V)).integralCohomology 2 :=
  -((TopCat.of (ℙ ℂ V)).uliftIntegralCohomologyIso 2).hom
    (complexEulerClass (r := 0) ℂ (Tautological ℂ V) (finrank_self ℂ))

theorem integralHyperplaneClass_def :
    integralHyperplaneClass V = -((TopCat.of (ℙ ℂ V)).uliftIntegralCohomologyIso 2).hom
      (complexEulerClass (r := 0) ℂ (Tautological ℂ V) (finrank_self ℂ)) :=
  (rfl)

variable {V} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ V]

/-- **Naturality of the hyperplane class.** The continuous map `ℙ ℂ V → ℙ ℂ W` induced by an
injective linear map `f : V →ₗ[ℂ] W` pulls the hyperplane class of `W` back to that of `V`. -/
theorem integralHyperplaneClass_map (f : V →ₗ[ℂ] W) (hf : Function.Injective f) :
    TopCat.singularCohomologyMap (TopCat.ofHom (mapContinuousMap f hf)) 2 (integralHyperplaneClass
      W) =
      integralHyperplaneClass V := by
  have h := complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0) (finrank_self ℂ)
    (finrank_self ℂ) (g := mapContinuousMap f hf)
    (continuous_tautologicalMapEquiv f hf (LinearMap.continuous_of_finiteDimensional f))
  rw [integralHyperplaneClass_def, integralHyperplaneClass_def, map_neg, h]
  exact congrArg _ (TopCat.uliftIntegralCohomologyIso_naturality_apply _ 2 _).symm

/-! ### The cohomology ring -/

section Ring

open CategoryTheory Limits Polynomial

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}

/-- The integral cohomology of the nonzero vectors of the tautological line of `ℙ ℂ V`, for
`finrank ℂ V = n + 1`, vanishes in the degrees `m ≠ 0` with `m + 1 ≠ 2n + 2`. -/
private lemma isZero_integralCohomology_zeroSectionCompl (hV : finrank ℂ V = n + 1) {m : ℕ}
    (hm : m ≠ 0) (hmn : m + 1 ≠ 2 * n + 2) :
    IsZero ((TopCat.of (zeroSectionCompl ℂ (Tautological ℂ V))).integralCohomology m) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hV
  have : FiniteDimensional ℝ V := .complexToReal V
  let e : zeroSectionCompl ℂ (Tautological ℂ V) ≃ₜ ({0}ᶜ : Set V) :=
    tautologicalComplZeroHomeomorph ℂ V
  exact (isZero_singularCohomology_complSingleton_subtype_of_ne _ _ (0 : V)
    (SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one hV) hm hmn).of_iso
    ((singularCohomologyFunctor _ ℤ _ m).mapIso (TopCat.isoOfHomeo e.symm).op)

/-- **The integral cohomology of `ℙ ℂ V` in degree `2k ≤ 2n`** is free on the `k`-th power of
the hyperplane class, for `finrank ℂ V = n + 1`: `m ↦ m • h ^ k` is a bijection from `ℤ` onto
`H^{2k}(ℙ ℂ V; ℤ)`, the power taken in the even integral cohomology ring and read in degree
`2k`. -/
theorem bijective_zsmul_integralHyperplaneClass_pow (hV : finrank ℂ V = n + 1) {k : ℕ}
    (hk : k ≤ n) :
    Function.Bijective fun m : ℤ ↦
      m • ((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V) ^ k) k := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  induction k with
  | zero =>
    simp only [pow_zero, ← TopCat.evenIntegralCohomologyOf_one, DirectSum.of_eq_same]
    exact TopCat.bijective_zsmul_integralCohomologyOne _
  | succ k ih =>
    -- Cup product with `h = -e` is bijective by the Gysin step for the tautological line.
    have hcup : Function.Bijective fun a : (TopCat.of (ℙ ℂ V)).integralCohomology (2 * k) ↦
        (TopCat.of (ℙ ℂ V)).integralCup (2 * k) (2 * 1) (2 * (k + 1)) (by ring) a
          (integralHyperplaneClass V) := by
      have he := bijective_integralCup_complexEulerClass (r := 0) (E := Tautological ℂ V)
        (finrank_self ℂ) (p := 2 * k) (l := 2 * k + 1) (m := 2 * (k + 1)) (by ring) (by ring)
        (isZero_integralCohomology_zeroSectionCompl hV (by omega) (by omega))
        (isZero_integralCohomology_zeroSectionCompl hV (by omega) (by omega))
      simp only [integralHyperplaneClass_def, map_neg]
      exact (Equiv.neg _).bijective.comp he
    simp only [TopCat.evenIntegralCohomologyOf_pow_succ_apply]
    convert hcup.comp (ih (by omega)) using 1
    funext m
    simp only [Function.comp_apply, map_zsmul, LinearMap.zsmul_apply]

/-- **The integral cohomology of `ℙ ℂ V` in degree two**, for `finrank ℂ V = n + 1` with
`n ≥ 1`, is free on the hyperplane class: `m ↦ m • h` is a bijection from `ℤ` onto
`H²(ℙ ℂ V; ℤ)`. -/
theorem bijective_zsmul_integralHyperplaneClass (hV : finrank ℂ V = n + 1) (hn : 0 < n) :
    Function.Bijective fun m : ℤ ↦ m • integralHyperplaneClass V := by
  simpa only [pow_one, DirectSum.of_eq_same] using bijective_zsmul_integralHyperplaneClass_pow hV hn

/-- Every class of `H²(ℙ ℂ V; ℤ)`, for `finrank ℂ V = n + 1`, is an integer multiple of the
hyperplane class. For `n = 0` the group is zero. -/
theorem exists_eq_zsmul_integralHyperplaneClass (hV : finrank ℂ V = n + 1)
    (y : (TopCat.of (ℙ ℂ V)).integralCohomology 2) : ∃ m : ℤ, y = m • integralHyperplaneClass V :=
      by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := ModuleCat.subsingleton_of_isZero (isZero_integralCohomology_of_lt hV (m := 2)
      (by omega))
    exact ⟨0, Subsingleton.elim _ _⟩
  · exact ((bijective_zsmul_integralHyperplaneClass hV hn).2 y).imp fun _ h ↦ h.symm

/-- The integral cohomology of `ℙ ℂ V`, for `finrank ℂ V = n + 1`, is a free `ℤ`-module in every
degree. -/
theorem free_integralCohomology (hV : finrank ℂ V = n + 1) (m : ℕ) :
    Module.Free ℤ ((TopCat.of (ℙ ℂ V)).integralCohomology m) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm
  · rw [← two_mul]
    by_cases hk : k ≤ n
    · refine Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _
        (((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V) ^ k) k)) ?_)
      convert bijective_zsmul_integralHyperplaneClass_pow hV hk using 1
      funext m
      -- The two sides use the `ℤ`-action of the module structure and that of the group structure.
      exact int_smul_eq_zsmul _ _ _
    · have := ModuleCat.subsingleton_of_isZero (isZero_integralCohomology_of_lt hV (m := 2 * k)
        (by omega))
      infer_instance
  · have := ModuleCat.subsingleton_of_isZero (isZero_integralCohomology_of_odd hV hm)
    infer_instance

/-- **The hyperplane class of `ℙ ℂ V` is nilpotent**: `h ^ (n + 1) = 0` in the even integral
cohomology ring, for `finrank ℂ V = n + 1`. -/
theorem integralHyperplaneClass_pow_eq_zero (hV : finrank ℂ V = n + 1) :
    (TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V) ^ (n + 1) = 0 := by
  have := ModuleCat.subsingleton_of_isZero (isZero_integralCohomology_of_lt hV (m := 2 * (n + 1))
    (by omega))
  rw [DirectSum.of_one_pow_eq_of_apply, Subsingleton.elim
    (((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V) ^ (n + 1)) (n +
      1)) 0,
    map_zero]

/-- The pull-back of the hyperplane class of `ℙ ℂ V` along a continuous map `f : X → ℙ ℂ V` is
nilpotent: `(f^* h) ^ (n + 1) = 0` in the even integral cohomology ring of `X`, for
`finrank ℂ V = n + 1`. -/
theorem evenIntegralCohomologyMap_integralHyperplaneClass_pow_eq_zero {X : Type}
    [TopologicalSpace X]
    (hV : finrank ℂ V = n + 1) (f : C(X, ℙ ℂ V)) :
    TopCat.evenIntegralCohomologyMap (TopCat.ofHom f)
        ((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V)) ^ (n + 1) = 0
          := by
  rw [← map_pow, integralHyperplaneClass_pow_eq_zero hV, map_zero]

/-- Every class in the even integral cohomology ring of `ℙ ℂ V` is a polynomial in the hyperplane
class, for `finrank ℂ V = n + 1`. -/
theorem surjective_aeval_integralHyperplaneClass (hV : finrank ℂ V = n + 1) :
    Function.Surjective
      (aeval (R := ℤ) ((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V)))
        := by
  let := TopCat.EvenIntegralCohomology.gAlgebra (TopCat.of (ℙ ℂ V))
  -- Tau Ceti's lemma uses the `ℤ`-algebra structure that `gAlgebra` induces, which is the
  -- default one since `Algebra ℤ` is a subsingleton.
  rw [Subsingleton.elim (Ring.toIntAlgebra _) (DirectSum.instAlgebra ℤ _)]
  refine DirectSum.surjective_aeval_of_one fun d ↦ ?_
  rcases le_or_gt d n with hd | hd
  · refine eq_top_iff.2 fun y _ ↦ Submodule.mem_span_singleton.2 ?_
    obtain ⟨m, hm⟩ := (bijective_zsmul_integralHyperplaneClass_pow hV hd).2 y
    -- The span is taken for the `ℤ`-action of the module structure, `hm` uses that of the group.
    exact ⟨m, (int_smul_eq_zsmul _ _ _).trans hm⟩
  · have := ModuleCat.subsingleton_of_isZero (isZero_integralCohomology_of_lt hV (m := 2 * d)
      (by omega))
    exact Subsingleton.elim _ _

/-- **The integral cohomology ring of `ℂPⁿ`.** For `finrank ℂ V = n + 1`, the even integral
cohomology ring of `ℙ ℂ V` is `ℤ[X] ⧸ (X ^ (n + 1))`, with `X` sent to the hyperplane class. -/
def evenIntegralCohomologyEquiv (hV : finrank ℂ V = n + 1) :
    ℤ[X] ⧸ Ideal.span {(X ^ (n + 1) : ℤ[X])} ≃+* (TopCat.of (ℙ ℂ V)).EvenIntegralCohomology :=
  letI := TopCat.EvenIntegralCohomology.gAlgebra (TopCat.of (ℙ ℂ V))
  RingEquiv.ofClass <| DirectSum.truncatedPolynomialAlgEquiv (by
      -- Tau Ceti's hypothesis uses the `ℤ`-algebra structure that `gAlgebra` induces, which is
      -- the default one since `Algebra ℤ` is a subsingleton.
      rw [Subsingleton.elim (DirectSum.instAlgebra ℤ _) (Ring.toIntAlgebra _)]
      exact surjective_aeval_integralHyperplaneClass hV)
    (integralHyperplaneClass_pow_eq_zero hV) (by
      intro d hd m₁ m₂ h
      -- Tau Ceti's hypothesis uses the `ℤ`-action of the module structure, the bijection that of
      -- the group.
      exact (bijective_zsmul_integralHyperplaneClass_pow hV hd).1 <|
        (int_smul_eq_zsmul _ _ _).symm.trans (h.trans (int_smul_eq_zsmul _ _ _)))

/-- `Projectivization.evenIntegralCohomologyEquiv` sends the class of a polynomial `p` to `p`
evaluated at the hyperplane class. -/
@[simp]
theorem evenIntegralCohomologyEquiv_mk (hV : finrank ℂ V = n + 1) (p : ℤ[X]) :
    evenIntegralCohomologyEquiv hV (Ideal.Quotient.mk (Ideal.span {(X ^ (n + 1) : ℤ[X])}) p) =
      aeval ((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V)) p := by
  let := TopCat.EvenIntegralCohomology.gAlgebra (TopCat.of (ℙ ℂ V))
  -- Tau Ceti's lemma uses the `ℤ`-algebra structure that `gAlgebra` induces, which is the
  -- default one since `Algebra ℤ` is a subsingleton.
  rw [evenIntegralCohomologyEquiv, RingEquiv.coe_ofClass,
    Subsingleton.elim (Ring.toIntAlgebra _) (DirectSum.instAlgebra ℤ _)]
  exact DirectSum.truncatedPolynomialAlgEquiv_mk _ _ _ p

/-- `Projectivization.evenIntegralCohomologyEquiv` sends `X` to the hyperplane class. -/
theorem evenIntegralCohomologyEquiv_mk_X (hV : finrank ℂ V = n + 1) :
    evenIntegralCohomologyEquiv hV (Ideal.Quotient.mk (Ideal.span {(X ^ (n + 1) : ℤ[X])}) X) =
      (TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V) := by
  rw [evenIntegralCohomologyEquiv_mk, aeval_X]

/-- A polynomial with integer coefficients vanishes at the hyperplane class exactly when it is a
multiple of `X ^ (n + 1)`. -/
theorem aeval_integralHyperplaneClass_eq_zero_iff (hV : finrank ℂ V = n + 1) (p : ℤ[X]) :
    aeval ((TopCat.of (ℙ ℂ V)).evenIntegralCohomologyOf 1 (integralHyperplaneClass V)) p = 0 ↔
      X ^ (n + 1) ∣ p := by
  rw [← evenIntegralCohomologyEquiv_mk hV,
    map_eq_zero_iff _ (evenIntegralCohomologyEquiv hV).injective,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end Ring

end Projectivization

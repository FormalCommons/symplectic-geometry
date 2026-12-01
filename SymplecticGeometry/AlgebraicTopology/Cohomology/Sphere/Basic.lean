/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# Cohomology of spheres away from and in the top degree

Let `E` be a real normed space of dimension `n + 1`. The unit sphere of `E` has vanishing integral
cohomology `H^q(S^n; ℤ)` in every degree `q` other than `0` and `n`
(`TopCat.isZero_integralCohomology_sphere_of_ne`). This is Tau Ceti's
`ContinuousMap.HomotopyEquiv.isZero_singularCohomology_of_sphere_of_ne`, applied to the identity
of the unit sphere of `E` and carried to the integral cohomology `TopCat.integralCohomology` by
`TopCat.integralCohomologyEquiv`.

It also shows that, over a commutative ring `k` and with values in a `k`-module `M`, a class of
`Hⁿ⁺¹(Sⁿ⁺¹; M)` vanishes exactly when its Kronecker pairing with Tau Ceti's generator
`TauCeti.singularHomologyTopCatSphereGenerator` of `Hₙ₊₁(Sⁿ⁺¹; k)` vanishes
(`TopCat.singularKronecker_singularHomologyTopCatSphereGenerator_eq_zero_iff`), since that pairing
is the linear equivalence `TauCeti.singularCohomologyTopCatSphereEquiv`. For integral cohomology
`Hᵈ⁺¹(Sᵈ⁺¹; ℤ)` and the integral Kronecker pairing `TopCat.integralKronecker`, this reads
`⟨c, [Sᵈ⁺¹]⟩ = 0 ↔ c = 0`
(`TopCat.integralKronecker_singularHomologyTopCatSphereGenerator_eq_zero_iff`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2 (the cohomology of
  spheres).
-/

public section

open CategoryTheory Limits MonoidalCategory Module

namespace TopCat

/-- **The integral cohomology of a sphere vanishes away from degrees `0` and `n`.** For a real
normed space `E` of dimension `n + 1`, `H^q(S^n; ℤ) = 0` for the unit sphere `S^n` of `E` and every
`q ≠ 0, n`. -/
theorem isZero_integralCohomology_sphere_of_ne {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n q : ℕ} (hE : finrank ℝ E = n + 1) (hq₀ : q ≠ 0) (hq : q ≠ n) :
    IsZero ((TopCat.of (Metric.sphere (0 : E) 1)).integralCohomology q) := by
  have hz := (ContinuousMap.HomotopyEquiv.refl (Metric.sphere (0 : E) 1)
    ).isZero_singularCohomology_of_sphere_of_ne ℤ (𝟙_ (ModuleCat.{0} ℤ)) hE hq₀ hq
  have : Subsingleton ((TopCat.of (Metric.sphere (0 : E) 1)).integralCohomology q) :=
    ((TopCat.of (Metric.sphere (0 : E) 1)).integralCohomologyEquiv q).toEquiv.subsingleton_congr.2
      (ModuleCat.subsingleton_of_isZero hz)
  exact ModuleCat.isZero_of_subsingleton _

/-- A class `α ∈ Hⁿ⁺¹(Sⁿ⁺¹; M)` is zero if and only if its Kronecker pairing with the generator
of `Hₙ₊₁(Sⁿ⁺¹; k)` is zero. -/
theorem singularKronecker_singularHomologyTopCatSphereGenerator_eq_zero_iff
    {k : Type} [CommRing k] (M : ModuleCat.{0} k) (n : ℕ)
    (α : (TopCat.sphere.{0} (n + 1)).singularCohomology (ModuleCat.of k k) k M (n + 1)) :
    (TopCat.sphere (n + 1)).singularKronecker k (n + 1) α
      (TauCeti.singularHomologyTopCatSphereGenerator k n) = 0 ↔ α = 0 := by
  rw [← TauCeti.singularCohomologyTopCatSphereEquiv_apply]
  exact LinearEquiv.map_eq_zero_iff _

/-- A class `c ∈ Hᵈ⁺¹(Sᵈ⁺¹; ℤ)` of integral cohomology is zero if and only if its integral
Kronecker pairing `TopCat.integralKronecker` with the generator of `H_{d+1}(Sᵈ⁺¹; ℤ)` is zero. -/
theorem integralKronecker_singularHomologyTopCatSphereGenerator_eq_zero_iff (d : ℕ)
    (c : (TopCat.sphere.{0} (d + 1)).integralCohomology (d + 1)) :
    (TopCat.sphere (d + 1)).integralKronecker (d + 1) c
      (TauCeti.singularHomologyTopCatSphereGenerator ℤ d) = 0 ↔ c = 0 := by
  rw [integralKronecker_apply,
    ← ((TopCat.sphere (d + 1)).integralCohomologyEquiv (d + 1)).map_eq_zero_iff]
  exact singularKronecker_singularHomologyTopCatSphereGenerator_eq_zero_iff _ d _

end TopCat

end

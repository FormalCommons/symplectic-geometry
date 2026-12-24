/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Period

/-!
# Periods of closed forms on the group of the singular homology functor

Tau Ceti's `TauCeti.closedFormHomologyPeriod φ`, the periods `H_p(M; ℤ) →+ ℝ` of a closed smooth
real `p`-form `φ`, has as domain the homology of `singularChains ℤ`. Tau Ceti's Hurewicz,
spherical and torus classes lie in `H_p(M; ℤ)` written as the group of
`AlgebraicTopology.singularHomologyFunctor`, which is the same group only once the functor is
unfolded, so that rewriting with `map_zero`, `map_neg` or `map_sum` does not match on them. This
file states the period as an additive map on that group.

## Main definitions

* `TauCeti.closedFormSingularHomologyPeriod`: the period `closedFormHomologyPeriod φ`, as an
  additive map on the group of the singular homology functor, so that `map_zero`, `map_neg` and
  `map_sum` rewrite on classes of that group
  (`TauCeti.closedFormSingularHomologyPeriod_apply`).
-/

public section

open scoped ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {p : ℕ}

/-- The **period of a closed form on integral singular homology**, as an additive map on
`H_p(M; ℤ)` written as the group
`((singularHomologyFunctor (ModuleCat ℤ) p).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)` of the
singular homology functor, in which Tau Ceti's Hurewicz and spherical classes lie. It is
`TauCeti.closedFormHomologyPeriod φ`, whose domain is the homology of `singularChains ℤ`, the
same group, by the definition of the singular homology functor. -/
noncomputable def closedFormSingularHomologyPeriod (φ : closedForms I M p) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ℝ :=
  closedFormHomologyPeriod φ

/-- The period `closedFormSingularHomologyPeriod φ` on a class of the group of the singular
homology functor is `TauCeti.closedFormHomologyPeriod φ` on that class, read in the homology of
`singularChains ℤ`. -/
theorem closedFormSingularHomologyPeriod_apply (φ : closedForms I M p)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :
    closedFormSingularHomologyPeriod φ c = closedFormHomologyPeriod φ c :=
  (rfl)

end TauCeti

end

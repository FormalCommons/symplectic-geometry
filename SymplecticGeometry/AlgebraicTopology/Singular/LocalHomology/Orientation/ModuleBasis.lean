/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# The generator of the orientation module through the chart isomorphism

Tau Ceti's `TauCeti.localHomologySingletonLinearEquiv` identifies the top local homology of a
manifold at a point with the ring of coefficients, through the chart isomorphism
`TauCeti.localHomologySingletonIso` followed by an identification of the coefficients with the ring.
Tau Ceti's generator `TauCeti.orientationModuleBasis F ()` of the integral orientation module of a
finite-dimensional real normed space `F` corresponds to `1` under it, for the identity chart. This
file unfolds both, so that later files can compute with them without opening Tau Ceti's
definitions.

## Main results

* `TauCeti.localHomologySingletonLinearEquiv_apply` and
  `TauCeti.localHomologySingletonLinearEquiv_symm_apply`: the identification is the chart
  isomorphism followed by the identification of the coefficients.
* `TauCeti.orientationModuleBasis_eq_localHomologySingletonIso_inv`: the generator of the
  orientation module is the image of `1` under the inverse of the chart isomorphism of the identity
  chart, in every dimension.

Tau Ceti does not expose the definition of `TauCeti.localHomologySingletonLinearEquiv`, so this
file imports its module with `import all` to unfold it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory

universe w

namespace TauCeti

section LinearEquiv

variable {M : Type w} [TopologicalSpace M] [T1Space M] {Λ : Type*} [Ring Λ]
  (N : ModuleCat.{w} Λ) {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : Module.finrank ℝ E = n)
  (eN : N ≃ₗ[Λ] Λ) (x : M)

/-- The identification of the top local homology at `x` with the ring of coefficients is the
chart isomorphism at `x` followed by the identification `eN` of the coefficients. -/
theorem localHomologySingletonLinearEquiv_apply
    (a : (localHomology N ({x} : Set M) n : ModuleCat.{w} Λ)) :
    localHomologySingletonLinearEquiv N hn eN x a =
      eN ((localHomologySingletonIso N (chartAt E x) (mem_chart_source E x) hn).hom a) :=
  (rfl)

/-- The inverse of the identification of the top local homology at `x` with the ring of
coefficients is the inverse of `eN` followed by the inverse of the chart isomorphism at `x`. -/
theorem localHomologySingletonLinearEquiv_symm_apply (c : Λ) :
    (localHomologySingletonLinearEquiv N hn eN x).symm c =
      (localHomologySingletonIso N (chartAt E x) (mem_chart_source E x) hn).inv (eN.symm c) :=
  (rfl)

end LinearEquiv

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The generator of the orientation module through the chart isomorphism.** The generator
`TauCeti.orientationModuleBasis F i` of `H_d(F, F ∖ 0; ℤ)`, `d = finrank ℝ F`, is the image of `1`
under the inverse of the chart isomorphism of the identity chart at the origin. -/
theorem orientationModuleBasis_eq_localHomologySingletonIso_inv (i : Unit) :
    orientationModuleBasis F i =
      (localHomologySingletonIso (ModuleCat.of ℤ (ULift.{w} ℤ)) (chartAt F (0 : F))
        (mem_chart_source F 0) rfl).inv 1 := by
  rw [← LinearEquiv.symm_apply_apply (localHomologySingletonLinearEquiv
      (ModuleCat.of ℤ (ULift.{w} ℤ)) rfl ULift.moduleEquiv (0 : F)) (orientationModuleBasis F i),
    localHomologySingletonLinearEquiv_orientationModuleBasis,
    localHomologySingletonLinearEquiv_symm_apply]
  rw [show (ULift.moduleEquiv (R := ℤ)).symm (1 : ℤ) = (1 : ULift.{w} ℤ) by
    rw [LinearEquiv.symm_apply_eq, ULift.moduleEquiv_apply, ULift.one_down]]

end TauCeti

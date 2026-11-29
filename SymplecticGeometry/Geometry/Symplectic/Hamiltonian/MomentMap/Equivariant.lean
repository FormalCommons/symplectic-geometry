/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

/-!
# The form on fundamental vector fields of an equivariant moment map

For a coadjoint-equivariant moment map `μ` of a smooth action of a Lie group `G` on `(M, σ)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), the form evaluated on two fundamental vector
fields is the moment map evaluated on their bracket: `σ_x(X_ξ, X_η) = μ x ⁅ξ, η⁆`. This is the
vanishing of the moment cocycle
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero` and
`TauCeti.SmoothTwoForm.momentCocycle_eq_zero_iff`), read for the infinitesimal action by
fundamental vector fields. The proof is the step `horbit` of the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField`, which derives
the same identity from the vanishing of the cocycle at one point.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eval₂_fundamentalVectorField`:
  `σ_x(X_ξ, X_η) = μ x ⁅ξ, η⁆`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Infinitesimal equivariance on fundamental vector fields.** For a coadjoint-equivariant
moment map `μ` of the action of `G` on `(M, σ)`, the form at `x` on the fundamental vector fields
of `ξ` and `η` is `μ x ⁅ξ, η⁆`. -/
theorem eval₂_fundamentalVectorField (h : σ.IsEquivariantMomentMap μ) (x : M)
    (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂ σ x (fundamentalVectorField I' ξ x)
        (fundamentalVectorField I' η x) =
      μ x ⁅ξ, η⁆ := by
  simpa only [InfinitesimalAction.fundamental_apply] using
    momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero x) ξ η

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap

end

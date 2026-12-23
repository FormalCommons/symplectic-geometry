/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Topology.VectorBundle.Complex.ChernCocycle

/-!
# The Chern transgression of a tame almost complex structure

For a complex vector bundle `F` over `M`, Tau Ceti's `TauCeti.freeLoopClutchingNumberHom G F γ`
sends a loop of free loops at `γ : C(Circle, M)` to the clutching number of `F` on the torus that
it sweeps out. This file shows that, for the tangent bundle of a manifold made complex by an almost
complex structure tamed by a two-form `σ`, this map does not depend on the tame structure:

* `TauCeti.SmoothTwoForm.Tames.freeLoopClutchingNumberHom_eq`: two almost complex structures tamed
  by `σ` have the same Chern transgression `π₁(𝓛M, γ) → ℤ`, for any complex models and any
  smoothness levels.

It is Tau Ceti's `TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq`, read on the tori
`TauCeti.freeLoopTorusCube Λ` of loops of free loops.
-/

public section

open Module
open scoped ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J K : SmoothAlmostComplexStructure I M}
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **Independence of the tame almost complex structure, on loops of free loops.** If `J` and `K`
are both tamed by `σ`, the tangent bundles `(TM, J)` and `(TM, K)` have the same Chern
transgression `π₁(𝓛M, γ) → ℤ` at every free loop `γ`, for any complex model fibres `G` and `G'`
and any smoothness levels `n` and `m` at which `J` and `K` are regarded. -/
theorem Tames.freeLoopClutchingNumberHom_eq (hJ : σ.Tames J) (hK : σ.Tames K) (n m : ℕ∞)
    (γ : C(Circle, M)) :
    freeLoopClutchingNumberHom G' (K.toContMDiff m).toContinuousComplexStructure.Fiber γ =
      freeLoopClutchingNumberHom G (J.toContMDiff n).toContinuousComplexStructure.Fiber γ := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨Λ, rfl⟩ := Quotient.exists_rep a
  rw [freeLoopClutchingNumberHom_ofMul_mk, freeLoopClutchingNumberHom_ofMul_mk]
  exact Tames.torusClutchingNumber_eq G G' hJ hK n m _ (freeLoopTorusCube_right_eq_left Λ)
    fun s ↦ (freeLoopTorusCube_top Λ s).trans (freeLoopTorusCube_bottom Λ s).symm

end TauCeti.SmoothTwoForm

end

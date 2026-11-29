/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of homotopic paths through a covering map

Through a covering map, homotopic paths that lift from the same point lift to paths with the same
end. This is the homotopy invariance of the monodromy of a covering map, read on lifts of paths.

## Main results

* `IsCoveringMap.lift_apply_one_eq_of_homotopic`: lifts from one point of two homotopic paths end
  at the same point.
* `IsCoveringMap.not_homotopic_refl_of_lift`: a loop that lifts to a path with distinct ends is
  not homotopic to the constant loop.

Both follow from Mathlib's `IsCoveringMap.monodromy_eq_apply_one`.
-/

public section

open scoped unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Homotopic paths have lifts with the same end.** If `γ₀` and `γ₁` are homotopic paths from
`x` to `y` that lift through a covering map `p` to paths `Γ₀` from `e` to `e₀` and `Γ₁` from `e`
to `e₁`, then `e₀ = e₁`. -/
theorem lift_apply_one_eq_of_homotopic (hp : IsCoveringMap p) {x y : X} {γ₀ γ₁ : Path x y}
    {e e₀ e₁ : E} (Γ₀ : Path e e₀) (Γ₁ : Path e e₁) (hΓ₀ : ∀ t, p (Γ₀ t) = γ₀ t)
    (hΓ₁ : ∀ t, p (Γ₁ t) = γ₁ t) (H : γ₀.Homotopic γ₁) : e₀ = e₁ := by
  have hx : p e = x := by rw [← Γ₀.source, hΓ₀, γ₀.source]
  have h₀ := hp.monodromy_eq_apply_one (γ := γ₀) (e := ⟨e, hx⟩) (Γ := Γ₀.toContinuousMap)
    (funext hΓ₀) Γ₀.source
  have h₁ := hp.monodromy_eq_apply_one (γ := γ₁) (e := ⟨e, hx⟩) (Γ := Γ₁.toContinuousMap)
    (funext hΓ₁) Γ₁.source
  rw [Path.Homotopic.Quotient.eq.2 H] at h₀
  simpa using h₀.symm.trans h₁

/-- **A loop with a lift that does not close up is not null-homotopic.** If a loop `γ` at `x`
lifts through a covering map `p` to a path from `e` to `e' ≠ e`, then `γ` is not homotopic to the
constant loop at `x`. -/
theorem not_homotopic_refl_of_lift (hp : IsCoveringMap p) {x : X} {γ : Path x x} {e e' : E}
    (Γ : Path e e') (hΓ : ∀ t, p (Γ t) = γ t) (he : e' ≠ e) :
    ¬ γ.Homotopic (Path.refl x) := fun H ↦
  he (hp.lift_apply_one_eq_of_homotopic Γ (Path.refl e) hΓ (fun _ ↦ by simpa using hΓ 0) H)

end IsCoveringMap

end

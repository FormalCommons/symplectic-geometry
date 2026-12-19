/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.Flow.Diffeomorph

/-!
# Points with a forward integral curve

For a vector field `v` on a manifold `M` with model `I`, `SymplecticGeometry.forwardCompleteSet I v`
is the set of points `x` of `M` from which an integral curve of `v` defined for all times `t ≥ 0`
starts: some `γ : ℝ → M` with `γ 0 = x` and `IsMIntegralCurveOn γ v (Ici 0)`. Nothing is assumed
of `v` or `M`.

The skeleton of a Weinstein domain (`SymplecticGeometry.skeleton`) is this set for the
restriction of the Liouville field to the interior.

## Main definitions

* `SymplecticGeometry.forwardCompleteSet I v`: the points from which an integral curve of `v` on
  `[0, ∞)` starts.

## Main results

* `SymplecticGeometry.mem_forwardCompleteSet_iff`: membership, unfolded.
* `SymplecticGeometry.mem_forwardCompleteSet_of_eq_zero`: a zero of `v` lies in the set.
* `IsMIntegralCurveOn.apply_mem_forwardCompleteSet`: the set is invariant
  under the forward motion along integral curves.
* `Diffeomorph.image_forwardCompleteSet`: a diffeomorphism `ψ` that carries `v` to `w` carries the
  set of `v` onto that of `w`, by Tau Ceti's `Diffeomorph.isMIntegralCurveOn_comp_iff`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 9, on integral curves and the naturality of flows.
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The forward-complete set of a vector field `v` on a manifold `M` with model `I`: the points
`x` of `M` from which an integral curve `γ` of `v` defined on `[0, ∞)` starts, with `γ 0 = x`. -/
def forwardCompleteSet (v : (x : M) → TangentSpace I x) : Set M :=
  {x | ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0)}

theorem forwardCompleteSet_def (v : (x : M) → TangentSpace I x) :
    forwardCompleteSet I v = {x | ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0)} :=
  (rfl)

variable {I} {v : (x : M) → TangentSpace I x}

theorem mem_forwardCompleteSet_iff {x : M} :
    x ∈ forwardCompleteSet I v ↔ ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0) :=
  Iff.rfl

/-- The initial point of an integral curve on `[0, ∞)` lies in the forward-complete set. -/
theorem _root_.IsMIntegralCurveOn.zero_mem_forwardCompleteSet {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ v (Ici 0)) : γ 0 ∈ forwardCompleteSet I v :=
  ⟨γ, rfl, hγ⟩

/-- Every point of an integral curve on `[0, ∞)`, at a time `t ≥ 0`, lies in the
forward-complete set: the set is invariant under the forward motion along integral curves. -/
theorem _root_.IsMIntegralCurveOn.apply_mem_forwardCompleteSet {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ v (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ forwardCompleteSet I v := by
  refine ⟨γ ∘ (· + t), by simp, (hγ.comp_add t).mono fun s (hs : 0 ≤ s) ↦ ?_⟩
  exact mem_Ici.2 (add_nonneg hs ht)

/-- A zero of the vector field lies in the forward-complete set, through the constant curve. -/
theorem mem_forwardCompleteSet_of_eq_zero {x : M} (hx : v x = 0) : x ∈ forwardCompleteSet I v :=
  ⟨fun _ ↦ x, rfl, (isMIntegralCurve_const hx).isMIntegralCurveOn _⟩

end SymplecticGeometry

namespace Diffeomorph

open SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} (ψ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
  {v : (x : M) → TangentSpace I x} {w : (y : M') → TangentSpace I' y}

include hn

/-- If `ψ` carries `v` to `w`, a point `x` has an integral curve of `v` on `[0, ∞)` exactly when
`ψ x` has one of `w`. -/
theorem apply_mem_forwardCompleteSet_iff (hvw : ∀ x, mfderiv I I' ψ x (v x) = w (ψ x))
    {x : M} : ψ x ∈ forwardCompleteSet I' w ↔ x ∈ forwardCompleteSet I v := by
  refine ⟨fun ⟨γ, hγ0, hγ⟩ ↦ ⟨ψ.symm ∘ γ, by simp [hγ0], ?_⟩, fun ⟨γ, hγ0, hγ⟩ ↦
    ⟨ψ ∘ γ, by simp [hγ0], (ψ.isMIntegralCurveOn_comp_iff hn hvw).2 hγ⟩⟩
  rw [← ψ.isMIntegralCurveOn_comp_iff hn hvw]
  convert hγ using 1
  funext t
  simp

/-- **A diffeomorphism carries forward-complete sets onto each other.** If `ψ` carries the vector
field `v` to `w`, the image under `ψ` of the forward-complete set of `v` is that of `w`. -/
theorem image_forwardCompleteSet (hvw : ∀ x, mfderiv I I' ψ x (v x) = w (ψ x)) :
    ψ '' forwardCompleteSet I v = forwardCompleteSet I' w := by
  ext y
  rw [ψ.image_eq_preimage_symm, mem_preimage, ← ψ.apply_mem_forwardCompleteSet_iff hn hvw,
    ψ.apply_symm_apply]

end Diffeomorph

end

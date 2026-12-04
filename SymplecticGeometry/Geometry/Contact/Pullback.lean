/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Maps tangent to the kernel of a one-form, near a point

Tau Ceti's `TauCeti.SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap` says that a smooth
map whose tangent vectors all lie in the kernel of a one-form `α` pulls `dα` back to zero. This
file gives the local form of that statement
(`TauCeti.SmoothForm.eventually_eval₂_mextDerivₗ_mfderiv_eq_zero`): if the tangent vectors of a
smooth map `f` lie in `ker α` at the points of a neighbourhood of `x₀`, then `dα` vanishes on each
pair of tangent images `df(v)`, `df(w)` at the points of a neighbourhood of `x₀`. The proof
restricts `f` to an open set where the hypothesis holds, applies Tau Ceti's lemma there, and reads
the pullback at a point by Tau Ceti's `TauCeti.SmoothTwoForm.eval₂_mpullback_comp_subtype_val`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Lemma 8.7
-/

public section

open Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- **`dα` vanishes on the tangent images of a map tangent to `ker α` near a point.** If the
tangent vectors of a smooth map `f` lie in the kernel of a one-form `α` at the points of a
neighbourhood of `x₀`, then at the points of a neighbourhood of `x₀` the two-form `dα` vanishes on
each pair of tangent vectors `df(v)`, `df(w)`. -/
theorem eventually_eval₂_mextDerivₗ_mfderiv_eq_zero {α : SmoothForm J N ℝ 1} {f : M → N}
    (hf : ContMDiff I J ∞ f) {x₀ : M}
    (hfα : ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x, mfderiv I J f x v ∈ α.kerDistribution (f x)) :
    ∀ᶠ x in 𝓝 x₀, ∀ v w : TangentSpace I x, SmoothBundleForm.eval₂ (mextDerivₗ J 1 α) (f x)
      (mfderiv I J f x v) (mfderiv I J f x w) = 0 := by
  obtain ⟨t, hft, ht, hx₀⟩ := eventually_nhds_iff.1 hfα
  let U : Opens M := ⟨t, ht⟩
  have hfU : ContMDiff I J ∞ (f ∘ (Subtype.val : U → M)) := hf.comp contMDiff_subtypeVal
  have hhor : IsHorizontalMap I α.kerDistribution (f ∘ (Subtype.val : U → M)) :=
    isHorizontalMap_iff.2 fun x v ↦ by
      rw [Manifold.mfderiv_comp_subtype_val_apply]
      exact hft x x.property v
  filter_upwards [ht.mem_nhds hx₀] with x hx v w
  rw [← SmoothTwoForm.eval₂_mpullback_comp_subtype_val (U := U) hfU _ ⟨x, hx⟩ v w,
    mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap hfU hhor]
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).trans (by simp)

end TauCeti.SmoothForm

end

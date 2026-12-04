/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# The eventual value of a locally eventually constant sequence of almost complex structures

Let `J : ℕ → SmoothAlmostComplexStructure I M` be a sequence that is eventually constant near
each point: every `x` has a neighbourhood and an index `k₀` such that, on that neighbourhood,
`J k = J k₀` for every `k ≥ k₀` (`IsLocallyEventuallyConst`). Then the pointwise eventual value
of the sequence is again a smooth almost complex structure,
`TauCeti.SmoothAlmostComplexStructure.eventualValue`. Smoothness is local: near `x` the eventual
value is `J k₀`.

Such sequences arise as limits of inductive constructions that, step by step, change an almost
complex structure only outside ever larger sets.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.IsLocallyEventuallyConst`: the sequence is eventually
  constant near each point.
* `TauCeti.SmoothAlmostComplexStructure.eventualValue`: its eventual value.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_eventualValue_of_forall_ge`: at a point
  where the sequence is constant from `k₀` on, the eventual value is `J k` for every `k ≥ k₀`.
* `TauCeti.SmoothAlmostComplexStructure.eventuallyEq_eventualValue`: on a neighbourhood where the
  sequence is constant from `k₀` on, the eventual value agrees with `J k` for every `k ≥ k₀`.
* `TauCeti.SmoothAlmostComplexStructure.eventually_eventuallyEq_eventualValue`: near each point,
  the eventual value agrees with `J k` for all large `k`.
* `TauCeti.SmoothAlmostComplexStructure.eq_eventualValue_iff`: the eventual value is the only
  structure that agrees at each point with all late terms of the sequence.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A sequence `J` of smooth almost complex structures is eventually constant near each point:
every point `x` has a neighbourhood and an index `k₀` such that on that neighbourhood the
endomorphism field of `J k` is that of `J k₀` for every `k ≥ k₀`. -/
def IsLocallyEventuallyConst (J : ℕ → SmoothAlmostComplexStructure I M) : Prop :=
  ∀ x : M, ∃ k₀, ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, (J k).toEndomorphism y = (J k₀).toEndomorphism y

/-- Unfolds `IsLocallyEventuallyConst`. -/
theorem isLocallyEventuallyConst_def (J : ℕ → SmoothAlmostComplexStructure I M) :
    IsLocallyEventuallyConst J ↔
      ∀ x : M, ∃ k₀, ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, (J k).toEndomorphism y = (J k₀).toEndomorphism y :=
  Iff.rfl

/-- A constant sequence is eventually constant near each point. -/
theorem isLocallyEventuallyConst_const (K : SmoothAlmostComplexStructure I M) :
    IsLocallyEventuallyConst fun _ : ℕ ↦ K :=
  fun _ ↦ ⟨0, Eventually.of_forall fun _ _ _ ↦ rfl⟩

variable {J : ℕ → SmoothAlmostComplexStructure I M}

/-- The pointwise eventual value of a locally eventually constant sequence: at `x`, the value of
`J k₀` for an index `k₀` from which the sequence is constant near `x`. -/
private def eventualValueEnd (hJ : IsLocallyEventuallyConst J) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (J (hJ x).choose).toEndomorphism x

private theorem eventualValueEnd_eq {hJ : IsLocallyEventuallyConst J} {x : M} {k₀ : ℕ}
    (h : ∀ k ≥ k₀, (J k).toEndomorphism x = (J k₀).toEndomorphism x) :
    eventualValueEnd hJ x = (J k₀).toEndomorphism x :=
  ((hJ x).choose_spec.self_of_nhds _ (le_max_left _ k₀)).symm.trans (h _ (le_max_right _ k₀))

private theorem contMDiff_eventualValueEnd (hJ : IsLocallyEventuallyConst J) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (eventualValueEnd hJ x) := by
  intro x
  obtain ⟨k₀, hk₀⟩ := hJ x
  refine ((J k₀).toEndomorphism.contMDiff x).congr_of_eventuallyEq ?_
  filter_upwards [hk₀] with y hy
  rw [eventualValueEnd_eq hy]

/-- The eventual value of a sequence `J` of smooth almost complex structures that is eventually
constant near each point: at each point it is the value of `J k` for all large `k`. -/
def eventualValue (J : ℕ → SmoothAlmostComplexStructure I M) (hJ : IsLocallyEventuallyConst J) :
    SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨eventualValueEnd hJ, contMDiff_eventualValueEnd hJ⟩
  square_neg x := (J (hJ x).choose).square_neg x

/-- At a point `x` where the sequence is constant from `k₀` on, the eventual value is `J k` for
every `k ≥ k₀`. -/
theorem toEndomorphism_eventualValue_of_forall_ge (hJ : IsLocallyEventuallyConst J) {x : M}
    {k₀ : ℕ} (h : ∀ k ≥ k₀, (J k).toEndomorphism x = (J k₀).toEndomorphism x) {k : ℕ}
    (hk : k₀ ≤ k) : (eventualValue J hJ).toEndomorphism x = (J k).toEndomorphism x :=
  (eventualValueEnd_eq h).trans (h k hk).symm

/-- At a point `x` where the sequence is constant from `k₀` on, the eventual value is `J k` for
every `k ≥ k₀`, applied to a tangent vector. -/
theorem eventualValue_apply_of_forall_ge (hJ : IsLocallyEventuallyConst J) {x : M} {k₀ : ℕ}
    (h : ∀ k ≥ k₀, (J k).toEndomorphism x = (J k₀).toEndomorphism x) {k : ℕ} (hk : k₀ ≤ k)
    (v : TangentSpace I x) : eventualValue J hJ x v = J k x v :=
  congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v)
    (toEndomorphism_eventualValue_of_forall_ge hJ h hk)

/-- On a neighbourhood of `x` where the sequence is constant from `k₀` on, the eventual value
agrees with `J k` for every `k ≥ k₀`. -/
theorem eventuallyEq_eventualValue (hJ : IsLocallyEventuallyConst J) {x : M} {k₀ : ℕ}
    (h : ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, (J k).toEndomorphism y = (J k₀).toEndomorphism y) {k : ℕ}
    (hk : k₀ ≤ k) :
    ∀ᶠ y in 𝓝 x, (eventualValue J hJ).toEndomorphism y = (J k).toEndomorphism y :=
  h.mono fun _ hy ↦ toEndomorphism_eventualValue_of_forall_ge hJ hy hk

/-- Near each point, the eventual value agrees with `J k` for all large `k`. -/
theorem eventually_eventuallyEq_eventualValue (hJ : IsLocallyEventuallyConst J) (x : M) :
    ∀ᶠ k in atTop,
      ∀ᶠ y in 𝓝 x, (eventualValue J hJ).toEndomorphism y = (J k).toEndomorphism y := by
  obtain ⟨k₀, hk₀⟩ := hJ x
  exact eventually_atTop.2 ⟨k₀, fun _ hk ↦ eventuallyEq_eventualValue hJ hk₀ hk⟩

/-- A smooth almost complex structure is the eventual value of `J` exactly when, at each point,
it agrees with `J k` for all large `k`. -/
theorem eq_eventualValue_iff (hJ : IsLocallyEventuallyConst J)
    (K : SmoothAlmostComplexStructure I M) :
    K = eventualValue J hJ ↔
      ∀ x, ∀ᶠ k in atTop, K.toEndomorphism x = (J k).toEndomorphism x := by
  refine ⟨fun h x ↦ h ▸ (eventually_eventuallyEq_eventualValue hJ x).mono
    fun _ hk ↦ hk.self_of_nhds, fun h ↦ ?_⟩
  apply toEndomorphism_injective
  ext1 x
  obtain ⟨k, hk, hk'⟩ :=
    ((h x).and (eventually_eventuallyEq_eventualValue hJ x)).exists
  exact hk.trans hk'.self_of_nhds.symm

/-- The eventual value of a constant sequence is its value. -/
@[simp]
theorem eventualValue_const (K : SmoothAlmostComplexStructure I M)
    (hK : IsLocallyEventuallyConst fun _ : ℕ ↦ K) :
    eventualValue (fun _ ↦ K) hK = K :=
  ((eq_eventualValue_iff hK K).2 fun _ ↦ Eventually.of_forall fun _ ↦ rfl).symm

end SmoothAlmostComplexStructure

end TauCeti

end

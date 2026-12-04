/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import SymplecticGeometry.Topology.LocallyEventuallyConst
import SymplecticGeometry.Geometry.Manifold.ContMDiff.EventualValue

/-!
# The eventual value of a locally eventually constant sequence of almost complex structures

Let `J : ℕ → SmoothAlmostComplexStructure I M` be a sequence that is eventually constant near
each point: every `x` has a neighbourhood and an index `k₀` such that, on that neighbourhood,
`J k = J k₀` for every `k ≥ k₀` (`IsLocallyEventuallyConst`). Then the pointwise eventual value
of the sequence is again a smooth almost complex structure,
`TauCeti.SmoothAlmostComplexStructure.eventualValue`. Smoothness is local: near `x` the eventual
value is `J k₀`.

Both the predicate and the endomorphism field of the eventual value are the general ones of
`SymplecticGeometry.IsLocallyEventuallyConst` and `SymplecticGeometry.eventualValue`
(`SymplecticGeometry/Topology/LocallyEventuallyConst.lean`), applied to the endomorphism fields
of the `J k`; smoothness is
`SymplecticGeometry.IsLocallyEventuallyConst.contMDiff_totalSpaceMk_eventualValue`. This file adds
the identity `J² = -1` and states the general lemmas for almost complex structures.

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
  SymplecticGeometry.IsLocallyEventuallyConst fun k ↦ ⇑(J k).toEndomorphism

/-- Unfolds `IsLocallyEventuallyConst`. -/
theorem isLocallyEventuallyConst_def (J : ℕ → SmoothAlmostComplexStructure I M) :
    IsLocallyEventuallyConst J ↔
      ∀ x : M, ∃ k₀, ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, (J k).toEndomorphism y = (J k₀).toEndomorphism y :=
  SymplecticGeometry.isLocallyEventuallyConst_def _

/-- A constant sequence is eventually constant near each point. -/
theorem isLocallyEventuallyConst_const (K : SmoothAlmostComplexStructure I M) :
    IsLocallyEventuallyConst fun _ : ℕ ↦ K :=
  SymplecticGeometry.isLocallyEventuallyConst_const _

variable {J : ℕ → SmoothAlmostComplexStructure I M}

/-- A sequence of smooth almost complex structures is eventually constant near each point exactly
when the sequence of its endomorphism fields is. -/
theorem isLocallyEventuallyConst_iff :
    IsLocallyEventuallyConst J ↔
      SymplecticGeometry.IsLocallyEventuallyConst fun k ↦ ⇑(J k).toEndomorphism :=
  Iff.rfl

/-- The eventual value of a sequence `J` of smooth almost complex structures that is eventually
constant near each point: at each point it is the value of `J k` for all large `k`. -/
def eventualValue (J : ℕ → SmoothAlmostComplexStructure I M) (hJ : IsLocallyEventuallyConst J) :
    SmoothAlmostComplexStructure I M where
  toEndomorphism :=
    ⟨SymplecticGeometry.eventualValue fun k ↦ ⇑(J k).toEndomorphism,
      (isLocallyEventuallyConst_iff.1 hJ).contMDiff_totalSpaceMk_eventualValue fun k ↦
        (J k).toEndomorphism.contMDiff⟩
  square_neg x := by
    obtain ⟨k₀, hk₀⟩ := (isLocallyEventuallyConst_def J).1 hJ x
    rw [ContMDiffSection.coeFn_mk,
      SymplecticGeometry.eventualValue_eq_of_forall_ge hk₀.self_of_nhds le_rfl]
    exact (J k₀).square_neg x

/-- The endomorphism field of the eventual value is the eventual value of the endomorphism
fields. -/
@[simp]
theorem coe_toEndomorphism_eventualValue (hJ : IsLocallyEventuallyConst J) :
    ⇑(eventualValue J hJ).toEndomorphism =
      SymplecticGeometry.eventualValue fun k ↦ ⇑(J k).toEndomorphism :=
  ContMDiffSection.coeFn_mk _ _

/-- At a point `x` where the sequence is constant from `k₀` on, the eventual value is `J k` for
every `k ≥ k₀`. -/
theorem toEndomorphism_eventualValue_of_forall_ge (hJ : IsLocallyEventuallyConst J) {x : M}
    {k₀ : ℕ} (h : ∀ k ≥ k₀, (J k).toEndomorphism x = (J k₀).toEndomorphism x) {k : ℕ}
    (hk : k₀ ≤ k) : (eventualValue J hJ).toEndomorphism x = (J k).toEndomorphism x := by
  rw [coe_toEndomorphism_eventualValue]
  exact SymplecticGeometry.eventualValue_eq_of_forall_ge h hk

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
    ∀ᶠ y in 𝓝 x, (eventualValue J hJ).toEndomorphism y = (J k).toEndomorphism y := by
  rw [coe_toEndomorphism_eventualValue]
  exact SymplecticGeometry.eventuallyEq_eventualValue h hk

/-- Near each point, the eventual value agrees with `J k` for all large `k`. -/
theorem eventually_eventuallyEq_eventualValue (hJ : IsLocallyEventuallyConst J) (x : M) :
    ∀ᶠ k in atTop,
      ∀ᶠ y in 𝓝 x, (eventualValue J hJ).toEndomorphism y = (J k).toEndomorphism y := by
  rw [coe_toEndomorphism_eventualValue]
  exact (isLocallyEventuallyConst_iff.1 hJ).eventually_eventuallyEq_eventualValue x

/-- A smooth almost complex structure is the eventual value of `J` exactly when, at each point,
it agrees with `J k` for all large `k`. -/
theorem eq_eventualValue_iff (hJ : IsLocallyEventuallyConst J)
    (K : SmoothAlmostComplexStructure I M) :
    K = eventualValue J hJ ↔
      ∀ x, ∀ᶠ k in atTop, K.toEndomorphism x = (J k).toEndomorphism x := by
  rw [← toEndomorphism_injective.eq_iff, ← ContMDiffSection.coe_injective.eq_iff,
    coe_toEndomorphism_eventualValue]
  exact (isLocallyEventuallyConst_iff.1 hJ).eq_eventualValue_iff _

/-- The eventual value of a constant sequence is its value. -/
@[simp]
theorem eventualValue_const (K : SmoothAlmostComplexStructure I M)
    (hK : IsLocallyEventuallyConst fun _ : ℕ ↦ K) :
    eventualValue (fun _ ↦ K) hK = K :=
  ((eq_eventualValue_iff hK K).2 fun _ ↦ Eventually.of_forall fun _ ↦ rfl).symm

end SmoothAlmostComplexStructure

end TauCeti

end

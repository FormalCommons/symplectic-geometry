/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Compactness.Compact

/-!
# Locally eventually constant sequences and their eventual value

A sequence `f : ℕ → ∀ x, β x` of dependent functions on a topological space is *locally
eventually constant* (`SymplecticGeometry.IsLocallyEventuallyConst`) when every point `x` has a
neighbourhood and an index `k₀` such that, on that neighbourhood, `f k = f k₀` for every
`k ≥ k₀`. Its *eventual value* (`SymplecticGeometry.eventualValue`) is the function whose value at
`x` is the value of `f k x` for all large `k`. The eventual value is defined at every point at
which the sequence `fun k ↦ f k x` is eventually constant, with no topology needed; near each
point of a locally eventually constant sequence it agrees with all late terms, so every local
property that all terms have, such as smoothness, passes to it
(`SymplecticGeometry/Geometry/Manifold/ContMDiff/EventualValue.lean`).

Such sequences are the limits of inductive constructions that, step by step, change a structure
only outside ever larger sets, as in the exhaustion arguments of [CieliebakEliashberg2012].
For smooth forms the library has a limit of the same kind, `TauCeti.SmoothForm.exists_eq_limit`
(`SymplecticGeometry/Geometry/Manifold/DifferentialForm/Exhaustion.lean`). It is stated for an
open cover `V` given in advance, on whose `n`-th set the terms are constant from `n` on, and it
glues the forms over that cover, also controlling the exterior derivative. Here no cover is given:
each point chooses its own neighbourhood and index, and the limit is defined pointwise, so that it
applies to sections and maps of any kind. A sequence as in `exists_eq_limit` is locally
eventually constant, with the sets `V n` as neighbourhoods.

## Main definitions

* `SymplecticGeometry.IsLocallyEventuallyConst`: the sequence is eventually constant near each
  point.
* `SymplecticGeometry.eventualValue`: the pointwise eventual value of a sequence.

## Main results

* `SymplecticGeometry.IsLocallyEventuallyConst.of_forall_apply_eq`: a sequence whose terms no
  longer change on the `k`-th set of an open cover from index `k` on is locally eventually
  constant.
* `SymplecticGeometry.eventualValue_eq_of_eventually`: where the sequence is eventually equal to
  `a`, the eventual value is `a`.
* `SymplecticGeometry.eventuallyEq_eventualValue`: on a neighbourhood where the sequence is
  constant from `k₀` on, the eventual value agrees with `f k` for every `k ≥ k₀`.
* `SymplecticGeometry.IsLocallyEventuallyConst.eventually_eventuallyEq_eventualValue`: near each
  point, the eventual value agrees with `f k` for all large `k`.
* `SymplecticGeometry.IsLocallyEventuallyConst.exists_eventually_nhdsSet`: near each compact set,
  the eventual value agrees with `f k` for every `k` from one index on.
* `SymplecticGeometry.IsLocallyEventuallyConst.eq_eventualValue_iff`: the eventual value is the
  only function that agrees at each point with all late terms of the sequence.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace SymplecticGeometry

variable {X : Type*} {β : X → Type*}

/-- A sequence `f` of dependent functions on a topological space is eventually constant near each
point: every point `x` has a neighbourhood and an index `k₀` such that on that neighbourhood
`f k = f k₀` for every `k ≥ k₀`. -/
def IsLocallyEventuallyConst [TopologicalSpace X] (f : ℕ → ∀ x, β x) : Prop :=
  ∀ x, ∃ k₀, ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, f k y = f k₀ y

/-- Unfolds `IsLocallyEventuallyConst`. -/
theorem isLocallyEventuallyConst_def [TopologicalSpace X] (f : ℕ → ∀ x, β x) :
    IsLocallyEventuallyConst f ↔ ∀ x, ∃ k₀, ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, f k y = f k₀ y :=
  Iff.rfl

/-- A sequence `f` such that `f n = f k` on the open set `U k` whenever `k ≤ n`, for open sets
`U k` that cover the space, is eventually constant near each point. -/
theorem IsLocallyEventuallyConst.of_forall_apply_eq [TopologicalSpace X] {f : ℕ → ∀ x, β x}
    {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k)) (hcov : ∀ x, ∃ k, x ∈ U k)
    (h : ∀ {k n : ℕ}, k ≤ n → ∀ {x : X}, x ∈ U k → f n x = f k x) :
    IsLocallyEventuallyConst f := fun x ↦ by
  obtain ⟨k, hk⟩ := hcov x
  exact ⟨k, Filter.mem_of_superset ((hU k).mem_nhds hk) fun y hy n hn ↦ h hn hy⟩

/-- A constant sequence is eventually constant near each point. -/
theorem isLocallyEventuallyConst_const [TopologicalSpace X] (g : ∀ x, β x) :
    IsLocallyEventuallyConst fun _ : ℕ ↦ g :=
  fun _ ↦ ⟨0, Eventually.of_forall fun _ _ _ ↦ rfl⟩

open Classical in
/-- The eventual value of a sequence `f` of dependent functions: at `x`, the value `f k₀ x` for an
index `k₀` from which `fun k ↦ f k x` is constant, and `f 0 x` if there is none. -/
def eventualValue (f : ℕ → ∀ x, β x) (x : X) : β x :=
  if h : ∃ k₀, ∀ k ≥ k₀, f k x = f k₀ x then f h.choose x else f 0 x

open Classical in
/-- Unfolds `eventualValue`. -/
theorem eventualValue_def (f : ℕ → ∀ x, β x) (x : X) :
    eventualValue f x =
      if h : ∃ k₀, ∀ k ≥ k₀, f k x = f k₀ x then f h.choose x else f 0 x :=
  (rfl)

variable {f : ℕ → ∀ x, β x}

/-- At a point `x` where the sequence is constant from `k₀` on, the eventual value is `f k x` for
every `k ≥ k₀`. -/
theorem eventualValue_eq_of_forall_ge {x : X} {k₀ : ℕ} (h : ∀ k ≥ k₀, f k x = f k₀ x) {k : ℕ}
    (hk : k₀ ≤ k) : eventualValue f x = f k x := by
  rw [eventualValue_def]
  split_ifs with he
  · rw [← he.choose_spec _ (le_max_left _ k₀), h _ (le_max_right _ k₀), h k hk]
  · exact absurd ⟨k₀, h⟩ he

/-- At a point `x` where `f k x = a` for all large `k`, the eventual value is `a`. -/
theorem eventualValue_eq_of_eventually {x : X} {a : β x} (h : ∀ᶠ k in atTop, f k x = a) :
    eventualValue f x = a := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
  exact (eventualValue_eq_of_forall_ge (fun k hk ↦ (hk₀ k hk).trans (hk₀ k₀ le_rfl).symm)
    le_rfl).trans (hk₀ k₀ le_rfl)

/-- The eventual value of a constant sequence is its value. -/
@[simp]
theorem eventualValue_const (g : ∀ x, β x) : eventualValue (fun _ : ℕ ↦ g) = g :=
  funext fun _ ↦ eventualValue_eq_of_eventually (Eventually.of_forall fun _ ↦ rfl)

variable [TopologicalSpace X]

/-- On a neighbourhood of `x` where the sequence is constant from `k₀` on, the eventual value
agrees with `f k` for every `k ≥ k₀`. -/
theorem eventuallyEq_eventualValue {x : X} {k₀ : ℕ}
    (h : ∀ᶠ y in 𝓝 x, ∀ k ≥ k₀, f k y = f k₀ y) {k : ℕ} (hk : k₀ ≤ k) :
    ∀ᶠ y in 𝓝 x, eventualValue f y = f k y :=
  h.mono fun _ hy ↦ eventualValue_eq_of_forall_ge hy hk

namespace IsLocallyEventuallyConst

/-- Near each point, the eventual value of a locally eventually constant sequence agrees with
`f k` for all large `k`. -/
theorem eventually_eventuallyEq_eventualValue (hf : IsLocallyEventuallyConst f) (x : X) :
    ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 x, eventualValue f y = f k y := by
  obtain ⟨k₀, hk₀⟩ := (isLocallyEventuallyConst_def f).1 hf x
  exact eventually_atTop.2 ⟨k₀, fun _ hk ↦ eventuallyEq_eventualValue hk₀ hk⟩

/-- At each point, the eventual value of a locally eventually constant sequence is `f k x` for all
large `k`. -/
theorem eventually_eventualValue_eq (hf : IsLocallyEventuallyConst f) (x : X) :
    ∀ᶠ k in atTop, eventualValue f x = f k x :=
  (hf.eventually_eventuallyEq_eventualValue x).mono fun _ hk ↦ hk.self_of_nhds

/-- For a compact set `K`, there is one index `n` such that, on a neighbourhood of `K`, the
eventual value of a locally eventually constant sequence agrees with `f k` for every `k ≥ n`. -/
theorem exists_eventually_nhdsSet (hf : IsLocallyEventuallyConst f) {K : Set X}
    (hK : IsCompact K) : ∃ n, ∀ᶠ y in 𝓝ˢ K, ∀ k ≥ n, eventualValue f y = f k y := by
  refine hK.induction_on ⟨0, by simp⟩ (fun s t hst ⟨n, hn⟩ ↦ ⟨n, nhdsSet_mono hst hn⟩)
    (fun s t ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨max n m, nhdsSet_union s t ▸ eventually_sup.2
      ⟨hn.mono fun _ hy k hk ↦ hy k (le_of_max_le_left hk),
        hm.mono fun _ hy k hk ↦ hy k (le_of_max_le_right hk)⟩⟩) fun x _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := (isLocallyEventuallyConst_def f).1 hf x
  refine ⟨interior {y | ∀ k ≥ k₀, f k y = f k₀ y},
    mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hk₀), k₀, ?_⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 subset_rfl] with y hy k hk
  exact eventualValue_eq_of_forall_ge (interior_subset hy) hk

/-- A function is the eventual value of a locally eventually constant sequence `f` exactly when,
at each point, it agrees with `f k` for all large `k`. -/
theorem eq_eventualValue_iff (hf : IsLocallyEventuallyConst f) (g : ∀ x, β x) :
    g = eventualValue f ↔ ∀ x, ∀ᶠ k in atTop, g x = f k x :=
  ⟨fun h x ↦ h ▸ hf.eventually_eventualValue_eq x,
    fun h ↦ funext fun x ↦ (eventualValue_eq_of_eventually ((h x).mono fun _ ↦ Eq.symm)).symm⟩

end IsLocallyEventuallyConst

end SymplecticGeometry

end

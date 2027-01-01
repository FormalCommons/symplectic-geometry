/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates

/-!
# Assembling orienting coordinates that keep the given ones

Tau Ceti's `TauCeti.exists_isOrientingCoordinates_of_forall_notMem`
(`TauCeti/Geometry/Manifold/Boundary/EndpointCoordinate.lean`) orients a one-dimensional space `Y`
by coordinates (`TauCeti.IsOrientingCoordinates`) assembled from coordinates `ref z` at the points
`z` of a set `P'` and a coordinate at each point outside `P'`. Its conclusion records a property
of the coordinates only at the points outside `P'`.
`TauCeti.exists_isOrientingCoordinates_and_eq_of_forall_notMem` also records that at each point `x`
of `P'` the assembled coordinate is `ref x` itself, so that the orientation of `Y` restricts on
`P'` to the one that the coordinates `ref` give. Its proof is that of
`TauCeti.exists_isOrientingCoordinates_of_forall_notMem`, which builds the coordinates this way.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Assembling orienting coordinates that keep the given ones.** Let `P'` be a set of points of
a space `Y` carrying coordinates `ref z`, continuous and injective on open neighbourhoods
`Uref z ⊆ P'` of `z`, any two of which order `Y` alike near each common point. If every point
`x ∉ P'` has a coordinate `ψ`, continuous and injective on an open neighbourhood `V` of `x`,
ordering `Y` like `ref z` near each point `z ≠ x` of `V`, which lies in `P'`, and satisfying a
property `Q x ψ`, then `Y` is oriented by coordinates (`TauCeti.IsOrientingCoordinates`) whose
coordinate at each `x ∈ P'` is `ref x`, on the domain `Uref x`, and whose coordinate at each
`x ∉ P'` satisfies `Q x`. -/
theorem exists_isOrientingCoordinates_and_eq_of_forall_notMem {Y : Type*} [TopologicalSpace Y]
    {P' : Set Y} {ref : Y → Y → ℝ} {Uref : Y → Set Y}
    (hUref : ∀ z ∈ P', IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ P' ∧ ContinuousOn (ref z) (Uref z) ∧
      InjOn (ref z) (Uref z))
    (hcoh : ∀ x ∈ P', ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z, (ref x z < ref x w ↔ ref z z < ref z w))
    (Q : Y → (Y → ℝ) → Prop)
    (hend : ∀ x ∉ P', ∃ (V : Set Y) (ψ : Y → ℝ), IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧ (∀ z ∈ V, z ≠ x → z ∈ P' ∧ ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ ref z z < ref z w)) ∧
        Q x ψ) :
    ∃ (U : Y → Set Y) (φ : Y → Y → ℝ), IsOrientingCoordinates U φ ∧
      (∀ x ∈ P', U x = Uref x ∧ φ x = ref x) ∧ ∀ x ∉ P', Q x (φ x) := by
  classical
  choose V ψ hVo hVm hψc hψi hψ hQ using hend
  set U : Y → Set Y := fun x ↦ if hx : x ∈ P' then Uref x else V x hx with hU
  set φ : Y → Y → ℝ := fun x ↦ if hx : x ∈ P' then ref x else ψ x hx with hφ
  have hUP (x : Y) (hx : x ∈ P') : U x = Uref x := by simp only [hU, hx, ↓reduceDIte]
  have hφP (x : Y) (hx : x ∈ P') : φ x = ref x := by simp only [hφ, hx, ↓reduceDIte]
  have hUN (x : Y) (hx : x ∉ P') : U x = V x hx := by simp only [hU, hx, ↓reduceDIte]
  have hφN (x : Y) (hx : x ∉ P') : φ x = ψ x hx := by simp only [hφ, hx, ↓reduceDIte]
  -- Each coordinate orders `Y` like `ref z` near each point `z ∈ P'` of its domain, and the only
  -- point of its domain outside `P'` is the point where it is taken.
  have hcohP (x z : Y) (hz : z ∈ U x) (hzP : z ∈ P') :
      ∀ᶠ w in 𝓝 z, (φ x z < φ x w ↔ ref z z < ref z w) := by
    by_cases hx : x ∈ P'
    · rw [hUP x hx] at hz
      rw [hφP x hx]
      exact hcoh x hx z hz
    · rw [hUN x hx] at hz
      rw [hφN x hx]
      exact (hψ x hx z hz fun hzx ↦ hx (hzx ▸ hzP)).2
  have hnotP (x z : Y) (hz : z ∈ U x) (hzP : z ∉ P') : z = x := by
    by_cases hx : x ∈ P'
    · rw [hUP x hx] at hz
      exact absurd ((hUref x hx).2.2.1 hz) hzP
    · rw [hUN x hx] at hz
      by_contra hzx
      exact hzP (hψ x hx z hz hzx).1
  refine ⟨U, φ, ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y z hz ↦ ?_⟩,
    fun x hx ↦ ⟨hUP x hx, hφP x hx⟩, fun x hx ↦ by rw [hφN x hx]; exact hQ x hx⟩
  · by_cases hx : x ∈ P'
    · rw [hUP x hx]; exact (hUref x hx).1
    · rw [hUN x hx]; exact hVo x hx
  · by_cases hx : x ∈ P'
    · rw [hUP x hx]; exact (hUref x hx).2.1
    · rw [hUN x hx]; exact hVm x hx
  · by_cases hx : x ∈ P'
    · rw [hUP x hx, hφP x hx]; exact (hUref x hx).2.2.2.1
    · rw [hUN x hx, hφN x hx]; exact hψc x hx
  · by_cases hx : x ∈ P'
    · rw [hUP x hx, hφP x hx]; exact (hUref x hx).2.2.2.2
    · rw [hUN x hx, hφN x hx]; exact hψi x hx
  · by_cases hzP : z ∈ P'
    · filter_upwards [hcohP x z hz.1 hzP, hcohP y z hz.2 hzP] with w h₁ h₂
      exact h₁.trans h₂.symm
    · obtain rfl := hnotP x z hz.1 hzP
      obtain rfl := hnotP y _ hz.2 hzP
      exact .of_forall fun _ ↦ Iff.rfl

end TauCeti

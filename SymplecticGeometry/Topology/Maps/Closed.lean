/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Closed maps that are open at a point

Let `f : X → Y` be a closed map and `φ : X → Z` a continuous map to a `T₁` space. Suppose that
the level set of `φ` through a point `x₀` meets every fibre of `f`, and meets the fibre of `f`
through `x₀` only at `x₀`. Then `f` sends every neighbourhood of `x₀` to a neighbourhood of
`f x₀` (`IsClosedMap.image_mem_nhds_of_surjOn`).

The proof applies Mathlib's `IsClosedMap.eventually_nhds_fiber` to the property of lying in the
neighbourhood or off the level set: it holds near `x₀`, and near every other point of the fibre
since the level set is closed and misses that point.

This is how one shows that the projection of a universal curve is open away from the nodes: a
coordinate that fixes the position of a point on a component of the fibre plays the role of `φ`.
-/

public section

open Set Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **A closed map is open at a point cut out of its fibre by a level set.** Let `f` be a closed
map and `φ` a continuous map to a `T₁` space. If the level set `φ ⁻¹' {φ x₀}` meets every fibre
of `f`, and meets the fibre through `x₀` only at `x₀`, then the image under `f` of every
neighbourhood of `x₀` is a neighbourhood of `f x₀`. -/
theorem IsClosedMap.image_mem_nhds_of_surjOn [T1Space Z] {f : X → Y} (hf : IsClosedMap f)
    {φ : X → Z} (hφ : Continuous φ) {x₀ : X} (hsurj : SurjOn f (φ ⁻¹' {φ x₀}) univ)
    (hfib : ∀ x, f x = f x₀ → φ x = φ x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    f '' U ∈ 𝓝 (f x₀) := by
  have h : ∀ᶠ y in 𝓝 (f x₀), ∀ x ∈ f ⁻¹' {y}, φ x = φ x₀ → x ∈ U := by
    refine hf.eventually_nhds_fiber _ fun x hx ↦ ?_
    by_cases hxx : x = x₀
    · subst hxx
      filter_upwards [hU] with x' hx' _ using hx'
    · have hne : φ x ≠ φ x₀ := fun h ↦ hxx (hfib x hx h)
      filter_upwards [hφ.continuousAt.eventually_ne hne] with x' hx' h' using absurd h' hx'
  filter_upwards [h] with y hy
  obtain ⟨x, hx, rfl⟩ := hsurj (mem_univ y)
  exact ⟨x, hy x rfl hx, rfl⟩

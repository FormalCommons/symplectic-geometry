/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.NhdsWithin

/-!
# Closed maps that are open at a point, and punctured neighbourhoods under closed maps

Let `f : X → Y` be a closed map and `S` a closed subset of `X` that meets every fibre of `f`, and
meets the fibre of `f` through a point `x₀` only at `x₀`. Then `f` sends every neighbourhood of
`x₀` to a neighbourhood of `f x₀` (`IsClosedMap.image_mem_nhds_of_isClosed`).

The proof applies Mathlib's `IsClosedMap.eventually_nhds_fiber` to the property of lying in the
neighbourhood or outside `S`: it holds near `x₀`, and near every other point of the fibre since
the complement of `S` is an open set that contains that point.

This is how one shows that the projection of a universal curve is open away from the nodes: the
set where a coordinate fixing the position of a point on a component of the fibre takes a given
value plays the role of `S`.

A closed surjection `f` also carries punctured neighbourhoods down: a set whose preimage is a
punctured neighbourhood of every point of the fibre over `f x` is a punctured neighbourhood of
`f x` (`IsClosedMap.nhdsNE_le_iSup`), again by `IsClosedMap.eventually_nhds_fiber`. This
describes the punctured neighbourhoods of a point of a space glued from finitely many pieces by
those of its representatives.

A closed surjection with compact fibres carries the Hausdorff property from its source to its
target (`IsClosedMap.t2Space`). The fibres over two distinct points are disjoint compact sets, so
they have disjoint open neighbourhoods; by `IsClosedMap.eventually_nhds_fiber`, the points whose
whole fibre lies in one of them form a neighbourhood of the corresponding point, and surjectivity
makes these two neighbourhoods disjoint. Continuity is not used. This gives, for instance, that
the base of a family of nodal curves with Hausdorff total space and proper projection is
Hausdorff.
-/

public section

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A closed map is open at a point cut out of its fibre by a closed set.** Let `f` be a closed
map and `S` a closed set. If `S` meets every fibre of `f`, and meets the fibre through `x₀` at no
point other than `x₀`, then the image under `f` of every neighbourhood of `x₀` is a neighbourhood
of `f x₀`. -/
theorem IsClosedMap.image_mem_nhds_of_isClosed {f : X → Y} (hf : IsClosedMap f)
    {S : Set X} (hS : IsClosed S) (hsurj : SurjOn f S univ) {x₀ : X}
    (hfib : ∀ x ∈ S, f x = f x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    f '' U ∈ 𝓝 (f x₀) := by
  have h : ∀ᶠ y in 𝓝 (f x₀), ∀ x ∈ f ⁻¹' {y}, x ∈ S → x ∈ U := by
    refine hf.eventually_nhds_fiber _ fun x hx ↦ ?_
    by_cases hxx : x = x₀
    · subst hxx
      filter_upwards [hU] with x' hx' _ using hx'
    · have hxS : x ∉ S := fun h ↦ hxx (hfib x h hx)
      filter_upwards [hS.isOpen_compl.mem_nhds hxS] with x' hx' h' using absurd h' hx'
  filter_upwards [h] with y hy
  obtain ⟨x, hx, rfl⟩ := hsurj (mem_univ y)
  exact ⟨x, hy x rfl hx, rfl⟩

/-- **Punctured neighbourhoods under a closed surjection.** If `f` is a closed surjective map, a
set whose preimage is a punctured neighbourhood of every point of the fibre of `f` over `f x` is a
punctured neighbourhood of `f x`. -/
theorem IsClosedMap.nhdsNE_le_iSup {f : X → Y} (hf : IsClosedMap f) (hs : Function.Surjective f)
    (x : X) : 𝓝[≠] (f x) ≤ ⨆ (x' : X) (_ : f x' = f x), map f (𝓝[≠] x') := by
  intro U hU
  simp only [mem_iSup, mem_map] at hU
  rw [← eventually_mem_set, eventually_nhdsWithin_iff]
  have h := hf.eventually_nhds_fiber (p := fun x' ↦ f x' ≠ f x → f x' ∈ U) (f x)
    fun x' hx' ↦ by
      filter_upwards [eventually_nhdsWithin_iff.1 (hU x' hx')] with y hy hfy
      exact hy fun hyx ↦ hfy (hyx ▸ hx')
  filter_upwards [h] with y hy hyx
  obtain ⟨x'', rfl⟩ := hs y
  exact hy x'' rfl hyx

/-- **Hausdorff images under closed maps.** The image of a Hausdorff space under a closed
surjection whose fibres are compact is Hausdorff. The map need not be continuous. -/
theorem IsClosedMap.t2Space [T2Space X] {f : X → Y} (hf : IsClosedMap f)
    (hs : Function.Surjective f) (hc : ∀ y, IsCompact (f ⁻¹' {y})) : T2Space Y := by
  refine t2Space_iff_disjoint_nhds.2 fun y₁ y₂ hne ↦ ?_
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hU⟩ := SeparatedNhds.of_isCompact_isCompact (hc y₁) (hc y₂)
    ((disjoint_singleton.2 hne).preimage f)
  rw [Filter.disjoint_iff]
  refine ⟨_, hf.eventually_nhds_fiber (p := (· ∈ U₁)) y₁ fun x hx ↦ hU₁.mem_nhds (h₁ hx),
    _, hf.eventually_nhds_fiber (p := (· ∈ U₂)) y₂ fun x hx ↦ hU₂.mem_nhds (h₂ hx), ?_⟩
  refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  obtain ⟨x, rfl⟩ := hs y
  exact disjoint_left.1 hU (hy₁ x rfl) (hy₂ x rfl)

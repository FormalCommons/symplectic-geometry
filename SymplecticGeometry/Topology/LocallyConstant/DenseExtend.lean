/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.LocallyConstant.Comap

/-!
# Extending locally constant functions from a dense subspace

Let `e : Y → X` be an inducing map with dense range, such that every point of `X` has a
neighbourhood `V` whose trace `V ∩ range e` is preconnected. Then every locally constant function
on `Y` extends, uniquely, to a locally constant function on `X`: on `V ∩ range e` it takes a
single value, which is its value at the point. So pullback along `e` is a bijection
`LocallyConstant X M → LocallyConstant Y M`.

When these neighbourhoods can be taken arbitrarily small, the hypothesis passes to every open
subset `U` of `X`, with the part of the range in `U`, and pullback is then bijective over every
open subset. This is what makes the pushforward of a sheaf of locally constant functions from such
a subspace a sheaf of locally constant functions (see
`SymplecticGeometry/Topology/Sheaves/LocallyConstant/Pushforward.lean`).

## Main results

* `LocallyConstant.comap_bijective_of_isPreconnected_inter_range`: pullback of locally constant
  functions along an inducing map with dense range whose range has preconnected traces on
  neighbourhoods of every point is bijective.
* `IsOpen.exists_isPreconnected_inter_range_restrictPreimage`: arbitrarily small neighbourhoods
  with preconnected traces on the range pass to an open subset.
* `LocallyConstant.comap_restrictPreimage_bijective_of_isPreconnected_inter_range`: the
  bijection over each open subset, when these neighbourhoods can be taken arbitrarily small.

Injectivity is Tau Ceti's `LocallyConstant.comap_injective_of_denseRange`.
-/

public section

open Filter Set Topology

namespace LocallyConstant

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `e : Y → X` is inducing with dense range, and each point of `X` has a neighbourhood whose
trace on the range of `e` is preconnected, then for each point `x` of `X`, a locally constant
function on `Y` takes a single value at all points of `Y` that `e` sends close enough to
`x`. -/
theorem exists_eventually_eq_of_isPreconnected_inter_range {e : Y → X} (he : IsInducing e)
    (hd : DenseRange e) (h : ∀ x, ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ range e)) (g : LocallyConstant Y M)
    (x : X) : ∃ c, ∀ᶠ z in 𝓝 x, ∀ y, e y = z → g y = c := by
  obtain ⟨V, hV, hVc⟩ := h x
  obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := hd.inter_nhds_nonempty hV
  have hc : IsPreconnected (e ⁻¹' V) := by
    rwa [← he.isPreconnected_image, image_preimage_eq_inter_range]
  exact ⟨g y₀, mem_of_superset hV fun z hz y hy ↦
    g.isLocallyConstant.apply_eq_of_isPreconnected hc (show e y ∈ V from hy ▸ hz) hy₀⟩

/-- Pullback of locally constant functions along an inducing map `e : Y → X` is bijective when
`e` has dense range and every point of `X` has a neighbourhood whose trace on the range of `e` is
preconnected: every locally constant function on `Y` extends uniquely to `X`. -/
theorem comap_bijective_of_isPreconnected_inter_range (e : C(Y, X)) (he : IsInducing e)
    (hd : DenseRange e) (h : ∀ x, ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ range e)) :
    Function.Bijective (comap e : LocallyConstant X M → LocallyConstant Y M) := by
  refine ⟨comap_injective_of_denseRange e hd, fun g ↦ ?_⟩
  choose c hc using exists_eventually_eq_of_isPreconnected_inter_range he hd h g
  -- near `x`, the value `c x` is also the value `c z` at each nearby point `z`
  have hloc (x : X) : ∀ᶠ z in 𝓝 x, c z = c x := by
    filter_upwards [eventually_eventually_nhds.mpr (hc x)] with z hz
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hd.inter_nhds_nonempty (hz.and (hc z))
    exact (hy.2 y rfl).symm.trans (hy.1 y rfl)
  refine ⟨⟨c, (IsLocallyConstant.iff_eventually_eq c).mpr hloc⟩, ext fun y ↦ ?_⟩
  exact ((hc (e y)).self_of_nhds y rfl).symm

omit [TopologicalSpace Y] in
/-- If every point of `X` has arbitrarily small neighbourhoods whose traces on the range of a map
`e` are preconnected, then so does every point of an open subset `U`, for the restriction
`e ⁻¹' U → U` of `e`. -/
theorem _root_.IsOpen.exists_isPreconnected_inter_range_restrictPreimage
    {U : Set X} (hU : IsOpen U) {e : Y → X}
    (h : ∀ x, ∀ s ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ s ∧ IsPreconnected (V ∩ range e)) (z : U) (s : Set U)
    (hs : s ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 z, V ⊆ s ∧ IsPreconnected (V ∩ range (U.restrictPreimage e)) := by
  obtain ⟨t, ht, hts⟩ := (hU.isOpenEmbedding_subtypeVal.nhds_eq_comap z ▸ hs :
    s ∈ Filter.comap ((↑) : U → X) (𝓝 z))
  obtain ⟨V, hV, hVt, hVc⟩ := h z (t ∩ U) (inter_mem ht (hU.mem_nhds z.property))
  refine ⟨(↑) ⁻¹' V, continuous_subtypeVal.continuousAt.preimage_mem_nhds hV,
    fun y hy ↦ hts (hVt hy).1, ?_⟩
  rw [range_restrictPreimage, ← preimage_inter, ← IsInducing.subtypeVal.isPreconnected_image,
    Subtype.image_preimage_coe, inter_eq_right.mpr (inter_subset_left.trans
      fun y hy ↦ (hVt hy).2)]
  exact hVc

/-- Pullback of locally constant functions along an inducing map `e : Y → X` with dense range is
bijective over every open subset `U` of `X`, as a map from locally constant functions on `U` to
those on `e ⁻¹' U`, when every point of `X` has arbitrarily small neighbourhoods whose traces on
the range of `e` are preconnected. -/
theorem comap_restrictPreimage_bijective_of_isPreconnected_inter_range (e : C(Y, X))
    (he : IsInducing e) (hd : DenseRange e)
    (h : ∀ x, ∀ s ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ s ∧ IsPreconnected (V ∩ range e)) {U : Set X}
    (hU : IsOpen U) :
    Function.Bijective
      (comap (e.restrictPreimage U) : LocallyConstant U M → LocallyConstant (e ⁻¹' U) M) := by
  refine comap_bijective_of_isPreconnected_inter_range _ (U.restrictPreimage_isInducing he)
    ?_ fun z ↦ ?_
  · -- Mathlib has no lemma for the coercion of `ContinuousMap.restrictPreimage`.
    change Dense (range (U.restrictPreimage e))
    rw [range_restrictPreimage]
    exact hd.preimage hU.isOpenMap_subtypeVal
  · obtain ⟨V, hV, -, hVc⟩ :=
      hU.exists_isPreconnected_inter_range_restrictPreimage h z univ univ_mem
    exact ⟨V, hV, hVc⟩

end LocallyConstant

end

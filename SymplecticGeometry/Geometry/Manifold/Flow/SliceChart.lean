/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Diffeomorph
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Slice charts transported along a flow

Let `g` be a flow on a manifold `M` modelled on `I` whose time maps are `C^n`, so that each time
map is a `C^n` diffeomorphism (`Flow.toDiffeomorph`), and let `W ⊆ M` be invariant under `g`,
such as the stable or the unstable set of a point. Suppose that a chart `e` flattens `W` onto a
set `L` of the model on an open set `D`: for `y ∈ D`, `y ∈ W ↔ e y ∈ L`. Since the time-`T` map
`g_T` preserves `W`, the chart `y ↦ e (g_T y)`, defined where `g_T y ∈ D`, still flattens `W`
onto `L`, and lies in the maximal `C^n` atlas when `e` does. So a description of `W` near one
point by a slice chart becomes one near every point whose orbit passes through `D`.

## Main results

* `Flow.isSliceChart_toHomeomorph_trans_restr`: for any flow, `e.restr D` composed with the
  time-`T` homeomorphism of the flow is a slice chart for `W`, with slice `L`; no smoothness is
  needed.
* `Flow.exists_isSliceChart_of_mem`: if moreover `e` lies in the maximal `C^n` atlas and
  `D ⊆ e.source`, every point whose orbit is in `D` at some time is in the source of a chart of
  the maximal `C^n` atlas that is a slice chart for `W`.

`Flow.exists_isSliceChart_of_mem` applies to the flow `TauCeti.globalFlow` of a complete `C^n`
vector field, `1 ≤ n`, on a Hausdorff boundaryless manifold, whose time maps are `C^n` by
`TauCeti.contMDiff_globalFlow_apply`; and to the stable and unstable sets of a point, which are
invariant by `Flow.isInvariant_stableSet` and `Flow.isInvariant_unstableSet`.

The regularity `n` is a parameter, so that the results apply to the charts of finite regularity
that local stable manifold theorems give. These results generalize
`TauCeti.IsBottAdaptedPseudoGradient.isSliceChart_flowDiffeomorph_trans_restr` and
`TauCeti.IsBottAdaptedPseudoGradient.exists_isSliceChart_of_flow_mem`, which Tau Ceti states for
the flow of a Morse–Bott adapted pseudo-gradient on a manifold modelled on a normed space and the
smooth atlas, with the same proofs; and they are the manifold form of
`TauCeti.exists_chart_of_isInvariant`, which transports a chart cutting out an invariant set
along a flow on a normed space.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 9 (flows of complete vector fields and their time maps).
-/

public section

open Set
open scoped Manifold ContDiff

namespace Flow

open TauCeti

variable {τ H M : Type*} [TopologicalSpace τ] [AddGroup τ] [TopologicalSpace H]
  [TopologicalSpace M] {g : Flow τ M}

/-- **Slice charts along a flow.** Let `g` be a flow, `W` a set invariant under `g`, and `D` an
open set on which a partial homeomorphism `e` flattens `W` onto a set `L`: a point of `D` lies in
`W` exactly when its image under `e` lies in `L`. For every time `T`, `e` restricted to `D`,
composed with the time-`T` homeomorphism of `g`, flattens `W` onto `L`. -/
theorem isSliceChart_toHomeomorph_trans_restr {e : OpenPartialHomeomorph M H} {L : Set H}
    {W D : Set M} (hW : IsInvariant g W) (hD : IsOpen D) (hDW : ∀ y ∈ D, y ∈ W ↔ e y ∈ L)
    (T : τ) :
    IsSliceChart ((g.toHomeomorph T).transOpenPartialHomeomorph (e.restr D)) L W := by
  refine isSliceChart_iff.2 fun z hz ↦ ?_
  simp only [Homeomorph.transOpenPartialHomeomorph_source, OpenPartialHomeomorph.restr_source,
    hD.interior_eq, mem_preimage, toHomeomorph_apply] at hz
  simp only [Homeomorph.transOpenPartialHomeomorph_apply, OpenPartialHomeomorph.restr_apply,
    toHomeomorph_apply, Function.comp_apply]
  rw [← hDW _ hz.2, hW.flow_apply_mem_iff]

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M] {n : ℕ∞ω}

/-- **A slice chart at every point whose orbit enters `D`.** Let `g` be a flow by `C^n` maps,
`W` a set invariant under `g`, and `e` a chart of the maximal `C^n` atlas that flattens `W` onto
a set `L` on an open subset `D` of its source. Then every point `y` whose orbit is in `D` at some
time `T` lies in the source of a chart of the maximal `C^n` atlas that is a slice chart for `W`
with slice `L`: the chart `e.restr D` composed with the time-`T` map of `g`
(`Flow.isSliceChart_toHomeomorph_trans_restr`). -/
theorem exists_isSliceChart_of_mem [IsManifold I n M] (hg : ∀ t, ContMDiff I I n (g t))
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M) {L : Set H}
    {W D : Set M} (hW : IsInvariant g W) (hD : IsOpen D) (hDs : D ⊆ e.source)
    (hDW : ∀ y ∈ D, y ∈ W ↔ e y ∈ L) {y : M} {T : τ} (hT : g T y ∈ D) :
    ∃ q : OpenPartialHomeomorph M H, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas I n M ∧ IsSliceChart q L W := by
  have hq := (g.toDiffeomorph hg T).transOpenPartialHomeomorph_mem_maximalAtlas le_rfl
    (restr_mem_maximalAtlas _ he hD)
  rw [toDiffeomorph_toHomeomorph] at hq
  refine ⟨_, ?_, hq, isSliceChart_toHomeomorph_trans_restr hW hD hDW T⟩
  simpa [hD.interior_eq] using ⟨hDs hT, hT⟩

end Flow

end

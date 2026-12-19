/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Diffeomorph
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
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

* `Flow.isSliceChart_toDiffeomorph_trans_restr`: the chart `e.restr D` composed with the time-`T`
  diffeomorphism of the flow is a slice chart for `W`, with slice `L`.
* `Flow.exists_isSliceChart_of_mem`: if moreover `e` lies in the maximal `C^n` atlas and
  `D ⊆ e.source`, every point whose orbit is in `D` at some time is in the source of a chart of
  the maximal `C^n` atlas that is a slice chart for `W`.
* `TauCeti.exists_isSliceChart_of_globalFlow_mem`: the case of the flow `TauCeti.globalFlow` of a
  complete `C^n` vector field, `1 ≤ n`, on a Hausdorff boundaryless manifold, and
  `TauCeti.exists_isSliceChart_stableSet_of_globalFlow_mem`,
  `TauCeti.exists_isSliceChart_unstableSet_of_globalFlow_mem`: its case of the stable and the
  unstable set of a point.

The regularity `n` is a parameter, so that the results apply to the charts of finite regularity
that local stable manifold theorems give. These results generalize
`TauCeti.IsBottAdaptedPseudoGradient.isSliceChart_flowDiffeomorph_trans_restr` and
`TauCeti.IsBottAdaptedPseudoGradient.exists_isSliceChart_of_flow_mem`, which Tau Ceti states for
the flow of a Morse–Bott adapted pseudo-gradient on a manifold modelled on a normed space and the
smooth atlas, with the same proofs; and they are the manifold form of
`TauCeti.exists_chart_of_isInvariant`, which transports a chart cutting out an invariant set
along a flow on a normed space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 9 (flows of complete vector fields and their time maps).
-/

public section

open Set
open scoped Manifold ContDiff

namespace Flow

open TauCeti

variable {𝕜 τ E H M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace τ] [AddGroup τ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {g : Flow τ M}
  (hg : ∀ t, ContMDiff I I n (g t))

/-- **Slice charts along a flow.** Let `g` be a flow by `C^n` maps, `W` a set invariant under
`g`, and `D` an open set on which a chart `e` flattens `W` onto a set `L`: a point of `D` lies in
`W` exactly when its image under `e` lies in `L`. For every time `T`, the chart `e` restricted to
`D`, composed with the time-`T` diffeomorphism of `g`, flattens `W` onto `L`. -/
theorem isSliceChart_toDiffeomorph_trans_restr {e : OpenPartialHomeomorph M H} {L : Set H}
    {W D : Set M} (hW : IsInvariant g W) (hD : IsOpen D) (hDW : ∀ y ∈ D, y ∈ W ↔ e y ∈ L)
    (T : τ) :
    IsSliceChart ((g.toDiffeomorph hg T).toHomeomorph.transOpenPartialHomeomorph
      (e.restr D)) L W := by
  refine isSliceChart_iff.2 fun z hz ↦ ?_
  simp only [Homeomorph.transOpenPartialHomeomorph_source, OpenPartialHomeomorph.restr_source,
    hD.interior_eq, mem_preimage, Diffeomorph.coe_toHomeomorph, coe_toDiffeomorph] at hz
  simp only [Homeomorph.transOpenPartialHomeomorph_apply, OpenPartialHomeomorph.restr_apply,
    Diffeomorph.coe_toHomeomorph, Function.comp_apply, coe_toDiffeomorph]
  rw [← hDW _ hz.2, hW.flow_apply_mem_iff]

include hg in
/-- **A slice chart at every point whose orbit enters `D`.** Let `g` be a flow by `C^n` maps,
`W` a set invariant under `g`, and `e` a chart of the maximal `C^n` atlas that flattens `W` onto
a set `L` on an open subset `D` of its source. Then every point `y` whose orbit is in `D` at some
time `T` lies in the source of a chart of the maximal `C^n` atlas that is a slice chart for `W`
with slice `L`: the chart `e.restr D` composed with the time-`T` diffeomorphism of `g`
(`Flow.isSliceChart_toDiffeomorph_trans_restr`). -/
theorem exists_isSliceChart_of_mem [IsManifold I n M] {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {L : Set H} {W D : Set M} (hW : IsInvariant g W)
    (hD : IsOpen D) (hDs : D ⊆ e.source) (hDW : ∀ y ∈ D, y ∈ W ↔ e y ∈ L) {y : M} {T : τ}
    (hT : g T y ∈ D) :
    ∃ q : OpenPartialHomeomorph M H, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas I n M ∧ IsSliceChart q L W := by
  refine ⟨_, ?_, (g.toDiffeomorph hg T).transOpenPartialHomeomorph_mem_maximalAtlas le_rfl
    (restr_mem_maximalAtlas _ he hD), isSliceChart_toDiffeomorph_trans_restr hg hW hD hDW T⟩
  rw [Homeomorph.transOpenPartialHomeomorph_source, OpenPartialHomeomorph.restr_source,
    hD.interior_eq, mem_preimage, Diffeomorph.coe_toHomeomorph, coe_toDiffeomorph]
  exact ⟨hDs hT, hT⟩

end Flow

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} (hcomplete : IsCompleteVectorField v)
  (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))

include hn hvn in
/-- **Slice charts along the flow of a complete vector field.** Let `W` be a set invariant under
the flow of a complete `C^n` vector field, `1 ≤ n`, and `e` a chart of the maximal `C^n` atlas
that flattens `W` onto a set `L` on an open subset `D` of its source. Then every point whose orbit
is in `D` at some time lies in the source of a chart of the maximal `C^n` atlas that is a slice
chart for `W` with slice `L`. This is `Flow.exists_isSliceChart_of_mem` for
`TauCeti.globalFlow`. -/
theorem exists_isSliceChart_of_globalFlow_mem {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {L : Set H} {W D : Set M}
    (hW : IsInvariant (globalFlow v hv hcomplete) W)
    (hD : IsOpen D) (hDs : D ⊆ e.source) (hDW : ∀ y ∈ D, y ∈ W ↔ e y ∈ L) {y : M}
    {T : ℝ} (hT : globalFlow v hv hcomplete T y ∈ D) :
    ∃ q : OpenPartialHomeomorph M H, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas I n M ∧ IsSliceChart q L W :=
  Flow.exists_isSliceChart_of_mem (contMDiff_globalFlow_apply hcomplete hn hvn) he hW hD hDs hDW hT

include hn hvn in
/-- **Slice charts of a stable set.** Let `p` be a point, such as a rest point, of a manifold
with a complete `C^n` vector field, and `e` a chart of the maximal `C^n` atlas that flattens the
stable set of `p` onto a set `L` on an open subset `D` of its source. Then every point whose orbit
is in `D` at some time lies in the source of a chart of the maximal `C^n` atlas that flattens the
stable set of `p` onto `L`. -/
theorem exists_isSliceChart_stableSet_of_globalFlow_mem {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {L : Set H} {D : Set M} {p : M} (hD : IsOpen D)
    (hDs : D ⊆ e.source)
    (hDW : ∀ y ∈ D, y ∈ Flow.stableSet (globalFlow v hv hcomplete) p ↔ e y ∈ L) {y : M} {T : ℝ}
    (hT : globalFlow v hv hcomplete T y ∈ D) :
    ∃ q : OpenPartialHomeomorph M H, y ∈ q.source ∧ q ∈ IsManifold.maximalAtlas I n M ∧
      IsSliceChart q L (Flow.stableSet (globalFlow v hv hcomplete) p) :=
  Flow.exists_isSliceChart_of_mem (contMDiff_globalFlow_apply hcomplete hn hvn) he
    (Flow.isInvariant_stableSet _ p) hD hDs hDW hT

include hn hvn in
/-- **Slice charts of an unstable set.** Let `p` be a point, such as a rest point, of a manifold
with a complete `C^n` vector field, and `e` a chart of the maximal `C^n` atlas that flattens the
unstable set of `p` onto a set `L` on an open subset `D` of its source. Then every point whose
orbit is in `D` at some time lies in the source of a chart of the maximal `C^n` atlas that
flattens the unstable set of `p` onto `L`. -/
theorem exists_isSliceChart_unstableSet_of_globalFlow_mem {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {L : Set H} {D : Set M} {p : M} (hD : IsOpen D)
    (hDs : D ⊆ e.source)
    (hDW : ∀ y ∈ D, y ∈ Flow.unstableSet (globalFlow v hv hcomplete) p ↔ e y ∈ L) {y : M} {T : ℝ}
    (hT : globalFlow v hv hcomplete T y ∈ D) :
    ∃ q : OpenPartialHomeomorph M H, y ∈ q.source ∧ q ∈ IsManifold.maximalAtlas I n M ∧
      IsSliceChart q L (Flow.unstableSet (globalFlow v hv hcomplete) p) :=
  Flow.exists_isSliceChart_of_mem (contMDiff_globalFlow_apply hcomplete hn hvn) he
    (Flow.isInvariant_unstableSet _ p) hD hDs hDW hT

end TauCeti

end

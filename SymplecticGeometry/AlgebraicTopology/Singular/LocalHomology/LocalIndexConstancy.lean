/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChangeOfModel
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The local index of a local homeomorphism is locally constant

Let `M` and `N` be Hausdorff spaces charted on finite-dimensional real normed spaces `E` and `F`,
with `finrank ℝ F = n`, oriented by `o` and `o'`. Tau Ceti shows that the local index
`o.localIndex o' f x` of a map `f : C(M, N)` is `1` or `-1` at every point of a set `s` on which
`f` is a local homeomorphism
(`TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn`). This
file shows that the sign does not jump: it is constant near each point of `s`, and so on every
preconnected subset of `s`.

The proof compares orientations. If `finrank ℝ E ≠ n`, every local index vanishes
(`TauCeti.HomologicalOrientation.localIndex_eq_zero_of_finrank_ne`). Otherwise, chart `M` on `F`
through a linear equivalence (`ChartedSpace.ofFinrankEq`) and read `o` on the model `F`
(`TauCeti.HomologicalOrientation.changeModel`), which does not change the local index
(`TauCeti.HomologicalOrientation.localIndex_changeModel`). Near `x ∈ s`, `f` agrees with an open
partial homeomorphism, so it is an open embedding on the connected component `V` of its source
that contains `x`. On the connected space `V`, the orientation pulled back from `N` along `f` is
that of `M` or its reversal (`TauCeti.HomologicalOrientation.eq_or_eq_neg`), so the local index of
the restriction of `f` to `V` is `1` everywhere or `-1` everywhere
(`TauCeti.HomologicalOrientation.comap_eq_iff_localIndex_eq_one`). By naturality under open
embeddings (`TauCeti.HomologicalOrientation.localIndex_comap`), this is the local index of `f` on
`V`.

## Main results

* `TauCeti.HomologicalOrientation.localIndex_changeModel`: reading the source orientation on
  another model of the same space does not change the local index.
* `TauCeti.HomologicalOrientation.eventually_localIndex_eq_of_isLocalHomeomorphOn`: the local
  index of a map is locally constant at each point of a set on which the map is a local
  homeomorphism.
* `TauCeti.HomologicalOrientation.localIndex_eq_of_isLocalHomeomorphOn_of_isPreconnected`: it is
  constant on every preconnected subset of that set.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, local orientations and their
  behaviour along local homeomorphisms.
-/

public section

open Filter Module Set Topology

namespace TauCeti

namespace HomologicalOrientation

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)

/-- **The local index does not depend on the model of the source.** If `M` is also charted on a
space `F'`, the local index of `f` for `o` read on the model `F'` is that for `o`. -/
theorem localIndex_changeModel (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] [ChartedSpace F' M] (hF : finrank ℝ F = n) (f : C(M, N)) (x : M) :
    (o.changeModel F').localIndex o' f x = o.localIndex o' f x := by
  by_cases h : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x
  · obtain ⟨U, hUo, hx, hU⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 h
    rw [(o.changeModel F').localIndex_eq_iff o' hF f rfl hUo hx hU, changeModel_apply,
      o.localHomologyMap_restrict_localOrientationEquiv_symm o' f rfl hUo hx hU]
  · have h' : ∃ᶠ z in 𝓝[≠] x, f z = f x := by simpa using not_eventually.1 h
    rw [localIndex_of_frequently_eq _ o' f h', localIndex_of_frequently_eq _ o' f h']

/-- **The local index of a local homeomorphism is locally constant.** If `f` is a local
homeomorphism at the points of `s`, then at each `x ∈ s` the local index of `f` takes the value
it has at `x` on a whole neighbourhood of `x`. -/
theorem eventually_localIndex_eq_of_isLocalHomeomorphOn (hF : finrank ℝ F = n) {f : C(M, N)}
    {s : Set M} (hf : IsLocalHomeomorphOn f s) {x : M} (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, o.localIndex o' f y = o.localIndex o' f x := by
  by_cases hE : finrank ℝ E = n
  swap
  · simp only [o.localIndex_eq_zero_of_finrank_ne o' hE hF, eventually_true]
  -- Read `o` on the model `F` of `N`.
  let : ChartedSpace F M := ChartedSpace.ofFinrankEq M (hE.trans hF.symm)
  simp only [← o.localIndex_changeModel o' F hF f]
  generalize o.changeModel F = p
  -- `f` is an open embedding on the connected component `V` of `x` in the source of a chart.
  obtain ⟨e, hxe, hfe⟩ := hf x hx
  have := ChartedSpace.locallyConnectedSpace F M
  let V : TopologicalSpace.Opens M :=
    ⟨connectedComponentIn e.source x, e.open_source.connectedComponentIn⟩
  have hxV : x ∈ V := mem_connectedComponentIn hxe
  have hVs : (V : Set M) ⊆ e.source := connectedComponentIn_subset _ _
  have : ConnectedSpace V :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hxe)
  have hι : IsOpenEmbedding (Subtype.val : V → M) := V.isOpen.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding (f.restrict V) := by
    rw [ContinuousMap.coe_restrict, hfe]
    exact e.isOpenEmbedding_restrict.comp (.inclusion hVs (V.isOpen.preimage continuous_subtypeVal))
  -- The local index of `f` on `V` is that of its restriction to `V`.
  have hcomap (y : V) : p.localIndex o' f y = (p.comap hι).localIndex o' (f.restrict V) y := by
    have h := p.localIndex_comap o' hF hι IsOpenEmbedding.id (f := f.restrict V) (g := f)
      (x := y) (Eventually.of_forall fun _ ↦ rfl)
    rw [comap_id] at h
    exact h.symm
  -- The restriction has local index `1` everywhere or `-1` everywhere.
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ y : V, (p.comap hι).localIndex o' (f.restrict V) y = c := by
    rcases eq_or_eq_neg hF (p.comap hι) (o'.comap hj) with h | h
    · exact ⟨1, (comap_eq_iff_localIndex_eq_one (p.comap hι) o' hF hj).1 h⟩
    · refine ⟨-1, fun y ↦ ?_⟩
      have h1 := (comap_eq_iff_localIndex_eq_one (-p.comap hι) o' hF hj).1 h y
      rw [localIndex_neg_left _ _ hF] at h1
      omega
  filter_upwards [V.isOpen.mem_nhds hxV] with y hy
  rw [hcomap ⟨y, hy⟩, hcomap ⟨x, hxV⟩, hc, hc]

/-- **The local index of a local homeomorphism is constant on preconnected sets.** If `f` is a
local homeomorphism at the points of `s`, its local index takes the same value at any two points
of a preconnected set `t ⊆ s`. -/
theorem localIndex_eq_of_isLocalHomeomorphOn_of_isPreconnected (hF : finrank ℝ F = n)
    {f : C(M, N)} {s : Set M} (hf : IsLocalHomeomorphOn f s) {t : Set M} (ht : IsPreconnected t)
    (hts : t ⊆ s) {x y : M} (hx : x ∈ t) (hy : y ∈ t) :
    o.localIndex o' f x = o.localIndex o' f y :=
  ht.constant (fun _ hz ↦ (continuousAt_const.congr (EventuallyEq.symm
    (o.eventually_localIndex_eq_of_isLocalHomeomorphOn o' hF hf (hts hz)))).continuousWithinAt)
    hx hy

end HomologicalOrientation

end TauCeti

end

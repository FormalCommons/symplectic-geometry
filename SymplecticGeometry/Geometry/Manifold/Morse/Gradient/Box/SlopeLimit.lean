/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Derivative
import SymplecticGeometry.Dynamics.LambdaLemma.Derivative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma

/-!
# Tangent subspaces carried through a box chart

Let `B` be a box chart at a nondegenerate critical point `c` of a `C²` function `f` whose Morse
index is neither `0` nor `finrank ℝ E`, with chart `q = B.q`, and `φ` the negative gradient flow.
Points are read in `B.stable × B.unstable` through `B.addL`, and the derivative at `B.addL x` of
the time-`s` map `q ∘ φ s ∘ q.symm` is read as a linear map of `B.stable × B.unstable` by
conjugating it by `B.addLEquiv`.

Take points `wₙ → w₀`, where the orbit of `w₀` stays on the stable axis of a small box for all
positive times, and the orbit of `wₙ` stays in that box for the times in `[0, tₙ]`. Take
subspaces at `wₙ` that are graphs `{(τₙ u, u)}` of linear maps `τₙ : B.unstable →L[ℝ] B.stable`,
with `τₙ → τ₀`; every complement of the stable factor is such a graph. This file shows that,
for large `n`, the derivative of every time-`s` map, `s ∈ [0, tₙ]`, at `wₙ` carries the graph of
`τₙ` onto the graph of a linear map `B.unstable →L[ℝ] B.stable`, and that there is a time `N`
after which that linear map has norm at most `L`. Here `L > 0` is any slope bound such that, on
small boxes, the derivatives of the time maps carry graphs of slope at most `L` onto graphs of
slope at most `L`; `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mapsConeGraphs` gives
such bounds. When moreover `tₙ → ∞`, the linear map at the time `tₙ` tends to `0`: the image of
the subspace at the end of the passage tends to the unstable factor.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_forall_eventually_map_range_prod_eq_of_tendsto`:
  the graphs, and the bound `L` after a fixed time.
* `SymplecticGeometry.NegGradientBoxChart.norm_fst_addLEquiv_symm_q_negGradientFlow_add_le`: along
  a passage, each unit step multiplies the norm of the stable coordinate by at most the constant
  `k` of the box estimates of the time-one map.
* `NegGradientBoxChart.eventually_exists_map_range_prod_eq_and_nnnorm_le_of_tendsto`,
  `NegGradientBoxChart.exists_tendsto_zero_and_eventually_map_range_prod_eq_of_tendsto`:
  when `tₙ → ∞`, the slope at the time `tₙ` is eventually below every `η > 0`, so it tends to `0`.

The proof follows the passage of tangent spaces through a box in the λ-lemma
([PalisdeMelo1982], Chapter 2, §7). Along the orbit of `w₀`, on the stable axis, the slope
recursion `NegGradientBoxChart.exists_forall_ge_mapsConeGraphs_of_readUnstable_eq_zero` brings
the image of the graph of `τ₀` to slope at most `L / 2` by a time `N`, and
`NegGradientBoxChart.exists_forall_mapsConeGraphs_of_readUnstable_eq_zero` keeps it a graph
before. The derivative of the time maps is continuous in the time and the point
(`NegGradientBoxChart.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL`), so
`IsCompact.eventually_forall_exists_map_range_prod_eq` gives graphs at `wₙ` for `s ∈ [0, N]`,
and `ContinuousLinearMap.exists_eventually_map_range_prod_eq_and_tendsto` gives slope less than
`L` at the time `N`. From there the assumed cone invariance at `L` keeps the slope at most `L`
for the rest of the passage, by the chain rule
`NegGradientBoxChart.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add_comp_addL`.

For the limit, the box estimates of the time-one map make the stable coordinate shrink by a factor
`k < 1` at each unit step, so after a fixed number of steps the passage stays in a thin slab around
the unstable axis. There the slab estimates (`SymplecticGeometry.SlabBoxEstimates`) give the slope
recursion `R ↦ (k R + η') / m` with an error `η'` as small as wanted
(`SymplecticGeometry.SlabBoxEstimates.exists_forall_mapsConeGraphs_mul_add_div_of_hasFDerivAt`),
and the unit steps from the time at which the slope is at most `1` to the time `tₙ`
(`NegGradientBoxChart.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp`) bring the slope below
`η` by `ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod_of_le`. The thin slab around
the unstable axis is the device of Tau Ceti's λ-lemma
`TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, used here for the
derivatives along one orbit rather than for Lipschitz graphs.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **Tangent subspaces carried through a box chart stay graphs, of slope at most `L` after a
fixed time.** Let `c` be a nondegenerate critical point of a `C²` function `f` whose Morse index
is neither `0` nor `finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the
negative gradient flow. Let `L > 0` be a slope bound such that, for every small `δ > 0`, the
derivative at `B.addL x` of every time map `q ∘ φ t ∘ q.symm`, `t ≥ 0`, where the orbit
`φ u (B.read x)`, `u ∈ [0, t]`, stays in the source of `q` with readings in the open box of
radius `δ`, read in `B.stable × B.unstable`, maps the graph of every linear map of norm at most
`L` onto the graph of one of norm at most `L`, as `eventually_forall_mapsConeGraphs` gives. Then for
every small `δ > 0` the following holds. Let `wₙ → w₀` in `B.stable × B.unstable`, with
`B.addL w₀` in the target of `q`, the orbit `φ u (B.read w₀)`, `u ≥ 0`, in the source of `q`
with readings in the open box of radius `δ` and on its stable axis, and, for large `n`, the orbit
`φ u (B.read wₙ)`, `u ∈ [0, tₙ]`, in the source of `q` with readings in that open box. Let
`τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`. Then there is a time `N` such that for large `n` and
every `s ∈ [0, tₙ]` the derivative at `B.addL wₙ` of the time map `q ∘ φ s ∘ q.symm`, read in
`B.stable × B.unstable`, maps the graph `{(τₙ u, u)}` onto the graph `{(τ' w, w)}` of a linear
map `τ' : B.unstable →L[ℝ] B.stable`, with `‖τ'‖₊ ≤ L` when `N ≤ s`. -/
theorem exists_forall_eventually_map_range_prod_eq_of_tendsto
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ L : ℝ≥0, 0 < L →
    (∀ᶠ δ in 𝓝[>] 0, ∀ t ≥ (0 : ℝ), ∀ x : B.stable × B.unstable, B.addL x ∈ B.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) L L) →
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∃ N : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 (t n), ∃ τ' : B.unstable →L[ℝ] B.stable,
        Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL (w n)))).comp B.addL :
              B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
                B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
            (LinearMap.range
              ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
          LinearMap.range (τ'.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable) ∧
        (N ≤ s → ‖τ'‖₊ ≤ L) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro L hL0 hL
  obtain ⟨L', -, hL'⟩ := B.exists_forall_mapsConeGraphs_of_readUnstable_eq_zero hc hind hind' L hL0
  obtain ⟨N, hN⟩ :=
    B.exists_forall_ge_mapsConeGraphs_of_readUnstable_eq_zero hc hind hind' (L / 2) (half_pos hL0)
  filter_upwards [hL, hL', hN] with δ hδ hδ' hδN w w₀ t τ τ₀ hw hτ hw₀q hw₀ hwn
  set N₀ : ℝ := (N ‖τ₀‖₊ : ℝ)
  have hN₀0 : 0 ≤ N₀ := Nat.cast_nonneg _
  refine ⟨N₀, ?_⟩
  -- The derivative of the time maps, read in the box chart, is continuous along the orbit of `w₀`.
  have hcont (s : ℝ) (hs : 0 ≤ s) : ContinuousAt (fun p : ℝ × (B.stable × B.unstable) ↦
      ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf p.1 ∘ B.q.symm) (B.addL p.2))).comp B.addL)
      (s, w₀) :=
    B.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL hw₀q (hw₀ s hs).1
  -- Up to the time `N₀`: along the orbit of `w₀` the graph of `τ₀` is carried onto graphs, and so,
  -- uniformly in `s ∈ [0, N₀]`, are the graphs of `τₙ` along the orbit of `wₙ` for large `n`.
  have hgraph₀ : ∀ s ∈ Icc (0 : ℝ) N₀, ∃ τ' : B.unstable →L[ℝ] B.stable,
      Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL w₀))).comp B.addL :
            B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
              B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
          (LinearMap.range (τ₀.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
        LinearMap.range (τ'.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable) :=
    fun s hs ↦ by
      obtain ⟨τ', -, h⟩ := (hδ' (max L' ‖τ₀‖₊) (le_max_left _ _) s hs.1 w₀ hw₀q
        fun u hu ↦ hw₀ u hu.1).exists_map_range_prod_eq (le_max_right _ _)
      exact ⟨τ', h⟩
  have h₁ := (hw.prodMk_nhds hτ).eventually
    (isCompact_Icc.eventually_forall_exists_map_range_prod_eq (fun s hs ↦ hcont s hs.1) hgraph₀)
  -- At the time `N₀`: along the orbit of `w₀` the slope is at most `L / 2`, so along that of `wₙ`
  -- it is less than `L` for large `n`.
  obtain ⟨τ₀', hτ₀'L, hτ₀'⟩ := (hδN ‖τ₀‖₊ N₀ le_rfl w₀ hw₀q
    fun u hu ↦ hw₀ u hu.1).exists_map_range_prod_eq le_rfl
  obtain ⟨τ', hτ', hτ'lim⟩ := ContinuousLinearMap.exists_eventually_map_range_prod_eq_and_tendsto
    ((hcont N₀ hN₀0).tendsto.comp (tendsto_const_nhds.prodMk_nhds hw)) hτ hτ₀'
  simp only [Function.comp_apply] at hτ'
  have hτ'L : ∀ᶠ n in atTop, ‖τ' n‖₊ ≤ L :=
    ((continuous_nnNorm.tendsto _).comp hτ'lim).eventually
      (gt_mem_nhds (hτ₀'L.trans_lt (half_lt_self hL0))) |>.mono fun _ h ↦ h.le
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  filter_upwards [h₁, hτ', hτ'L, hwq, hwn] with n h₁ hτ' hτ'L hwq hwn s hs
  rcases lt_or_ge s N₀ with hsN | hsN
  · obtain ⟨τ'', h⟩ := h₁ s ⟨hs.1, hsN.le⟩
    exact ⟨τ'', h, fun h' ↦ absurd h' (not_le.2 hsN)⟩
  -- After the time `N₀`: split the derivative at the reading `y` of the orbit of `wₙ` at `N₀`, from
  -- which the orbit stays in the box for the time `s - N₀`.
  obtain ⟨hNsrc, -⟩ := hwn N₀ ⟨hN₀0, hsN.trans hs.2⟩
  set y := B.addLEquiv.symm (B.q (negGradientFlow g hf N₀ (B.read (w n)))) with hy
  have hyq : B.addL y ∈ B.q.target := by
    rw [hy, addL_addLEquiv_symm]
    exact B.q.map_source hNsrc
  have hready : B.read y = negGradientFlow g hf N₀ (B.read (w n)) :=
    B.read_addLEquiv_symm_q hNsrc
  have hsplit := B.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add_comp_addL (v := s - N₀) hwq
    hNsrc (by rw [sub_add_cancel]; exact (hwn s hs).1)
  rw [sub_add_cancel] at hsplit
  obtain ⟨τ'', hτ''L, hτ''⟩ := (hδ (s - N₀) (sub_nonneg.2 hsN) y hyq fun u hu ↦ by
    rw [hready, ← Flow.map_add]
    exact hwn (u + N₀) ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩).exists_map_range_prod_eq
      hτ'L
  refine ⟨τ'', ?_, fun _ ↦ hτ''L⟩
  rw [hsplit, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hτ', hτ'']

/-- **Along a passage through a box chart, the stable coordinate shrinks at every unit step.** Let
`F` agree on the closed box of radius `δ` with the time-one map `q ∘ φ 1 ∘ q.symm` read through
`B.addL`, and satisfy the box estimates with constant `k` in the stable coordinate. If the orbit
`φ u x`, `u ∈ [s, s + n]`, stays in the source of `q = B.q` with readings in that closed box, then
the stable coordinate of the reading at the time `s + n` has norm at most `k ^ n` times that at the
time `s`. -/
theorem norm_fst_addLEquiv_symm_q_negGradientFlow_add_le
    {F : B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {k ε : ℝ≥0}
    {T : B.unstable ≃L[ℝ] B.unstable} {x : M} {s : ℝ} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (F y) = B.q (negGradientFlow g hf 1 (B.read y))) →
    BoxEstimates F δ k ε T → ∀ n : ℕ,
    (∀ u ∈ Icc s (s + n), negGradientFlow g hf u x ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u x)) ∈
        closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
    ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n) x))).1‖ ≤
      k ^ n * ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf s x))).1‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF hbox n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hx
    push_cast at hx ⊢
    obtain ⟨hsrc, hy⟩ := hx (s + n) ⟨by linarith, by linarith⟩
    set y := B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n) x))
    -- The reading at the time `s + n + 1` is `F y`.
    have hFy : B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n + 1) x)) = F y := by
      rw [← B.addLEquiv_symm_addL (F y), hF y hy, B.read_addLEquiv_symm_q hsrc, ← Flow.map_add,
        add_comm 1]
    -- `F` keeps the unstable axis, so the stable coordinate of `F y` is at most `k ‖y.1‖`.
    have h0 : ((0 : B.stable), y.2) ∈
        closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ :=
      ⟨mem_closedBall_self (nonneg_of_mem_closedBall hy.1), hy.2⟩
    have h := hbox.norm_fst_sub_le y hy _ h0
    rw [hbox.fst_apply_zero_left y.2 hy.2] at h
    simp only [sub_zero, sub_self, norm_zero, mul_zero, add_zero] at h
    rw [← add_assoc, hFy, pow_succ, mul_comm _ (k : ℝ), mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (ih fun u hu ↦ hx u ⟨hu.1, by linarith [hu.2]⟩) k.coe_nonneg)

/-- **The slopes of tangent subspaces carried through a box chart become small.** Let `c` be a
nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient flow.
Then for every small `δ > 0` the following holds. Let `wₙ → w₀` in `B.stable × B.unstable`, with
`B.addL w₀` in the target of `q` and the orbit `φ u (B.read w₀)`, `u ≥ 0`, in the source of `q`
with readings in the open box of radius `δ` and on its stable axis; let `tₙ → ∞`, and, for large
`n`, let the orbit `φ u (B.read wₙ)`, `u ∈ [0, tₙ]`, stay in the source of `q` with readings in
that open box. Let `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`. Then for every `η > 0`, for large
`n`, the derivative at `B.addL wₙ` of the time map `q ∘ φ tₙ ∘ q.symm`, read in
`B.stable × B.unstable`, maps the graph `{(τₙ u, u)}` onto the graph of a linear map
`B.unstable →L[ℝ] B.stable` of norm at most `η`. -/
theorem eventually_exists_map_range_prod_eq_and_nnnorm_le_of_tendsto
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∀ η : ℝ≥0, 0 < η → ∀ᶠ n in atTop, ∃ τ' : B.unstable →L[ℝ] B.stable,
        Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp B.addL :
              B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
                B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
            (LinearMap.range
              ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
          LinearMap.range (τ'.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable) ∧
        ‖τ'‖₊ ≤ η := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The slopes stay at most `1` after a fixed time, and the time maps read in the box have the
  -- slab estimates with a slope bound `L ≥ 2`.
  have hslope := B.exists_forall_eventually_map_range_prod_eq_of_tendsto hc hind hind' 1 one_pos
    (B.eventually_forall_mapsConeGraphs hc hind one_pos)
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨k, m, ε, L, T, -, h2L, -, -, hev⟩ := hfwd 2 1 two_pos one_pos
  filter_upwards [hslope, hsum, hev, self_mem_nhdsWithin] with δ hδS hδΦ hslab hδ0 w w₀ t τ τ₀ hw
    hτ ht hw₀q hw₀ hwn η hη
  have hkm : k < m := hslab.κ_lt_one.trans hslab.one_lt_θ
  have hmk : (0 : ℝ≥0) < m - k := tsub_pos_of_lt hkm
  -- Near the unstable axis the unit steps follow the slope recursion with error `η'`, where
  -- `η' / (m - k) = θ < η` and `θ ≤ 1`.
  set θ : ℝ≥0 := min η 1 / 2
  have hθ0 : 0 < θ := half_pos (lt_min hη one_pos)
  have hθη : θ < η := (half_lt_self (lt_min hη one_pos)).trans_le (min_le_left _ _)
  have hθ1 : θ ≤ 1 := (NNReal.half_le_self _).trans (min_le_right _ _)
  set η' := θ * (m - k)
  have hη'θ : η' / (m - k) = θ := mul_div_cancel_right₀ _ hmk.ne'
  obtain ⟨ρ, hρ, hslabD⟩ :=
    hslab.slabBoxEstimates.exists_forall_mapsConeGraphs_mul_add_div_of_hasFDerivAt
      (mul_pos hθ0 hmk)
  obtain ⟨N₁, hN₁⟩ := ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod_of_le
    (Eₛ := B.stable) (Eᵤ := B.unstable) (S := 1) (S₁ := L) hkm (hη'θ.symm ▸ hθη)
    (by rw [hη'θ]; exact (add_le_add_right hθ1 1).trans (one_add_one_eq_two.trans_le h2L))
  -- After `J` unit steps in the box, the stable coordinate is less than `ρ`.
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos hρ (mem_Ioi.1 hδ0))
    (NNReal.coe_lt_coe.2 hslab.κ_lt_one)
  have hJ' : (k : ℝ) ^ J * δ < ρ := (lt_div_iff₀ (mem_Ioi.1 hδ0)).1 hJ
  obtain ⟨N₀, hN₀⟩ := hδS w w₀ t τ τ₀ hw hτ hw₀q hw₀ hwn
  set T₀ : ℝ := max (max N₀ 0) J
  have hT₀ : 0 ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  filter_upwards [hN₀, hwn, hwq, ht.eventually_ge_atTop (T₀ + N₁ + 1)] with n hN₀ hwn hxq htn
  -- Split `t n = s + j` with `s ∈ [T₀, T₀ + 1)` and `j ≥ N₁` unit steps.
  set j := ⌊t n - T₀⌋₊
  set s := t n - j
  have hj : (j : ℝ) ≤ t n - T₀ := Nat.floor_le (by linarith)
  have hsT₀ : T₀ ≤ s := by linarith
  have hs0 : 0 ≤ s := hT₀.trans hsT₀
  have hjN : N₁ ≤ j := Nat.le_floor (by linarith)
  obtain ⟨τ₁, hτ₁, hτ₁1⟩ := hN₀ s ⟨hs0, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  obtain ⟨l, hl, hlD, hD⟩ := B.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp hxq
    (hδΦ 1 ⟨by norm_num, le_rfl⟩) hwn j s hs0 (by simp [s])
  rw [show s + j = t n by simp [s]] at hD hlD
  -- Each unit step is at a reading near the unstable axis, so it follows the slope recursion.
  have hlD' : ∀ D ∈ l, ∀ R ≤ L, D.MapsConeGraphs R ((k * R + η') / m) := fun D hD' R hR ↦ by
    obtain ⟨u, hu, h⟩ := hlD D hD'
    have hJu : (J : ℝ) ≤ u := ((le_max_right _ _).trans hsT₀).trans hu.1
    have hbox : ∀ v ∈ Icc (u - J) (u - J + J),
        negGradientFlow g hf v (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf v (B.read (w n)))) ∈
          closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ := fun v hv ↦ by
      obtain ⟨h₁, h₂⟩ := hwn v ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
      exact ⟨h₁, ball_subset_closedBall h₂.1, ball_subset_closedBall h₂.2⟩
    have hc := B.norm_fst_addLEquiv_symm_q_negGradientFlow_add_le (hδΦ 1 ⟨by norm_num, le_rfl⟩)
      hslab.boxEstimates J hbox
    rw [sub_add_cancel] at hc
    have hyU := (hwn u ⟨hs0.trans hu.1, hu.2⟩).2
    have hδ' : ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf (u - J) (B.read (w n))))).1‖ ≤ δ :=
      (mem_ball_zero_iff.1 (hwn (u - J) ⟨by linarith, by linarith [hu.2]⟩).2.1).le
    refine hslabD _ hyU ?_ D h m R (zero_lt_one.trans hslab.one_lt_θ)
      (le_trans ?_ hslab.add_mul_le)
    · exact hc.trans_lt ((mul_le_mul_of_nonneg_left hδ' (by positivity)).trans_lt hJ')
    · gcongr
  obtain ⟨τ', hτ'η, hτ'⟩ := (hN₁ l (hl ▸ hjN) hlD').exists_map_range_prod_eq
    (hτ₁1 ((le_max_left _ _).trans ((le_max_left _ _).trans hsT₀)))
  refine ⟨τ', ?_, hτ'η⟩
  rw [hD, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hτ₁, hτ']

/-- **Tangent subspaces carried through a box chart tend to the unstable factor.** Let `c` be a
nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient flow.
Then for every small `δ > 0` the following holds. Let `wₙ → w₀` in `B.stable × B.unstable`, with
`B.addL w₀` in the target of `q` and the orbit `φ u (B.read w₀)`, `u ≥ 0`, in the source of `q`
with readings in the open box of radius `δ` and on its stable axis; let `tₙ → ∞`, and, for large
`n`, let the orbit `φ u (B.read wₙ)`, `u ∈ [0, tₙ]`, stay in the source of `q` with readings in
that open box. Let `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`. Then there are linear maps
`τₙ' : B.unstable →L[ℝ] B.stable` with `τₙ' → 0` such that, for large `n`, the derivative at
`B.addL wₙ` of the time map `q ∘ φ tₙ ∘ q.symm`, read in `B.stable × B.unstable`, maps the graph
`{(τₙ u, u)}` onto the graph `{(τₙ' w, w)}`. -/
theorem exists_tendsto_zero_and_eventually_map_range_prod_eq_of_tendsto
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∃ τ' : ℕ → B.unstable →L[ℝ] B.stable, Tendsto τ' atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp B.addL :
              B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
                B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
            (LinearMap.range
              ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
          LinearMap.range ((τ' n).prod (.id ℝ B.unstable) :
            B.unstable →ₗ[ℝ] B.stable × B.unstable) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  filter_upwards [B.eventually_exists_map_range_prod_eq_and_nnnorm_le_of_tendsto hc hind hind']
    with δ hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  have h := hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  -- The image graph at the time `tₙ`, where there is one, and `0` otherwise.
  classical
  set P : ℕ → (B.unstable →L[ℝ] B.stable) → Prop := fun n σ ↦
    Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp B.addL :
          B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
            B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
        (LinearMap.range
          ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
      LinearMap.range (σ.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)
  set τ' : ℕ → B.unstable →L[ℝ] B.stable := fun n ↦ if hn : ∃ σ, P n σ then hn.choose else 0
  have hτ' {n : ℕ} {σ : B.unstable →L[ℝ] B.stable} (hσ : P n σ) : τ' n = σ := by
    have hn : ∃ σ, P n σ := ⟨σ, hσ⟩
    simp only [τ', hn]
    exact ContinuousLinearMap.range_prod_id_injective (hn.choose_spec.symm.trans hσ)
  refine ⟨τ', (NormedAddGroup.tendsto_nhds_zero (f := τ')).2 fun r hr ↦ ?_, ?_⟩
  · filter_upwards [h (Real.toNNReal (r / 2)) (by simpa using hr)] with n hn
    obtain ⟨σ, hσ, hσr⟩ := hn
    rw [hτ' hσ, ← coe_nnNorm]
    exact (NNReal.coe_le_coe.2 hσr).trans_lt (by simp [hr, half_lt_self hr])
  · filter_upwards [h 1 one_pos] with n hn
    obtain ⟨σ, hσ, -⟩ := hn
    rwa [hτ' hσ]

end NegGradientBoxChart

end SymplecticGeometry

end

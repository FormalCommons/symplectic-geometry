/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Derivative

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
such bounds.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_forall_eventually_map_range_prod_eq_of_tendsto`:
  the statement above.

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
    B.read_eq_of_addL_eq_apply hNsrc (B.addL_addLEquiv_symm _)
  have hsplit := B.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add_comp_addL (v := s - N₀) hwq
    hNsrc (by rw [sub_add_cancel]; exact (hwn s hs).1)
  rw [sub_add_cancel] at hsplit
  obtain ⟨τ'', hτ''L, hτ''⟩ := (hδ (s - N₀) (sub_nonneg.2 hsN) y hyq fun u hu ↦ by
    rw [hready, ← Flow.map_add]
    exact hwn (u + N₀) ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩).exists_map_range_prod_eq
      hτ'L
  refine ⟨τ'', ?_, fun _ ↦ hτ''L⟩
  rw [hsplit, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hτ', hτ'']

end NegGradientBoxChart

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Order.Filter.AtTopBot.Basic
import SymplecticGeometry.Data.Set.Prod
import TauCeti.Topology.Instances.Real.Periodic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Inverting a periodic family of charts along the end of a half-cylinder

Let `κ : ℝ × F → M` be a family of maps from a complete real normed space `F` to a
manifold `M`, `1`-periodic in `t` and smooth on `univ ×ˢ ball 0 ρ`, with `κ (t, 0) = γ t` and each
`κ (t, ·)` injective with invertible differential on `ball 0 ρ`. A smooth map `u : ℝ × ℝ → M`,
`1`-periodic in its second variable, with `u (s, t) → γ t` as `s → ∞` locally uniformly in `t`,
can then be written for large `s` as `u (s, t) = κ (t, v (s, t))`, with `v` smooth, `1`-periodic
in `t`, small, and tending to `0` uniformly in `t`
(`exists_contDiffOn_eq_apply_of_tendsto_atTop`), and likewise as `s → -∞`
(`exists_contDiffOn_eq_apply_of_tendsto_atBot`, by the reflection `(s, t) ↦ (-s, t)`).

The map `v` is the second component of the inverse of `Ψ (t, y) = (t, κ (t, y))`, which is
injective on `univ ×ˢ ball 0 ρ`, applied to `(t, u (s, t))`. By the inverse function theorem
with a parameter, Tau Ceti's `TauCeti.isLocalDiffeomorphAt_fst_prodMk`, `Ψ` is a local
diffeomorphism there, so its inverse is smooth on the image by Tau Ceti's
`IsLocalDiffeomorphOn.contMDiffOn_invFunOn`. The image under `Ψ` of `univ ×ˢ ball 0 ε` is a
neighbourhood of every point `(t, γ t)` of the graph of `γ` (`IsLocalDiffeomorphAt.image_mem_nhds`)
and is invariant under the shift by `1` in `t`; by compactness of `[0, 1]`, `(t, u (s, t))` lies
in such a set for every `t` once `s` is large, by Tau Ceti's
`TauCeti.eventually_forall_of_periodic_of_forall_eventually_prod_nhds`. This makes `v` small, and
tend to `0` uniformly.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Theorem 4.5 (the inverse function theorem for manifolds)
-/

public section

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace SymplecticGeometry

section Periodic

variable {F E H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {κ : ℝ × F → M} {γ : ℝ → M} {ρ : ℝ} {u : ℝ × ℝ → M}

/-- A family of maps `κ (t, ·) : F → M`, `1`-periodic in `t`, smooth on `univ ×ˢ ball 0 ρ`, each
injective with invertible differential on `ball 0 ρ` and sending `0` to `γ t`, inverts a smooth
map `u : ℝ × ℝ → M` near the end `s → ∞` of a half-cylinder, if `u` is `1`-periodic in `t` and
tends to `γ t` as `s → ∞`, locally uniformly in `t`. For each `r ∈ (0, ρ]` there are `a` and a
map `v : ℝ × ℝ → F`, smooth on `Ioi a ×ˢ univ` and `1`-periodic in `t`, with `‖v (s, t)‖ < r` and
`u (s, t) = κ (t, v (s, t))` for `s > a`, and with `v (s, t) → 0` uniformly in `t` as
`s → ∞`. -/
theorem exists_contDiffOn_eq_apply_of_tendsto_atTop
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (hκγ : ∀ t, κ (t, 0) = γ t)
    (hκinj : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ))
    (hκinv : ∀ t, ∀ y ∈ ball (0 : F) ρ,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hu1 : ∀ s t, u (s, t + 1) = u (s, t))
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (γ t))) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ ∞ v (Ioi a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s > a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v (s, t)‖ < ε := by
  set S : Set (ℝ × F) := univ ×ˢ ball 0 ρ
  set Ψ : ℝ × F → ℝ × M := fun p ↦ (p.1, κ p) with hΨ
  have hSo : IsOpen S := isOpen_univ.prod isOpen_ball
  have hΨloc : IsLocalDiffeomorphOn (𝓘(ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ).prod I) ∞ Ψ S := fun p ↦
    TauCeti.isLocalDiffeomorphAt_fst_prodMk hκ hSo p.property BoundarylessManifold.isInteriorPoint
      (by simp) (hκinv _ _ p.property.2)
  have hΨinj : InjOn Ψ S := Set.injOn_fst_prod_iff.2 fun t _ ↦ hκinj t
  -- The inverse of `Ψ` on its image, and `v` its second component along `(t, u (s, t))`.
  set Λ := invFunOn Ψ S with hΛ
  set w : ℝ × ℝ → ℝ × M := fun z ↦ (z.2, u z) with hw
  set v : ℝ × ℝ → F := fun z ↦ (Λ (w z)).2 with hv
  -- For `0 < ε ≤ ρ`, the point `(t, u (s, t))` is the image of a point of `univ ×ˢ ball 0 ε`
  -- for every `t` once `s` is large.
  have hevent : ∀ ε, 0 < ε → ε ≤ ρ →
      ∀ᶠ s in atTop, ∀ t, w (s, t) ∈ Ψ '' (univ ×ˢ ball 0 ε) := by
    intro ε hε hερ
    -- by compactness of `[0, 1]` and periodicity, it suffices to work near each `t ∈ [0, 1]`
    refine TauCeti.eventually_forall_of_periodic_of_forall_eventually_prod_nhds one_pos
      (p := fun z ↦ w z ∈ Ψ '' (univ ×ˢ ball 0 ε))
      (fun _ _ ↦ by simp [hw, hu1, hΨ, hκper]) fun t _ ↦ ?_
    -- `Ψ '' (univ ×ˢ ball 0 ε)` is a neighbourhood of `(t, γ t)`, which `w` tends to
    have hpt : (t, (0 : F)) ∈ S := ⟨mem_univ _, mem_ball_self (hε.trans_le hερ)⟩
    have hnhds : Ψ '' (univ ×ˢ ball 0 ε) ∈ 𝓝 (Ψ (t, 0)) :=
      (hΨloc ⟨_, hpt⟩).image_mem_nhds
        ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_self hε⟩)
    rw [show Ψ (t, 0) = (t, γ t) by simp [hΨ, hκγ]] at hnhds
    exact tendsto_snd.prodMk_nhds (hlim t) hnhds
  -- Where `(t, u (s, t))` is the image of `(t', y)` with `‖y‖ < ε ≤ ρ`, `v (s, t) = y`.
  have hv_eq : ∀ {ε : ℝ}, ε ≤ ρ → ∀ z, w z ∈ Ψ '' (univ ×ˢ ball 0 ε) →
      ‖v z‖ < ε ∧ u z = κ (z.2, v z) := by
    intro ε hερ z ⟨q, hq, hqz⟩
    have hqS : q ∈ S := ⟨mem_univ _, ball_subset_ball hερ hq.2⟩
    have hΛq : Λ (w z) = q := by rw [← hqz]; exact hΨinj.leftInvOn_invFunOn hqS
    have hq1 : q.1 = z.2 := congrArg Prod.fst hqz
    have hq2 : κ q = u z := congrArg Prod.snd hqz
    refine ⟨?_, ?_⟩
    · simpa [hv, hΛq] using hq.2
    · simp only [hv, hΛq]
      rw [← hq2, ← hq1]
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hevent r hr hrρ)
  refine ⟨a, v, ?_, ?_, ?_, ?_⟩
  · -- smoothness: `v = Prod.snd ∘ Λ ∘ w`, with `Λ` smooth on the image of `Ψ`.
    have hΛ : ContMDiffOn (𝓘(ℝ).prod I) (𝓘(ℝ).prod 𝓘(ℝ, F)) ∞ Λ (Ψ '' S) :=
      hΨloc.contMDiffOn_invFunOn hSo hΨinj
    have hwS : MapsTo w (Ioi a ×ˢ univ) (Ψ '' S) := by
      rintro ⟨s, t⟩ ⟨hs, -⟩
      exact image_mono (prod_mono subset_rfl (ball_subset_ball hrρ)) (ha s (le_of_lt hs) t)
    have hwd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) ∞ w :=
      contDiff_snd.contMDiff.prodMk hu
    have hvm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) ∞ v (Ioi a ×ˢ univ) :=
      contMDiff_snd.comp_contMDiffOn (hΛ.comp hwd.contMDiffOn hwS)
    exact contMDiffOn_iff_contDiffOn.1 hvm
  · -- periodicity: `Λ` commutes with the shift on the image, and is a constant elsewhere.
    intro s t
    simp only [hv, hw, hu1]
    by_cases hmem : (t, u (s, t)) ∈ Ψ '' S
    · obtain ⟨q, hq, hqz⟩ := hmem
      have hq' : (q.1 + 1, q.2) ∈ S := ⟨mem_univ _, hq.2⟩
      have hqz' : Ψ (q.1 + 1, q.2) = (t + 1, u (s, t)) := by
        have h1 : q.1 = t := congrArg Prod.fst hqz
        have h2 : κ q = u (s, t) := congrArg Prod.snd hqz
        simp only [hΨ, hκper]
        exact Prod.ext (by simp [h1]) h2
      rw [← hqz, ← hqz', hΛ, hΨinj.leftInvOn_invFunOn hq, hΨinj.leftInvOn_invFunOn hq']
    · have hmem' : (t + 1, u (s, t)) ∉ Ψ '' S := by simpa [hΨ, S, hκper] using hmem
      rw [hΛ, invFunOn_neg hmem, invFunOn_neg hmem']
  · intro s hs t
    exact hv_eq hrρ _ (ha s hs.le t)
  · intro ε hε
    filter_upwards [hevent (min ε ρ) (lt_min hε (hr.trans_le hrρ)) (min_le_right _ _)]
      with s hs t
    exact (hv_eq (min_le_right _ _) _ (hs t)).1.trans_le (min_le_left _ _)

/-- The statement of `exists_contDiffOn_eq_apply_of_tendsto_atTop` at the other end of the
cylinder: if `u (s, t) → γ t` as `s → -∞`, locally uniformly in `t`, then for each `r ∈ (0, ρ]`
there are `a` and `v : ℝ × ℝ → F`, smooth on `Iio a ×ˢ univ` and `1`-periodic in `t`, with
`‖v (s, t)‖ < r` and `u (s, t) = κ (t, v (s, t))` for `s < a`, and with `v (s, t) → 0` uniformly
in `t` as `s → -∞`. -/
theorem exists_contDiffOn_eq_apply_of_tendsto_atBot
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ ball 0 ρ))
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (hκγ : ∀ t, κ (t, 0) = γ t)
    (hκinj : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ))
    (hκinv : ∀ t, ∀ y ∈ ball (0 : F) ρ,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hu1 : ∀ s t, u (s, t + 1) = u (s, t))
    (hlim : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (γ t))) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ ∞ v (Iio a ×ˢ univ) ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ s < a, ∀ t, ‖v (s, t)‖ < r ∧ u (s, t) = κ (t, v (s, t))) ∧
      ∀ ε > 0, ∀ᶠ s in atBot, ∀ t, ‖v (s, t)‖ < ε := by
  -- the cylinder `(s, t) ↦ u (-s, t)` tends to `γ` at `+∞`
  have hrefl : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ (-z.1, z.2) := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨a, v, hvs, hvp, hvκ, hv0⟩ := exists_contDiffOn_eq_apply_of_tendsto_atTop hκ hκper hκγ
    hκinj hκinv (u := fun z ↦ u (-z.1, z.2)) (hu.comp hrefl.contMDiff) (fun s t ↦ hu1 (-s) t)
    (fun t ↦ (hlim t).comp (tendsto_neg_atTop_atBot.prodMap tendsto_id)) hr hrρ
  refine ⟨-a, fun z ↦ v (-z.1, z.2), hvs.comp hrefl.contDiffOn fun z hz ↦
      ⟨lt_neg_of_lt_neg hz.1, mem_univ _⟩, fun s t ↦ hvp (-s) t, fun s hs t ↦ ?_, fun ε hε ↦
      tendsto_neg_atBot_atTop.eventually (hv0 ε hε)⟩
  simpa only [neg_neg] using hvκ (-s) (lt_neg_of_lt_neg hs) t

end Periodic

end SymplecticGeometry

end

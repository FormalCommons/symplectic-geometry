/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Maps close to an injective map cover a ball

Let `F` be continuous and injective on a compact set `W`, with values in a finite-dimensional
real normed space, and let `F '' W` contain the closed ball of radius `r` about `c`. A map `G`
continuous on `W` that stays within `ε` of `F` on `W` then takes every value `y` with
`‖y - c‖ + ε ≤ r`, at a point `x` of `W` with `‖F x - c‖ ≤ ‖y - c‖ + ε`. The proof applies
Tau Ceti's Brouwer fixed-point theorem `TauCeti.brouwerFixedPoint_closedBall` to the map
`v ↦ v - G (F⁻¹ v) + y` of that ball, `F⁻¹` being continuous since `W` is compact.

For a family `F (t, ·)` continuous on `A ×ˢ W`, with `F (t₀, ·)` injective on `W` and
`F (t₀, ·) '' W` a neighbourhood of `F (t₀, x₀)`, the maps `F (t, ·)` for `t` near `t₀` in `A`
are uniformly close to `F (t₀, ·)` on `W` (Mathlib's `IsCompact.mem_uniformity_of_prod`), so
they take every value near `F (t₀, x₀)`, at points that tend to `x₀` by the continuity of the
inverse of `F (t₀, ·)`.

## Main results

* `ContinuousOn.exists_mem_eq_of_norm_sub_le`: a map uniformly close to `F` on `W` takes every
  value of a smaller ball.
* `ContinuousOn.exists_tendsto_eq_add_of_injOn`: the parametric form, with points chosen so that
  they tend to `x₀`.
-/

public section

open Filter Metric Set Topology

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **A map close to an injective map covers a ball.** Let `F` be continuous and injective on a
compact set `W`, with `F '' W` containing the closed ball of radius `r` about `c`, and let `G`
be continuous on `W` with `‖G x - F x‖ ≤ ε` for `x ∈ W`, where `0 ≤ ε`. Then every `y` with
`‖y - c‖ + ε ≤ r` is the value of `G` at a point `x ∈ W` with `‖F x - c‖ ≤ ‖y - c‖ + ε`. -/
theorem ContinuousOn.exists_mem_eq_of_norm_sub_le {F G : X → V} {W : Set X} (hW : IsCompact W)
    (hF : ContinuousOn F W) (hFi : InjOn F W) (hG : ContinuousOn G W) {c : V} {r ε : ℝ}
    (hball : closedBall c r ⊆ F '' W) (hε : 0 ≤ ε) (hFG : ∀ x ∈ W, ‖G x - F x‖ ≤ ε) {y : V}
    (hy : ‖y - c‖ + ε ≤ r) :
    ∃ x ∈ W, G x = y ∧ ‖F x - c‖ ≤ ‖y - c‖ + ε := by
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW
  -- `F` restricted to `W` is a closed embedding, hence a homeomorphism onto its range.
  have hemb : IsClosedEmbedding fun x : W ↦ F x :=
    (hF.comp_continuous continuous_subtypeVal Subtype.property).isClosedEmbedding
      fun x x' h ↦ Subtype.ext (hFi x.property x'.property h)
  let ψ : range (fun x : W ↦ F x) ≃ₜ W := hemb.isEmbedding.toHomeomorph.symm
  have hψ : ∀ v, F (ψ v) = v := fun v ↦
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply v)
  have hsub : closedBall c r ⊆ range (fun x : W ↦ F x) := fun v hv ↦ by
    obtain ⟨x, hx, rfl⟩ := hball hv
    exact ⟨⟨x, hx⟩, rfl⟩
  -- The inverse of `F` on the ball.
  let ι : closedBall c r → W := fun v ↦ ψ ⟨v, hsub v.property⟩
  have hι : Continuous ι := ψ.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have hGι : Continuous fun v ↦ G (ι v) :=
    (hG.comp_continuous continuous_subtypeVal Subtype.property).comp hι
  have hr : 0 ≤ r := by linarith [norm_nonneg (y - c)]
  have hbound : ∀ x ∈ W, ‖F x - G x + y - c‖ ≤ ‖y - c‖ + ε := fun x hx ↦ by
    rw [show F x - G x + y - c = -(G x - F x) + (y - c) by abel, add_comm ‖y - c‖]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; gcongr; exact hFG x hx)
  -- The map `v ↦ v - G (F⁻¹ v) + y` sends the ball into itself.
  have hT : ∀ v : closedBall c r, (v : V) - G (ι v) + y ∈ closedBall c r := fun v ↦ by
    rw [mem_closedBall, dist_eq_norm]
    conv_lhs => rw [← hψ ⟨v, hsub v.property⟩]
    exact (hbound _ (ι v).property).trans hy
  obtain ⟨v, hv⟩ := TauCeti.brouwerFixedPoint_closedBall c hr
    ⟨fun v ↦ ⟨_, hT v⟩, ((continuous_subtypeVal.sub hGι).add continuous_const).subtype_mk _⟩
  have hfix : (v : V) - G (ι v) + y = v := congrArg Subtype.val hv
  have hGy : G (ι v) = y := by linear_combination (norm := abel) -hfix
  refine ⟨ι v, (ι v).property, hGy, ?_⟩
  simpa [hGy] using hbound _ (ι v).property
variable {T : Type*} [TopologicalSpace T]

/-- **Maps close to an injective map take every nearby value, near the point.** Let `F` be
continuous on `A ×ˢ W` with `W` compact, `t₀ ∈ A` and `x₀ ∈ W`, such that `F (t₀, ·)` is
injective on `W` and `F (t₀, ·) '' W` is a neighbourhood of `F (t₀, x₀)`. Then there is a map
`σ` such that for `t ∈ A` near `t₀` and `ξ` near `0`, the point `σ (t, ξ)` lies in `W` with
`F (t, σ (t, ξ)) = F (t₀, x₀) + ξ`, and `σ (t, ξ)` tends to `x₀` as `t → t₀` in `A` and
`ξ → 0`. -/
theorem ContinuousOn.exists_tendsto_eq_add_of_injOn {F : T × X → V} {A : Set T} {W : Set X}
    {t₀ : T} {x₀ : X} (hW : IsCompact W) (hF : ContinuousOn F (A ×ˢ W)) (ht₀ : t₀ ∈ A)
    (hx₀ : x₀ ∈ W) (hinj : InjOn (fun x ↦ F (t₀, x)) W)
    (hnhds : (fun x ↦ F (t₀, x)) '' W ∈ 𝓝 (F (t₀, x₀))) :
    ∃ σ : T × V → X, (∀ᶠ p in 𝓝[A] t₀ ×ˢ 𝓝 0, σ p ∈ W ∧ F (p.1, σ p) = F (t₀, x₀) + p.2) ∧
      Tendsto σ (𝓝[A] t₀ ×ˢ 𝓝 0) (𝓝 x₀) := by
  classical
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW
  set c := F (t₀, x₀)
  set F₀ := fun x ↦ F (t₀, x)
  have hFt : ∀ t ∈ A, ContinuousOn (fun x ↦ F (t, x)) W := fun t ht ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
  have hF₀ : ContinuousOn F₀ W := hFt t₀ ht₀
  -- `σ (t, ξ)` is a solution in `W` at which `‖F₀ x - c‖` is least, when there is a solution.
  let Good : T × V → X → Prop := fun p x ↦ x ∈ W ∧ F (p.1, x) = c + p.2 ∧
    ∀ x' ∈ W, F (p.1, x') = c + p.2 → ‖F₀ x - c‖ ≤ ‖F₀ x' - c‖
  let σ : T × V → X := fun p ↦ if h : ∃ x, Good p x then h.choose else x₀
  have hσ : ∀ p, (∃ x, Good p x) → Good p (σ p) := fun p h ↦ by
    simp only [σ, h, ↓reduceDIte]
    exact h.choose_spec
  -- The solutions in `W` form a compact set, so a least one exists once there is a solution.
  have hex : ∀ p : T × V, p.1 ∈ A → ∀ x' ∈ W, F (p.1, x') = c + p.2 → ∃ x, Good p x := by
    intro p hp x' hx' hFx'
    have hZ : IsCompact (((↑) : W → X) '' {y : W | F (p.1, y) = c + p.2}) :=
      (isClosed_eq ((hFt p.1 hp).comp_continuous continuous_subtypeVal Subtype.property)
        continuous_const).isCompact.image continuous_subtypeVal
    have hZW : ((↑) : W → X) '' {y : W | F (p.1, y) = c + p.2} ⊆ W := by
      rintro _ ⟨y, -, rfl⟩
      exact y.property
    obtain ⟨_, ⟨⟨x, hxW⟩, hx, rfl⟩, hmin⟩ := hZ.exists_isMinOn ⟨x', ⟨x', hx'⟩, hFx', rfl⟩
      ((continuous_norm.comp_continuousOn (hF₀.sub continuousOn_const)).mono hZW)
    exact ⟨x, hxW, hx, fun y hy hFy ↦ isMinOn_iff.1 hmin y ⟨⟨y, hy⟩, hFy, rfl⟩⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  -- The inverse of `F₀` on its image is continuous at `c`.
  have hinv : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ x ∈ W, ‖F₀ x - c‖ < δ → x ∈ U := by
    intro U hU
    have hemb : IsClosedEmbedding fun x : W ↦ F₀ x :=
      (hF₀.comp_continuous continuous_subtypeVal Subtype.property).isClosedEmbedding
        fun x x' h ↦ Subtype.ext (hinj x.property x'.property h)
    have hU' : ((↑) : W → X) ⁻¹' U ∈ 𝓝 (⟨x₀, hx₀⟩ : W) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
    rw [hemb.isInducing.nhds_eq_comap] at hU'
    obtain ⟨s, hs, hsU⟩ := mem_comap.1 hU'
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨δ, hδ, fun x hx hlt ↦ hsU (a := (⟨x, hx⟩ : W)) (mem_preimage.2
      (hδs (mem_ball_iff_norm.2 hlt)))⟩
  -- Near `(t₀, 0)` there is a solution `x'` with `F₀ x'` as close to `c` as wanted.
  have hkey : ∀ δ > 0, ∀ᶠ p in 𝓝[A] t₀ ×ˢ 𝓝 (0 : V),
      p.1 ∈ A ∧ ∃ x' ∈ W, F (p.1, x') = c + p.2 ∧ ‖F₀ x' - c‖ < δ := by
    intro δ hδ
    have hη : 0 < min (δ / 3) (r / 2) := lt_min (by linarith) (by linarith)
    have hη₁ := min_le_left (δ / 3) (r / 2)
    have hη₂ := min_le_right (δ / 3) (r / 2)
    obtain ⟨v, hv, hvu⟩ := hW.mem_uniformity_of_prod (f := Function.curry F)
      (by rwa [Function.uncurry_curry]) ht₀ (Metric.dist_mem_uniformity hη)
    filter_upwards [prod_mem_prod (inter_mem hv
      self_mem_nhdsWithin) (ball_mem_nhds (0 : V) hη)] with p hp
    obtain ⟨⟨hpu, hpA⟩, hp0⟩ := hp
    have hp0' : ‖p.2‖ < min (δ / 3) (r / 2) := by simpa using hp0
    obtain ⟨x', hx'W, hx'F, hx'n⟩ := hF₀.exists_mem_eq_of_norm_sub_le
      (G := fun x ↦ F (p.1, x)) hW hinj (hFt _ hpA) hball hη.le
      (fun x hx ↦ by
        have h := hvu p.1 hpu x hx
        rw [mem_ofPred_eq, Function.curry_apply, Function.curry_apply, dist_eq_norm] at h
        exact h.le) (y := c + p.2)
      (by rw [add_sub_cancel_left]; linarith)
    rw [add_sub_cancel_left] at hx'n
    exact ⟨hpA, x', hx'W, hx'F, by linarith⟩
  refine ⟨σ, ?_, fun U hU ↦ ?_⟩
  · filter_upwards [hkey 1 one_pos] with p hp
    obtain ⟨hpA, x', hx'W, hx'F, -⟩ := hp
    obtain ⟨h₁, h₂, -⟩ := hσ p (hex p hpA x' hx'W hx'F)
    exact ⟨h₁, h₂⟩
  · obtain ⟨δ, hδ, hδU⟩ := hinv U hU
    rw [mem_map]
    filter_upwards [hkey δ hδ] with p hp
    obtain ⟨hpA, x', hx'W, hx'F, hx'δ⟩ := hp
    obtain ⟨h₁, -, h₃⟩ := hσ p (hex p hpA x' hx'W hx'F)
    exact hδU _ h₁ ((h₃ x' hx'W hx'F).trans_lt hx'δ)

end

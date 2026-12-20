/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransverseSlice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Slicing the image of Lipschitz graphs under a strictly differentiable map

Let `Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'` be strictly differentiable at a point `x₀ = (0, u₀)` of the unstable
factor, with `Ψ x₀ = (s₀, 0)` in the stable factor, and suppose that its derivative `D` is
injective on the unstable factor, with image `V` transverse to the stable factor `Eₛ' × {0}`. Take
a family of maps `h p : Eᵤ → Eₛ`, continuous in the parameter `p`, which tend to `0` near `u₀` in
the Lipschitz sense as `p → p₀`: their graphs approach the unstable factor, with slopes tending to
zero. This file shows that, for `p` near `p₀`, the images under `Ψ` of these graphs are sliced, by
the affine subspaces `s₀ + s + C × Eᵤ'` for `s` in `W = {x | (x, 0) ∈ V}` and `C` a complement of
`W`, into graphs of maps `γ p s : Eᵤ' → Eₛ'` with one Lipschitz constant, continuous in
`(p, s, z)`.

In the gluing of broken trajectories through several boxes, `h` is the family of exits of one box
(`SymplecticGeometry.exists_graph_eq_exits`, indexed by the gluing parameter and the disc, with
limit at the gluing parameter `0`), and `Ψ` is the transition to the next box; the slices are the
entrance discs of that box.

## Main results

* `SymplecticGeometry.exists_lipschitzOnWith_slice_image_graph`: the slicing of the images of the
  graphs, with a uniform Lipschitz constant, the description of each image as the union of the
  slices, the continuity in `(p, s, z)`, and the slices of the image of the unstable factor itself.

## Implementation notes

The images are read as maps on a ball of `V`: through the inverse of `D` on `V`, a point `v` of
`V` gives the point `u₀ + D⁻¹ v` of `Eᵤ`, and `v ↦ Ψ (h p (u₀ + D⁻¹ v), u₀ + D⁻¹ v) - Ψ x₀` is
the image of the graph of `h p`, translated. Because `Ψ` approximates `D` near `x₀`
(`HasStrictFDerivAt.approximates_deriv_on_nhds`) and `h p` is small in the Lipschitz sense, this
map minus the inclusion of `V` is `ε`-Lipschitz on a ball of `V`, and its value at `0` is small
compared with the radius of the ball. The slicing of
`SymplecticGeometry.exists_lipschitzOnWith_slice_forall_radius` then applies. That form, in which
`ε` does not depend on the radius, is needed because the radius must be chosen after `ε`: the
neighbourhood of `x₀` on which `Ψ` approximates `D` within `ε` shrinks with `ε`.

Tau Ceti's two-box corner model,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, carries the exits of a linear
box to the next box by the inverse function theorem, applied to the composite of the transition
with an explicit exit map, which is strictly differentiable
(`TauCeti.hasStrictFDerivAt_toLp_smul_smul`). Exits of a nonlinear box are only Lipschitz graphs,
so here the strict derivative of the transition alone is used, together with Lipschitz bounds.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Function Metric Set Filter Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ Eₛ' Eᵤ' : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [FiniteDimensional ℝ Eᵤ]
  [NormedAddCommGroup Eₛ'] [NormedSpace ℝ Eₛ'] [FiniteDimensional ℝ Eₛ']
  [NormedAddCommGroup Eᵤ'] [NormedSpace ℝ Eᵤ'] [FiniteDimensional ℝ Eᵤ']

/-- **Slicing the images of Lipschitz graphs near the unstable factor.** Let
`Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'` be strictly differentiable at `(0, u₀)`, with derivative `D`, and
`Ψ (0, u₀) = (s₀, 0)`. Suppose that `u ↦ D (0, u)` is injective and that its range `V` and the
stable factor `Eₛ' × {0}` span `Eₛ' × Eᵤ'`; let `W = {x | (x, 0) ∈ V}` and `C` be a complement of
`W` in `Eₛ'`. Let `h p : Eᵤ → Eₛ`, for `p ∈ A`, be continuous in `p` at each point of the closed
ball of radius `R` around `u₀`, and, for every `δ > 0`, `δ`-Lipschitz with sup norm at most `δ`
on that ball for all `p ∈ A` near `p₀`. Then there are a constant `L`, radii `ρ`, `ρ'`, `δ > 0`,
a neighbourhood `U` of `p₀` and maps `γ p s : Eᵤ' → Eₛ'`, for `s ∈ W`, such that for `p ∈ U ∩ A`
and `‖s‖ ≤ δ`:
* `γ p s` is `L`-Lipschitz on the closed ball of radius `δ` of `Eᵤ'`;
* its graph `{(γ p s z, z)}` over that ball lies in the image under `Ψ` of the graph
  `{(h p u, u)}` over the closed ball of radius `ρ'` around `u₀`, and in the affine subspace
  `s₀ + s + C × Eᵤ'`;
* conversely, every point `Ψ (h p u, u)`, `‖u - u₀‖ ≤ ρ`, that lies in `s₀ + s + C × Eᵤ'`, with
  second component in the ball of radius `δ`, is on that graph;
* `γ p s z` is continuous in `(p, s, z)` on `U ∩ A` times these balls;
* if `p₀ ∈ A`, the graphs of the `γ p₀ s` lie in the image under `Ψ` of the unstable factor over
  the ball of radius `ρ'` around `u₀`. -/
theorem exists_lipschitzOnWith_slice_image_graph {Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'}
    {D : Eₛ × Eᵤ →L[ℝ] Eₛ' × Eᵤ'} {u₀ : Eᵤ} {s₀ : Eₛ'} (hΨ : HasStrictFDerivAt Ψ D (0, u₀))
    (hΨ₀ : Ψ (0, u₀) = (s₀, 0)) (hD : Injective (D ∘L ContinuousLinearMap.inr ℝ Eₛ Eᵤ))
    {V : Submodule ℝ (Eₛ' × Eᵤ')}
    (hDV : (LinearMap.range (LinearMap.inr ℝ Eₛ Eᵤ)).map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ' × Eᵤ') = V)
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ' Eᵤ') = ⊤) {C : Submodule ℝ Eₛ'}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) C)
    {R : ℝ} (hR : 0 < R) {P : Type*} [TopologicalSpace P] {A : Set P} {p₀ : P}
    {h : P → Eᵤ → Eₛ} (hhc : ∀ u ∈ closedBall u₀ R, ContinuousOn (fun p ↦ h p u) A)
    (hh : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ p in 𝓝[A] p₀,
      LipschitzOnWith δ (h p) (closedBall u₀ R) ∧ ∀ u ∈ closedBall u₀ R, ‖h p u‖ ≤ δ) :
    ∃ L : ℝ≥0, ∃ ρ > (0 : ℝ), ∃ ρ' > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ U ∈ 𝓝 p₀,
      ∃ γ : P → V.comap (LinearMap.inl ℝ Eₛ' Eᵤ') → Eᵤ' → Eₛ',
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        LipschitzOnWith L (γ p s) (closedBall 0 δ)) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ z ∈ closedBall (0 : Eᵤ') δ,
        (γ p s z, z) ∈ Ψ '' ((fun u ↦ (h p u, u)) '' closedBall u₀ ρ') ∧ γ p s z - s₀ - s ∈ C) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ u ∈ closedBall u₀ ρ,
        (Ψ (h p u, u)).1 - s₀ - s ∈ C → (Ψ (h p u, u)).2 ∈ closedBall 0 δ →
        γ p s (Ψ (h p u, u)).2 = (Ψ (h p u, u)).1) ∧
      ContinuousOn (fun q : P × V.comap (LinearMap.inl ℝ Eₛ' Eᵤ') × Eᵤ' ↦ γ q.1 q.2.1 q.2.2)
        ((U ∩ A) ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) ∧
      (p₀ ∈ A → ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ z ∈ closedBall (0 : Eᵤ') δ,
        (γ p₀ s z, z) ∈ Ψ '' ((fun u ↦ ((0 : Eₛ), u)) '' closedBall u₀ ρ')) := by
  have hVD : ∀ x, x ∈ V ↔ ∃ u, D (0, u) = x := fun x ↦ by simp [← hDV]
  obtain ⟨σ, -, H⟩ := exists_lipschitzOnWith_slice_forall_radius hV hC
  obtain ⟨ε, hε, δ₁, hδ₁, H⟩ := H (‖σ‖₊ + 1) (lt_add_one _)
  -- The inverse `Kf` of `u ↦ D (0, u)` on `V`, which is `K`-Lipschitz.
  obtain ⟨K, -, hK⟩ :=
    (D ∘L ContinuousLinearMap.inr ℝ Eₛ Eᵤ).toLinearMap.injective_iff_antilipschitz.1 hD
  set Kf : V → Eᵤ := fun v ↦ ((hVD v).1 v.property).choose
  have hKD : ∀ v : V, D (0, Kf v) = v := fun v ↦ ((hVD v).1 v.property).choose_spec
  have hKu : ∀ (v : V) (u : Eᵤ), D (0, u) = v → Kf v = u := fun v u hu ↦ hD (by simp [hKD, hu])
  have hK0 : Kf 0 = 0 := hKu 0 0 (by rw [Prod.mk_zero_zero, map_zero, Submodule.coe_zero])
  have hKlip : ∀ v w : V, ‖Kf v - Kf w‖ ≤ K * ‖v - w‖ := fun v w ↦ by
    have h := hK.le_mul_dist (Kf v) (Kf w)
    simp only [dist_eq_norm, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, hKD] at h
    rwa [← Submodule.coe_sub, Submodule.norm_coe] at h
  -- `Ψ` approximates `D` within `c` on a closed ball of radius `r` around `x₀`.
  set c : ℝ≥0 := ε / (2 * (K + 1))
  have hc : 0 < c := by positivity
  have hcK : (c : ℝ) * K ≤ ε / 2 := by
    simp only [c, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
      NNReal.coe_one]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [ε.coe_nonneg, K.coe_nonneg]
  obtain ⟨s, hs, hΨs⟩ := hΨ.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hΨr := hΨs.mono_set hrs
  set ρ := min r R / (K + 1)
  have hρ : 0 < ρ := by positivity
  have hKρ : K * ρ ≤ min r R := by
    simp only [ρ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [le_min hr.le hR.le, K.coe_nonneg]
  -- The bound `δ` on the Lipschitz constant and the sup norm of the maps `h p`.
  obtain ⟨δ, hδ1, hδr, hδK, hδ0, hδ⟩ : ∃ δ : ℝ, δ ≤ 1 ∧ δ ≤ r ∧ ‖D‖ * δ * K ≤ ε / 2 ∧
      (‖D‖ + c) * δ ≤ ε * ρ ∧ 0 < δ := by
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := gt_mem_nhds one_pos
    have h₂ : ∀ᶠ δ : ℝ in 𝓝 0, δ < r := gt_mem_nhds hr
    have h₃ : ∀ᶠ δ : ℝ in 𝓝 0, ‖D‖ * δ * K < ε / 2 :=
      (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds (by simp [hε]))
    have h₄ : ∀ᶠ δ : ℝ in 𝓝 0, (‖D‖ + c) * δ < ε * ρ :=
      (Continuous.tendsto (by fun_prop) 0).eventually
        (gt_mem_nhds (by simp only [mul_zero]; positivity))
    obtain ⟨δ, h, hδ⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0)
      (h₁.and (h₂.and (h₃.and h₄)))).and self_mem_nhdsWithin).exists
    exact ⟨δ, h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le, hδ⟩
  lift δ to ℝ≥0 using hδ.le
  obtain ⟨U, hU, hUA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hh δ (by exact_mod_cast hδ))
  -- The graph of `h p`, read on `V`.
  set g : P → V → Eₛ × Eᵤ := fun p v ↦ (h p (u₀ + Kf v), u₀ + Kf v)
  have hKball : ∀ v ∈ closedBall (0 : V) ρ, u₀ + Kf v ∈ closedBall u₀ (min r R) := fun v hv ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    calc ‖Kf v‖ = ‖Kf v - Kf 0‖ := by rw [hK0, sub_zero]
      _ ≤ K * ‖v - 0‖ := hKlip v 0
      _ ≤ K * ρ := by gcongr; simpa using hv
      _ ≤ min r R := hKρ
  have hKR : ∀ v ∈ closedBall (0 : V) ρ, u₀ + Kf v ∈ closedBall u₀ R := fun v hv ↦
    closedBall_subset_closedBall (min_le_right _ _) (hKball v hv)
  have hgr : ∀ p ∈ U ∩ A, ∀ v ∈ closedBall (0 : V) ρ, g p v ∈ closedBall ((0 : Eₛ), u₀) r :=
    fun p hp v hv ↦ by
      rw [mem_closedBall_iff_norm, norm_prod_le_iff]
      refine ⟨by simpa using ((hUA hp).2 _ (hKR v hv)).trans hδr, ?_⟩
      have h := closedBall_subset_closedBall (min_le_left _ _) (hKball v hv)
      rw [mem_closedBall_iff_norm] at h
      simpa [g] using h
  set f : P → V → Eₛ' × Eᵤ' := fun p v ↦ Ψ (g p v) - Ψ (0, u₀)
  -- `f p 0` is small: `‖Ψ (h p u₀, u₀) - Ψ (0, u₀)‖ ≤ (c + ‖D‖) δ`.
  have hf0 : ∀ p ∈ U ∩ A, ‖f p 0‖ ≤ ε * ρ := by
    intro p hp
    have hy : g p 0 - (0, u₀) = (h p u₀, 0) := by simp [g, hK0]
    have hyn : ‖g p 0 - (0, u₀)‖ ≤ δ := by
      rw [hy, norm_prod_le_iff]
      exact ⟨(hUA hp).2 _ (mem_closedBall_self hR.le), by simp⟩
    have h1 := hΨr _ (hgr p hp 0 (mem_closedBall_self hρ.le)) _
      (mem_closedBall_self hr.le)
    calc ‖f p 0‖ = ‖(Ψ (g p 0) - Ψ (0, u₀) - D (g p 0 - (0, u₀))) + D (g p 0 - (0, u₀))‖ := by
          simp [f]
      _ ≤ c * ‖g p 0 - (0, u₀)‖ + ‖D‖ * ‖g p 0 - (0, u₀)‖ :=
          (norm_add_le _ _).trans (add_le_add h1 (D.le_opNorm _))
      _ ≤ (‖D‖ + c) * δ := by
          have := mul_le_mul_of_nonneg_left hyn (add_nonneg (norm_nonneg D) c.coe_nonneg)
          linarith
      _ ≤ ε * ρ := hδ0
  -- `f p - id` is `ε`-Lipschitz on the ball of radius `ρ`.
  have hflip : ∀ p ∈ U ∩ A, LipschitzOnWith ε (fun v ↦ f p v - v) (closedBall 0 ρ) := by
    intro p hp
    refine lipschitzOnWith_iff_norm_sub_le.2 fun v hv w hw ↦ ?_
    have hg : g p v - g p w = (h p (u₀ + Kf v) - h p (u₀ + Kf w), Kf v - Kf w) := by
      simp [g]
    have hD1 : D (g p v - g p w) = D (h p (u₀ + Kf v) - h p (u₀ + Kf w), 0) + (v - w) := by
      rw [← hKD v, ← hKD w, ← map_sub, ← map_add, hg]
      congr 1
      ext <;> simp
    have hlh : ‖h p (u₀ + Kf v) - h p (u₀ + Kf w)‖ ≤ δ * (K * ‖v - w‖) := by
      have := lipschitzOnWith_iff_norm_sub_le.1 (hUA hp).1 (hKR v hv) (hKR w hw)
      rw [add_sub_add_left_eq_sub] at this
      exact this.trans (by gcongr; exact hKlip v w)
    have hgn : ‖g p v - g p w‖ ≤ K * ‖v - w‖ := by
      rw [hg, norm_prod_le_iff]
      refine ⟨hlh.trans ?_, hKlip v w⟩
      nlinarith [mul_nonneg K.coe_nonneg (norm_nonneg (v - w))]
    have h1 := hΨr _ (hgr p hp v hv) _ (hgr p hp w hw)
    have h2 : ‖D (h p (u₀ + Kf v) - h p (u₀ + Kf w), 0)‖ ≤ ‖D‖ * (δ * (K * ‖v - w‖)) :=
      (D.le_opNorm _).trans (by
        gcongr
        exact norm_prod_le_iff.2 ⟨hlh, by rw [norm_zero]; positivity⟩)
    calc ‖f p v - v - (f p w - w)‖ = ‖(Ψ (g p v) - Ψ (g p w) - D (g p v - g p w)) +
          D (h p (u₀ + Kf v) - h p (u₀ + Kf w), 0)‖ := by
          rw [hD1]; congr 1; simp only [f]; abel
      _ ≤ c * (K * ‖v - w‖) + ‖D‖ * (δ * (K * ‖v - w‖)) :=
          (norm_add_le _ _).trans (add_le_add (h1.trans (by gcongr)) h2)
      _ ≤ ε * ‖v - w‖ := by
          nlinarith [mul_le_mul_of_nonneg_right hcK (norm_nonneg (v - w)),
            mul_le_mul_of_nonneg_right hδK (norm_nonneg (v - w))]
  obtain ⟨γ, hγL, hγ, hγu, hγc⟩ := H ρ hρ (A := U ∩ A) (f := f) hflip hf0
    (fun v hv ↦ ((hΨr.continuousOn.comp (((hhc _ (hKR v hv)).mono inter_subset_right).prodMk
      continuousOn_const) fun p hp ↦ hgr p hp v hv).sub continuousOn_const))
  -- Translate the slices back by `s₀`.
  have hΨg : ∀ p v, Ψ (g p v) = f p v + (s₀, 0) := fun p v ↦ by simp [f, hΨ₀]
  have hgraph : ∀ p ∈ U ∩ A, ∀ s ∈ closedBall 0 (δ₁ * ρ),
      ∀ z ∈ closedBall (0 : Eᵤ') (δ₁ * ρ),
      (s₀ + γ p s z, z) ∈ Ψ '' ((fun u ↦ (h p u, u)) '' closedBall u₀ (min r R)) ∧
        s₀ + γ p s z - s₀ - s ∈ C := fun p hp s hs z hz ↦ by
    obtain ⟨⟨v, hv, hfv⟩, hC'⟩ := hγ p hp s hs z hz
    refine ⟨⟨g p v, ⟨u₀ + Kf v, hKball v hv, rfl⟩, ?_⟩, by simpa using hC'⟩
    rw [hΨg, hfv]
    ext <;> simp [add_comm]
  refine ⟨‖σ‖₊ + 1, ρ / (‖D‖ + 1), by positivity, min r R, lt_min hr hR, δ₁ * ρ, by positivity,
    U, hU, fun p s z ↦ s₀ + γ p s z, fun p hp s hs ↦ ?_, hgraph, fun p hp s hs u hu h1 h2 ↦ ?_,
    continuousOn_const.add hγc, fun hp₀ s hs z hz ↦ ?_⟩
  · exact lipschitzOnWith_iff_norm_sub_le.2 fun x hx y hy ↦ by
      simpa only [add_sub_add_left_eq_sub] using
        lipschitzOnWith_iff_norm_sub_le.1 (hγL p hp s hs) hx hy
  · -- The point `v` of `V` that reads `u`.
    set v : V := ⟨D (0, u - u₀), (hVD _).2 ⟨u - u₀, rfl⟩⟩
    have hgv : g p v = (h p u, u) := by simp [g, hKu v (u - u₀) rfl]
    have hv : v ∈ closedBall (0 : V) ρ := by
      rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
      calc ‖D (0, u - u₀)‖ ≤ ‖D‖ * ‖((0 : Eₛ), u - u₀)‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (ρ / (‖D‖ + 1)) := by
            gcongr
            exact norm_prod_le_iff.2
              ⟨by rw [norm_zero]; positivity, by simpa [dist_eq_norm] using hu⟩
        _ ≤ ρ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have hfv : f p v = Ψ (h p u, u) - (s₀, 0) := by simp [f, hgv, hΨ₀]
    have := hγu p hp s hs v hv (by simpa [hfv, sub_sub] using h1) (by simpa [hfv] using h2)
    simp only [hfv, Prod.fst_sub, Prod.snd_sub, sub_zero] at this
    simp [this]
  · obtain ⟨⟨_, ⟨u, hu, rfl⟩, hΨu⟩, -⟩ := hgraph p₀ ⟨mem_of_mem_nhds hU, hp₀⟩ s hs z hz
    have hu0 : h p₀ u = 0 := by
      have huR := closedBall_subset_closedBall (min_le_right _ _) hu
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη ↦ ?_)
      have := ((hh ⟨η, hη.le⟩ (by exact_mod_cast hη)).self_of_nhdsWithin hp₀).2 u huR
      rw [zero_add]
      exact this
    exact ⟨_, ⟨u, hu, by simp [hu0]⟩, hΨu⟩

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Topology.Homotopy.AddCircle
import SymplecticGeometry.Topology.MetricSpace.Ball

/-!
# Uniform closeness of cylinders on a strip

Cylinders here are maps of `ℝ × ℝ` that are `1`-periodic in the second coordinate `t`, and points
of `ℝ × ℝ` are read in `ℂ` through `Complex.equivRealProdCLM`. This file gives four facts used to
compare such cylinders on one period:

* if the loops of a cylinder tend to a loop at an end, and stay within `ε` of a loop `γ` near
  that end, then the end loop is within `ε` of `γ`;
* for a finite set `Z` in an open strip `c < t < c + 1`, the closed discs of every small enough
  radius about the points of `Z` lie in the strip, are disjoint, and a continuous map stays
  close on each to its value at the centre;
* a map close to another off half of such discs, the other being close on each disc to a point,
  is close to that point on the annulus `ρ / 2 ≤ ‖q - z‖ ≤ ρ`;
* maps that converge locally uniformly off the translates of `Z`, and uniformly near the two
  ends, converge uniformly on the closed strip `c ≤ t ≤ c + 1` off small discs about the points
  of `Z`, if that strip meets no other translate of `Z`.

## Main results

* `SymplecticGeometry.dist_le_of_tendsto_of_eventually_forall_dist_le`
* `SymplecticGeometry.eventually_closedBall_subset_and_pairwise_disjoint_and_dist_lt`
* `SymplecticGeometry.dist_lt_of_half_le_norm_sub_of_norm_sub_le`
* `SymplecticGeometry.eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn`

The disjointness of the discs is `Set.InjOn.eventually_pairwiseDisjoint_closedBall`.
-/

public section

open Filter Function Metric Set Topology

open Complex (equivRealProdCLM)

namespace SymplecticGeometry

/-- **An end loop near which a cylinder stays close to a loop is close to it.** Let `w (s, t')`
tend to the value of the loop of `a` at `t` as `s` tends along `l` and `t'` to `t` together, for
every `t ∈ [0, 1]`, and let the loops `t ↦ w (s, t)` stay within `ε` of the loop `b` for `s` near
`l`, measured through a continuous map `e` into a metric space. Then `a` is within `ε` of `b`. -/
theorem dist_le_of_tendsto_of_eventually_forall_dist_le {X F : Type*} [TopologicalSpace X]
    [PseudoMetricSpace F] {e : X → F} (he : Continuous e) {w : ℝ × ℝ → X} {l : Filter ℝ}
    [l.NeBot] {a b : C(AddCircle (1 : ℝ), X)}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (a.toLoop t))) {ε : ℝ}
    (hε : ∀ᶠ s in l, ∀ t : ℝ, dist (e (w (s, t))) (e (b t)) ≤ ε) (θ : AddCircle (1 : ℝ)) :
    dist (e (a θ)) (e (b θ)) ≤ ε := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [← AddCircle.coe_fract]
  have hlim := (h ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).comp
    (tendsto_id.prodMk tendsto_const_nhds)
  rw [ContinuousMap.toLoop_apply, mul_one] at hlim
  exact le_of_tendsto (((he.tendsto _).comp hlim).dist tendsto_const_nhds)
    (hε.mono fun _ hs ↦ hs _)

/-- **Small discs about a finite set of a strip.** Let `Z` be a finite set of points of `ℝ × ℝ`
whose second coordinates lie in `(c, c + 1)`, and `g` a continuous map into a metric space. Then
for every small enough `ρ > 0`, the closed discs of radius `ρ` in `ℂ` about the points of `Z` lie
in the strip `c < im < c + 1`, are pairwise disjoint, and `g` is `ε`-close on the disc about `z`
to `g z`. -/
theorem eventually_closedBall_subset_and_pairwise_disjoint_and_dist_lt {F : Type*}
    [PseudoMetricSpace F] {Z : Finset (ℝ × ℝ)} {c : ℝ} (hZ : ∀ z ∈ Z, z.2 ∈ Ioo c (c + 1))
    {g : ℝ × ℝ → F} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ z : Z, closedBall (equivRealProdCLM.symm z.val) ρ ⊆ Complex.im ⁻¹' Ioo c (c + 1)) ∧
      (Pairwise fun z z' : Z ↦ Disjoint (closedBall (equivRealProdCLM.symm z.val) ρ)
        (closedBall (equivRealProdCLM.symm z'.val) ρ)) ∧
      ∀ z : Z, ∀ q ∈ closedBall (equivRealProdCLM.symm z.val) ρ,
        dist (g (q.re, q.im)) (g z.val) < ε := by
  have hlt : ∀ a > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < a := fun a ha ↦
    nhdsWithin_le_nhds (eventually_lt_nhds ha)
  have hstrip : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ z : Z, closedBall (equivRealProdCLM.symm z.val) ρ ⊆ Complex.im ⁻¹' Ioo c (c + 1) :=
    eventually_all.2 fun z ↦ by
      filter_upwards [hlt _ (sub_pos.2 (hZ z.val z.prop).1),
        hlt _ (sub_pos.2 (hZ z.val z.prop).2)] with ρ h₁ h₂ q hq
      have h := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hq)
      rw [Complex.sub_im, Complex.equivRealProdCLM_symm_apply_im, abs_le] at h
      exact ⟨by linarith, by linarith⟩
  have hdisj := nhdsWithin_le_nhds (s := Ioi 0)
    ((equivRealProdCLM.symm.injective.comp Subtype.val_injective).injOn
      (s := ((Finset.univ : Finset Z) : Set Z))).eventually_pairwiseDisjoint_closedBall
  have hclose : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z : Z, ∀ q ∈ closedBall (equivRealProdCLM.symm z.val) ρ,
      dist (g (q.re, q.im)) (g z.val) < ε := eventually_all.2 fun z ↦ by
    have hcont : Continuous fun q : ℂ ↦ g (equivRealProdCLM q) :=
      hg.comp equivRealProdCLM.continuous
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
    filter_upwards [hlt δ hδ] with ρ hρ q hq
    simpa only [Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.apply_symm_apply] using
      hδg ((mem_closedBall.1 hq).trans_lt hρ)
  filter_upwards [hstrip, hdisj, hclose] with ρ h₁ h₂ h₃
  exact ⟨h₁, fun z z' hne ↦ h₂ (Finset.mem_coe.2 (Finset.mem_univ z))
    (Finset.mem_coe.2 (Finset.mem_univ z')) hne, h₃⟩

/-- **Closeness on the outer half of a disc.** Let the closed discs of radius `ρ` about the points
`z i` lie in the strip `c < im < c + 1` and be pairwise disjoint. Suppose that `f` is
`ε / 2`-close to `g` at the points of the closed strip at distance at least `ρ / 2` from every
`z i`, and that `g` is `ε / 2`-close to `p i` on the disc about `z i`. Then `f` is `ε`-close to
`p i` at the points `q` with `ρ / 2 ≤ ‖q - z i‖ ≤ ρ`. -/
theorem dist_lt_of_half_le_norm_sub_of_norm_sub_le {ι F : Type*} [PseudoMetricSpace F]
    {z : ι → ℂ} {ρ c ε : ℝ} (hD : ∀ i, closedBall (z i) ρ ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) ρ) (closedBall (z j) ρ))
    {f g : ℂ → F} {p : ι → F}
    (hfg : ∀ q : ℂ, q.im ∈ Icc c (c + 1) → (∀ i, ρ / 2 ≤ ‖q - z i‖) → dist (f q) (g q) < ε / 2)
    (hgp : ∀ i, ∀ q ∈ closedBall (z i) ρ, dist (g q) (p i) < ε / 2) {i : ι} {q : ℂ}
    (h₁ : ρ / 2 ≤ ‖q - z i‖) (h₂ : ‖q - z i‖ ≤ ρ) : dist (f q) (p i) < ε := by
  have hq : q ∈ closedBall (z i) ρ := mem_closedBall_iff_norm.2 h₂
  -- The other discs do not meet the disc about `z i`, so `q` is far from their centres.
  have hfar : ∀ j, ρ / 2 ≤ ‖q - z j‖ := fun j ↦ by
    by_cases hij : i = j
    · exact hij ▸ h₁
    · by_contra hlt
      exact (hdisj hij).ne_of_mem hq (mem_closedBall_iff_norm.2 (by linarith)) rfl
  calc dist (f q) (p i) ≤ dist (f q) (g q) + dist (g q) (p i) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hfg q (Ioo_subset_Icc_self (hD i hq)) hfar) (hgp i q hq)
    _ = ε := add_halves ε

/-- **Locally uniform convergence off the translates of a finite set, with uniform ends, is
uniform on a strip off small discs.** Let `f k` converge to `g` locally uniformly at the points
`y` with `(y.1, Int.fract y.2) ∉ Z`, and let the strip `c ≤ y.2 ≤ c + 1` meet the translates of
`Z` only in `Z`. Suppose that `f k (s, t)` is close to `α t` for `s ≤ -R` and to `β t` for
`s ≥ R`, uniformly in `t` and for all large `k`, where `R` depends only on the bound, and that
`g (s, t)` tends to `α t` as `s → -∞` and to `β t` as `s → +∞`, uniformly in `t`. Then, for
every `ε > 0`, `ρ > 0` and all large `k`, `f k` is `ε`-close to `g` at every point of the strip
whose distance in `ℂ` from each point of `Z` is at least `ρ`. -/
theorem eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn {ι F : Type*}
    [PseudoMetricSpace F] {l : Filter ι} {f : ι → ℝ × ℝ → F} {g : ℝ × ℝ → F}
    {Z : Finset (ℝ × ℝ)} {c : ℝ} {α β : ℝ → F}
    (hconv : TendstoLocallyUniformlyOn f g l {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hZ : ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) → (y.1, Int.fract y.2) ∈ Z → y ∈ Z)
    (hf₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in l, ∀ s ≤ -R, ∀ t, dist (f k (s, t)) (α t) < ε)
    (hf₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in l, ∀ s ≥ R, ∀ t, dist (f k (s, t)) (β t) < ε)
    (hg₀ : TendstoUniformly (fun s t ↦ g (s, t)) α atBot)
    (hg₁ : TendstoUniformly (fun s t ↦ g (s, t)) β atTop)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in l, ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) →
      (∀ z ∈ Z, ρ ≤ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm z‖) →
      dist (f k y) (g y) < ε := by
  obtain ⟨R₀, hR₀⟩ := hf₀ (ε / 2) (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := hf₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (Metric.tendstoUniformly_iff.1 hg₀ (ε / 2) (half_pos hε))
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hg₁ (ε / 2) (half_pos hε))
  set R := max (max R₀ R₁) (max (-R₂) R₃)
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁R : R₁ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR₂R : -R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₃R : R₃ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  -- The compact piece `|s| ≤ R` of the strip off the discs, where the convergence is uniform.
  set K : Set (ℝ × ℝ) := (Icc (-R) R ×ˢ Icc c (c + 1)) ∩
    {y | ∀ z : Z, ρ ≤ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm z.val‖}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_le continuous_const
      (continuous_norm.comp (equivRealProdCLM.symm.continuous.sub continuous_const))
  have hKsub : K ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
    rintro y ⟨⟨-, hy2⟩, hyz⟩ hmem
    have := hyz ⟨y, hZ y hy2 hmem⟩
    simp only [sub_self, norm_zero] at this
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((hconv.mono hKsub).tendstoUniformlyOn hK) ε hε,
    hR₀, hR₁] with k hkU hk₀ hk₁
  intro y hy hyz
  by_cases hR' : y.1 ∈ Icc (-R) R
  · rw [dist_comm]
    exact hkU y ⟨⟨hR', hy⟩, fun z ↦ hyz z.val z.prop⟩
  · rcases not_and_or.1 hR' with hs | hs
    · replace hs : y.1 ≤ -R := (not_le.1 hs).le
      calc dist (f k y) (g y) ≤ dist (f k (y.1, y.2)) (α y.2) + dist (α y.2) (g (y.1, y.2)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₀ y.1 (by linarith) y.2) (hR₂ y.1 (by linarith) y.2)
        _ = ε := add_halves ε
    · replace hs : R ≤ y.1 := (not_le.1 hs).le
      calc dist (f k y) (g y) ≤ dist (f k (y.1, y.2)) (β y.2) + dist (β y.2) (g (y.1, y.2)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₁ y.1 (by linarith) y.2) (hR₃ y.1 (by linarith) y.2)
        _ = ε := add_halves ε

end SymplecticGeometry

end

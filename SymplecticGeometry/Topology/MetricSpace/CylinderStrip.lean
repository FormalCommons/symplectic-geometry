/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Topology.Homotopy.AddCircle
import Mathlib.Topology.ContinuousMap.Compact
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy

/-!
# Uniform closeness of cylinders on a strip

Cylinders here are maps of `ℝ × ℝ` that are `1`-periodic in the second coordinate `t`. This file
gives three facts used to compare such cylinders on one period:

* a periodic cylinder whose loops converge, jointly in `t`, to a loop at an end is uniformly
  close to that loop near the end;
* a finite set `Z` of points of `ℝ × [0, 1)` lies in an open strip `c < t < c + 1` whose closure
  meets no other translate of `Z` by the period;
* maps that converge locally uniformly off the translates of `Z`, and uniformly near the two
  ends, converge uniformly on that closed strip off small discs about the points of `Z`.

## Main results

* `SymplecticGeometry.eventually_forall_dist_apply_lt_of_forall_tendsto`
* `SymplecticGeometry.exists_forall_mem_Ioo_and_mem_of_fract_mem`
* `SymplecticGeometry.eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn`
-/

public section

open Filter Function Metric Set Topology TauCeti

open Complex (equivRealProdCLM)

namespace SymplecticGeometry

/-- **A periodic cylinder whose loops converge to a loop is uniformly close to it.** Let
`w : ℝ × ℝ → X` be continuous and `1`-periodic in `t`, and suppose that `w (s, t)` tends to the
loop of `x` at `t ∈ [0, 1]` as `s` tends to `l` and `t` to its limit. Then, measured through a
continuous map `e` into a metric space, `w (s, t)` is `ε`-close to `x t` for all `t` and all `s`
near `l`. -/
theorem eventually_forall_dist_apply_lt_of_forall_tendsto {X F : Type*} [TopologicalSpace X]
    [PseudoMetricSpace F] {e : X → F} (he : Continuous e) {w : ℝ × ℝ → X} (hw : Continuous w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {x : C(AddCircle (1 : ℝ), X)} {l : Filter ℝ}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t : ℝ, dist (e (w (s, t))) (e (x t)) < ε := by
  have hT := ((ContinuousMap.continuous_postcomp ⟨e, he⟩).tendsto _).comp
    (tendsto_cylinderLoops_of_forall_tendsto hw h)
  filter_upwards [Metric.tendsto_nhds.1 hT ε hε] with s hs t
  have hft : Int.fract t ∈ unitInterval := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hw' : w (s, t) = w (s, Int.fract t) := by
    rw [Int.fract, ← (show Periodic (fun t ↦ w (s, t)) 1 from hper s).sub_int_mul_eq ⌊t⌋,
      mul_one]
  have hx : x t = x.toLoop ⟨Int.fract t, hft⟩ := by
    rw [ContinuousMap.toLoop_apply, mul_one, AddCircle.coe_fract]
  rw [hw', hx]
  have hd := (ContinuousMap.dist_apply_le_dist (⟨Int.fract t, hft⟩ : unitInterval)).trans_lt hs
  simpa only [comp_apply, ContinuousMap.comp_apply, cylinderLoops_apply, ContinuousMap.coe_mk,
    Path.coe_toContinuousMap] using hd

/-- **A strip that holds a finite set of the unit strip and none of its other translates.** For a
finite set `Z` of points of `ℝ × [0, 1)` there is `c` such that every point of `Z` has its second
coordinate in `(c, c + 1)`, and every point `y` with second coordinate in `[c, c + 1]` whose
reduction `(y.1, Int.fract y.2)` lies in `Z` lies itself in `Z`. -/
theorem exists_forall_mem_Ioo_and_mem_of_fract_mem {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ c : ℝ, (∀ z ∈ Z, z.2 ∈ Ioo c (c + 1)) ∧
      ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) → (y.1, Int.fract y.2) ∈ Z → y ∈ Z := by
  obtain ⟨τ, hτ1, hτ⟩ : ∃ τ : ℝ, τ < 1 ∧ ∀ z ∈ Z, z.2 ≤ τ := by
    refine ⟨(insert 0 (Z.image Prod.snd)).max' (by simp), ?_,
      fun z hz ↦ Finset.le_max' _ _ (by simpa using Or.inr ⟨z.1, hz⟩)⟩
    rcases Finset.mem_insert.1 (Finset.max'_mem (insert 0 (Z.image Prod.snd)) (by simp))
      with h0 | hmem
    · rw [h0]; exact one_pos
    · obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 hmem
      rw [← hz']; exact (hZ hz).2.2
  refine ⟨(τ - 1) / 2, fun z hz ↦ ⟨by linarith [(hZ hz).2.1], by linarith [hτ z hz]⟩,
    fun y hy hmem ↦ ?_⟩
  have hfl := Int.fract_add_floor y.2
  have hw2 : Int.fract y.2 ≤ τ := hτ _ hmem
  rcases lt_trichotomy ⌊y.2⌋ 0 with hn | hn | hn
  · have : (⌊y.2⌋ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn
    linarith [hy.1]
  · have hy' : (y.1, Int.fract y.2) = y := by
      ext
      · rfl
      · rw [hn, Int.cast_zero, add_zero] at hfl; exact hfl
    rwa [hy'] at hmem
  · have : (1 : ℝ) ≤ ⌊y.2⌋ := by exact_mod_cast hn
    linarith [hy.2, Int.fract_nonneg y.2]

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
    (hg₀ : ∀ ε > 0, ∀ᶠ s in atBot, ∀ t, dist (g (s, t)) (α t) < ε)
    (hg₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, dist (g (s, t)) (β t) < ε)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in l, ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) →
      (∀ z ∈ Z, ρ ≤ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm z‖) →
      dist (f k y) (g y) < ε := by
  obtain ⟨R₀, hR₀⟩ := hf₀ (ε / 2) (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := hf₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hg₀ (ε / 2) (half_pos hε))
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1 (hg₁ (ε / 2) (half_pos hε))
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
        _ < ε / 2 + ε / 2 := add_lt_add (hk₀ y.1 (by linarith) y.2)
            (by rw [dist_comm]; exact hR₂ y.1 (by linarith) y.2)
        _ = ε := add_halves ε
    · replace hs : R ≤ y.1 := (not_le.1 hs).le
      calc dist (f k y) (g y) ≤ dist (f k (y.1, y.2)) (β y.2) + dist (β y.2) (g (y.1, y.2)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₁ y.1 (by linarith) y.2)
            (by rw [dist_comm]; exact hR₃ y.1 (by linarith) y.2)
        _ = ε := add_halves ε

end SymplecticGeometry

end

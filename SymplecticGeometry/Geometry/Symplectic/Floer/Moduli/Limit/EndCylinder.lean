/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndStrip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SymplecticGeometry.Geometry.Manifold.ContMDiff.PeriodicGlue
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndSubdivision
import SymplecticGeometry.Order.Fin.Subdivision

/-!
# Thin smooth cylinders from the far loops of an end to the limit loop

Let `x : ℝ → M` be a smooth loop of period one and `u : ℝ × ℝ → M` a smooth cylinder of period
one in `t` whose loops `u (s, ·)` converge to `x` in `C¹` in the charts `extChartAt I (x t₀)` as
`s → ∞`, in the form of the conclusion of
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`.
`SymplecticGeometry.Floer.exists_endCylinder` builds, for `T` large, smooth cylinders `f T` of
period one in `t` from the loop `u (T, ·)` at `r = 0` to `x` at `r = 1`, together with a fixed
subdivision of the circle into strips on each of which `f T` is read in one chart by a map whose
derivative along `r` tends to zero and whose derivative along `t` stays bounded.

The construction puts together three steps:

* `exists_subdivision_extChartAt_of_tendstoUniformlyOn` chooses the subdivision
  `τ 0 < ⋯ < τ n = τ 0 + 1`, a chart for each strip, and an interval around each strip on which
  the convergence holds in that chart.
* On the `i`-th strip, `stripBlend` interpolates linearly between `u (T, ·)` and `x` in the chart
  of the strip and, on a band before the cut `τ (i + 1)`, blends this by a weight built from
  `Real.smoothTransition` into the interpolation in the chart of the next strip. At the last cut
  the next strip is the first one, translated by one; `loopC1Dist_add_one` carries the
  convergence over. `exists_isCompact_eventually_stripBlend` gives the estimates on each strip.
* The variable `r` is reparametrized by `stripReparam 0 1`, which takes values in `[0, 1]` and is
  constant near `r ≤ 1 / 4` and `r ≥ 3 / 4`. This gives collars on which `f T` does not depend
  on `r`, and makes every piece meaningful for all `r`. Near each cut the pieces agree, read on
  `M`, so `periodicPiecewise` glues them to a smooth map (`contMDiff_periodicPiecewise`).

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The derivative of `z ↦ G (σ z.1, z.2)` along `r` is `σ'(r)` times that of `G`, and along
`t` it is that of `G`. -/
private theorem fderiv_comp_reparam_fst {σ : ℝ → ℝ} {G : ℝ × ℝ → E} {z : ℝ × ℝ}
    (hσ : DifferentiableAt ℝ σ z.1) (hG : DifferentiableAt ℝ G (σ z.1, z.2)) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ G (σ z.1, z.2)) z (1, 0) =
        deriv σ z.1 • fderiv ℝ G (σ z.1, z.2) (1, 0) ∧
      fderiv ℝ (fun z : ℝ × ℝ ↦ G (σ z.1, z.2)) z (0, 1) = fderiv ℝ G (σ z.1, z.2) (0, 1) := by
  have hφ : HasFDerivAt (fun z : ℝ × ℝ ↦ (σ z.1, z.2))
      ((deriv σ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hσ.hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show (fun z : ℝ × ℝ ↦ G (σ z.1, z.2)) = G ∘ fun z : ℝ × ℝ ↦ (σ z.1, z.2) from rfl,
    (hG.hasFDerivAt.comp z hφ).fderiv]
  constructor
  · rw [ContinuousLinearMap.comp_apply, ← map_smul]
    simp
  · simp

omit [TopologicalSpace M] in
/-- The convergence hypotheses on an interval `[a, b]` carry over to `[a + 1, b + 1]` when `u` and
`x` have period one in `t`. -/
private theorem convergence_add_one {φ : PartialEquiv M E} {u : ℝ × ℝ → M} {x : ℝ → M}
    (hu : ∀ s t, u (s, t + 1) = u (s, t)) (hx : ∀ t, x (t + 1) = x t) {a b : ℝ}
    (h : (∀ᶠ s in atTop, ∀ t ∈ Icc a b, u (s, t) ∈ φ.source) ∧
      (∀ t ∈ Icc a b, x t ∈ φ.source) ∧
      TendstoUniformlyOn (loopC1Dist φ u x) 0 atTop (Icc a b)) :
    (∀ᶠ s in atTop, ∀ t ∈ Icc (a + 1) (b + 1), u (s, t) ∈ φ.source) ∧
      (∀ t ∈ Icc (a + 1) (b + 1), x t ∈ φ.source) ∧
      TendstoUniformlyOn (loopC1Dist φ u x) 0 atTop (Icc (a + 1) (b + 1)) := by
  have hmem {t : ℝ} (ht : t ∈ Icc (a + 1) (b + 1)) : t - 1 ∈ Icc a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨h.1.mono fun s hs t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have := hs _ (hmem ht)
    rwa [← hu, sub_add_cancel] at this
  · have := h.2.1 _ (hmem ht)
    rwa [← hx, sub_add_cancel] at this
  · rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h.2.2 ε hε] with s hs t ht
    have := hs _ (hmem ht)
    rwa [← loopC1Dist_add_one hu hx, sub_add_cancel] at this

/-- Every real `t` is congruent modulo one to a point of one of the half-open strips
`[τ i, τ (i + 1))` of a subdivision `τ` of `[τ 0, τ 0 + 1]`. -/
private theorem exists_sub_intCast_mem_Ico {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hl : τ (Fin.last n) = τ 0 + 1) (t : ℝ) :
    ∃ i : Fin n, ∃ k : ℤ, t - k ∈ Ico (τ i.castSucc) (τ i.succ) := by
  have hm := toIcoMod_mem_Ico one_pos (τ 0) t
  obtain ⟨i, hi⟩ := Fin.exists_mem_Ico_castSucc_succ (τ := τ) hm.1 (hl ▸ hm.2)
  refine ⟨i, toIcoDiv one_pos (τ 0) t, ?_⟩
  have : t - toIcoDiv one_pos (τ 0) t = toIcoMod one_pos (τ 0) t := by
    simpa using self_sub_toIcoDiv_zsmul one_pos (τ 0) t
  rwa [this]

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- **Thin smooth cylinders from the far loops of an end.** Let `x : ℝ → M` be a smooth loop and
`u : ℝ × ℝ → M` a smooth cylinder, both of period one in `t`, and suppose that for every `t₀`
there is `ρ > 0` such that, on `[t₀ - ρ, t₀ + ρ]`, eventually `u (s, t)` lies in the source of
`extChartAt I (x t₀)`, and the `C¹` distance in that chart between `u (s, ·)` and `x` tends to `0`
uniformly as `s → ∞`.

Then there are a subdivision `τ 0 < τ 1 < ⋯ < τ n = τ 0 + 1`, points `p i`, compact sets `K i`
inside the targets of the charts `eᵢ = extChartAt I (x (p i))`, and maps `f T : ℝ × ℝ → M` and
`g T i : ℝ × ℝ → E` such that:

* for `T` large, `f T` is smooth, has period one in `t`, is `u (T, t)` for `r ≤ 1 / 4` and `x t`
  for `r ≥ 3 / 4`; and on each strip `[0, 1] × [τ i, τ (i + 1)]` it is `eᵢ.symm ∘ g T i`, where
  `g T i` is smooth near each point of the strip and takes values in `K i`;
* the derivative of `g T i` along `t` is bounded on the strips uniformly in large `T`, and its
  derivative along `r` tends to `0` uniformly on the strips;
* `f T` converges to `x` uniformly on `[0, 1] × ℝ`: for every neighbourhood `W` of the diagonal,
  for `T` large, `(f T (r, t), x t) ∈ W` for all `r ∈ [0, 1]` and all `t`. -/
theorem exists_endCylinder {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I ∞ x) (hxper : ∀ t, x (t + 1) = x t)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (huper : ∀ s t, u (s, t + 1) = u (s, t))
    (hconv : ∀ t₀, ∃ ρ > 0, (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 atTop (Icc (t₀ - ρ) (t₀ + ρ))) :
    ∃ n : ℕ, 0 < n ∧ ∃ τ : Fin (n + 1) → ℝ, StrictMono τ ∧ τ (Fin.last n) = τ 0 + 1 ∧
      ∃ (p : Fin n → ℝ) (K : Fin n → Set E),
        (∀ i, IsCompact (K i) ∧ K i ⊆ (extChartAt I (x (p i))).target) ∧
      ∃ (f : ℝ → ℝ × ℝ → M) (g : ℝ → Fin n → ℝ × ℝ → E),
        (∀ᶠ T in atTop, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (f T) ∧
          (∀ r t, f T (r, t + 1) = f T (r, t)) ∧
          (∀ r ≤ 1 / 4, ∀ t, f T (r, t) = u (T, t)) ∧
          (∀ r, 3 / 4 ≤ r → ∀ t, f T (r, t) = x t) ∧
          ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ i.castSucc) (τ i.succ),
            f T z = (extChartAt I (x (p i))).symm (g T i z) ∧
            ContDiffAt ℝ ∞ (g T i) z ∧ g T i z ∈ K i) ∧
        (∃ C, ∀ᶠ T in atTop, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ i.castSucc) (τ i.succ),
          ‖fderiv ℝ (g T i) z (0, 1)‖ ≤ C) ∧
        (∀ ε > 0, ∀ᶠ T in atTop, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ i.castSucc) (τ i.succ),
          ‖fderiv ℝ (g T i) z (1, 0)‖ ≤ ε) ∧
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ T in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
          (f T (r, t), x t) ∈ W := by
  obtain ⟨n, hn, τ, hτ, hl, p, a, b, δ, -, hP⟩ :=
    exists_subdivision_extChartAt_of_tendstoUniformlyOn hx.continuous hconv
  have : NeZero n := ⟨hn.ne'⟩
  have hlen (i : Fin n) : τ i.castSucc < τ i.succ := hτ Fin.castSucc_lt_succ
  have hxk (t : ℝ) (k : ℤ) : x (t + k) = x t := by
    simpa using (Function.Periodic.int_mul (c := 1) hxper k) t
  have huk (s t : ℝ) (k : ℤ) : u (s, t + k) = u (s, t) := by
    simpa using (Function.Periodic.int_mul (c := 1) (f := fun t ↦ u (s, t)) (huper s) k) t
  -- The chart and interval of the strip after the cut `τ (i + 1)`, translated by one at the
  -- last cut.
  have hnext (i : Fin n) : ∃ q a' b' : ℝ, a' < τ i.succ ∧ τ i.succ < b' ∧
      ((∀ᶠ s in atTop, ∀ t ∈ Icc a' b', u (s, t) ∈ (extChartAt I (x q)).source) ∧
        (∀ t ∈ Icc a' b', x t ∈ (extChartAt I (x q)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x q)) u x) 0 atTop (Icc a' b')) ∧
      (∀ j : Fin n, i.succ = j.castSucc → q = p j) ∧ (i.succ = Fin.last n → q = p 0) := by
    by_cases hi : i.succ = Fin.last n
    · obtain ⟨h₁, -, h₃, h₄, h₅, -⟩ := hP 0
      refine ⟨p 0, a 0 + 1, b 0 + 1, ?_, ?_, convergence_add_one huper hxper ⟨h₃, h₄, h₅⟩,
        fun j hj ↦ absurd (hi ▸ hj) (Fin.castSucc_lt_last j).ne', fun _ ↦ rfl⟩
      · rw [hi, hl]; simpa using h₁
      · rw [hi, hl]
        have h0 := hτ (Fin.castSucc_lt_succ (i := (0 : Fin n)))
        simp only [Fin.castSucc_zero] at h0
        linarith [(hP 0).2.1]
    · have hlt : (i : ℕ) + 1 < n := by simpa using Fin.val_lt_last hi
      set j : Fin n := ⟨i + 1, hlt⟩
      have hj : i.succ = j.castSucc := Fin.ext (by simp [j])
      obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := hP j
      refine ⟨p j, a j, b j, hj ▸ h₁, hj ▸ (hlen j).trans h₂, ⟨h₃, h₄, h₅⟩,
        fun j' hj' ↦ by rw [Fin.castSucc_injective n (hj.symm.trans hj')], fun h ↦ absurd h hi⟩
  choose q a' b' ha' hb' hQ hqj hq0 using hnext
  -- A width `c₀` for the bands around the cuts.
  set c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦
    min (min ((τ i.succ - τ i.castSucc) / 2) (b i - τ i.succ))
      (min (b' i - τ i.succ) (τ i.succ - a' i))
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ by
    have := hlen i; have := (hP i).2.1; have := ha' i; have := hb' i
    simp only [lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hc₀i (i : Fin n) : c₀ ≤ (τ i.succ - τ i.castSucc) / 2 ∧ c₀ ≤ b i - τ i.succ ∧
      c₀ ≤ b' i - τ i.succ ∧ c₀ ≤ τ i.succ - a' i := by
    have := Finset.inf'_le (fun i : Fin n ↦
      min (min ((τ i.succ - τ i.castSucc) / 2) (b i - τ i.succ))
        (min (b' i - τ i.succ) (τ i.succ - a' i))) (Finset.mem_univ i)
    simp only [le_min_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  -- The weights, the reparametrization and the pieces.
  set w : Fin n → ℝ → ℝ := fun i t ↦ Real.smoothTransition ((t - (τ i.succ - c₀)) / (c₀ / 2))
  have hw (i : Fin n) : ContDiff ℝ ∞ (w i) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hwI (i : Fin n) (t : ℝ) : w i t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hw0 (i : Fin n) (t : ℝ) (ht : t ≤ τ i.succ - c₀) : w i t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hw1 (i : Fin n) (t : ℝ) (ht : τ i.succ - c₀ / 2 ≤ t) : w i t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  set σ := stripReparam 0 1
  have hσI (r : ℝ) : σ r ∈ Icc (0 : ℝ) 1 := stripReparam_mem_Icc zero_le_one r
  set e : Fin n → PartialEquiv M E := fun i ↦ extChartAt I (x (p i))
  set G : ℝ → Fin n → ℝ × ℝ → E := fun T i ↦ stripBlend I (x (p i)) (x (q i)) u x (w i) T
  set g : ℝ → Fin n → ℝ × ℝ → E := fun T i z ↦ G T i (σ z.1, z.2)
  set h : ℝ → Fin n → ℝ × ℝ → M := fun T i z ↦ (e i).symm (g T i z)
  set f : ℝ → ℝ × ℝ → M := fun T ↦ periodicPiecewise τ (h T)
  -- The hypotheses of the estimates on the interval `[τ i, τ (i + 1) + c₀]`.
  have hA (i : Fin n) : Icc (τ i.castSucc) (τ i.succ + c₀) ⊆ Icc (a i) (b i) :=
    Icc_subset_Icc (hP i).1.le (by linarith [(hc₀i i).2.1])
  have hA' (i : Fin n) : Icc (τ i.succ - c₀) (τ i.succ + c₀) ⊆ Icc (a' i) (b' i) :=
    Icc_subset_Icc (by linarith [(hc₀i i).2.2.2]) (by linarith [(hc₀i i).2.2.1])
  have hac (i : Fin n) : τ i.castSucc ≤ τ i.succ - c₀ := by linarith [(hc₀i i).1, hlen i]
  have hest (i : Fin n) := exists_isCompact_eventually_stripBlend (p' := x (q i)) (hac i) (hw i)
    (fun t _ ↦ hwI i t) (hw0 i) hx (fun t ht ↦ (hP i).2.2.2.1 t (hA i ht))
    (fun t ht ↦ (hQ i).2.1 t (hA' i ht)) (Eventually.of_forall fun s t _ ↦ hu.contMDiffAt)
    ((hP i).2.2.1.mono fun s hs t ht ↦ hs t (hA i ht)) ((hP i).2.2.2.2.1.mono (hA i))
    ((hQ i).1.mono fun s hs t ht ↦ hs t (hA' i ht)) ((hQ i).2.2.mono (hA' i))
  choose K hK hKt C hreg hsmall using hest
  have hsides (i : Fin n) := eventually_stripBlend_sides (p := x (p i)) (p' := x (q i))
    (c' := τ i.succ - c₀ / 2) (b := τ i.succ + c₀) (by linarith) (hw0 i)
    (fun t ht ↦ hw1 i t ht.1) hx.continuous
    (fun t ht ↦ (hP i).2.2.2.1 t (hA i ⟨(hac i).trans ht.1, ht.2⟩))
    (fun t ht ↦ (hQ i).2.1 t (hA' i ht)) ((hQ i).1.mono fun s hs t ht ↦ hs t (hA' i ht))
    ((tendstoUniformlyOn_loopC1Dist_iff.1 ((hQ i).2.2.mono (hA' i))).1)
  have hev := (eventually_all.2 hreg).and (eventually_all.2 hsides)
  -- On the strip, the reparametrized point lies in the box of the estimates.
  have hbox (i : Fin n) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (τ i.castSucc) (τ i.succ)) :
      (σ z.1, z.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ i.castSucc) (τ i.succ + c₀) :=
    ⟨hσI z.1, hz.1, by linarith [hz.2]⟩
  -- The pieces agree near the cuts.
  have hglue : ∀ᶠ T in atTop,
      (∀ i j : Fin n, i.succ = j.castSucc → ∀ r,
        ∀ t ∈ Ioo (τ i.succ - c₀ / 4) (τ i.succ + c₀ / 4), h T i (r, t) = h T j (r, t)) ∧
      (∀ i : Fin n, i.succ = Fin.last n → ∀ r,
        ∀ t ∈ Ioo (τ (Fin.last n) - c₀ / 4) (τ (Fin.last n) + c₀ / 4),
          h T i (r, t) = h T 0 (r, t - 1)) := by
    filter_upwards [hev] with T hT
    have hleft (i : Fin n) (r t : ℝ)
        (ht : t ∈ Ioo (τ i.succ - c₀ / 4) (τ i.succ + c₀ / 4)) :
        h T i (r, t) = (extChartAt I (x (q i))).symm
          ((1 - σ r) • extChartAt I (x (q i)) (u (T, t)) +
            σ r • extChartAt I (x (q i)) (x t)) :=
      (hT.2 i).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (σ r) (hσI r)
    refine ⟨fun i j hij r t ht ↦ ?_, fun i hi r t ht ↦ ?_⟩
    · rw [hleft i r t ht]
      have hw : w j t = 0 := hw0 j t (by
        have := (hc₀i j).1; have := hlen j; rw [hij] at ht; linarith [ht.2])
      simp only [h, g, G, e]
      rw [stripBlend_of_eq_zero hw, hqj i j hij]
    · rw [← hi] at ht
      rw [hleft i r t ht]
      have hw : w 0 (t - 1) = 0 := hw0 0 (t - 1) (by
        have h0 := (hc₀i 0).1
        simp only [Fin.castSucc_zero] at h0
        rw [hi] at ht
        linarith [ht.2])
      have hu1 : u (T, t - 1) = u (T, t) := by simpa using (huper T (t - 1)).symm
      have hx1 : x (t - 1) = x t := by simpa using (hxper (t - 1)).symm
      simp only [h, g, G, e]
      rw [stripBlend_of_eq_zero hw, hq0 i hi, hu1, hx1]
  -- On the strips, the maps `g T i` are smooth with values in `K i`, and the pieces are smooth.
  have hgz : ∀ᶠ T in atTop, ∀ i, ∀ z : ℝ × ℝ, z.2 ∈ Icc (τ i.castSucc) (τ i.succ) →
      ContDiffAt ℝ ∞ (g T i) z ∧ g T i z ∈ K i := by
    filter_upwards [eventually_all.2 hreg] with T hT i z hz
    obtain ⟨hc, hK', -⟩ := hT i _ (hbox i hz)
    exact ⟨hc.comp z (((contDiff_stripReparam le_rfl 0 1).comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt, hK'⟩
  have hh : ∀ᶠ T in atTop, ∀ i r, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (h T i) (r, t) := by
    filter_upwards [hgz] with T hT i r t ht
    obtain ⟨hc, hK'⟩ := hT i (r, t) ht
    exact ((contMDiffOn_extChartAt_symm (x (p i))).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (hKt i hK'))).comp (r, t) hc.contMDiffAt
  -- The glued map is the piece of the strip of the point, up to a translation in `t`.
  have hfeq (T : ℝ) (i : Fin n) (k : ℤ) {r t : ℝ} (ht : t - k ∈ Ico (τ i.castSucc) (τ i.succ)) :
      f T (r, t) = h T i (r, t - k) := by
    have := periodicPiecewise_add_intCast (τ := τ) (h := h T) r (t - k) k
    rw [sub_add_cancel] at this
    simp only [f]
    rw [this]
    exact periodicPiecewise_eq_of_mem_Ico hτ.monotone hl ht
  have hσd (r : ℝ) : DifferentiableAt ℝ σ r := (hasDerivAt_stripReparam 0 1 r).differentiableAt
  refine ⟨n, hn, τ, hτ, hl, p, K, fun i ↦ ⟨hK i, hKt i⟩, f, g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev, hglue, hgz, hh, eventually_all.2 fun i ↦ (hP i).2.2.1]
      with T hT hTg hTz hTh hTs
    have hcut (i j : Fin n) (hij : i.succ = j.castSucc) (r : ℝ) :
        h T i (r, τ i.succ) = h T j (r, τ j.castSucc) := by
      rw [hTg.1 i j hij r _ ⟨by linarith, by linarith⟩, hij]
    have hwrap (i : Fin n) (hi : i.succ = Fin.last n) (r : ℝ) :
        h T i (r, τ (Fin.last n)) = h T 0 (r, τ 0) := by
      rw [hTg.2 i hi r _ ⟨by linarith, by linarith⟩, hl, add_sub_cancel_right]
    refine ⟨contMDiff_periodicPiecewise hτ hl (by positivity) hTg.1 hTg.2 hTh,
      fun r t ↦ periodicPiecewise_add_one r t, fun r hr t ↦ ?_, fun r hr t ↦ ?_,
      fun i z hz ↦ ⟨?_, hTz i z hz.2⟩⟩
    · obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico hl t
      have hσ0 : σ r = 0 := stripReparam_of_le zero_le_one (by linarith)
      have hut : u (T, t - k) = u (T, t) := by simpa using (huk T (t - k) k).symm
      rw [hfeq T i k hk]
      simp only [h, g, G, e]
      rw [hσ0, ((hT.2 i).1 (t - k) (by linarith [hk.2])).1,
        (extChartAt I (x (p i))).left_inv (hTs i _ (hA i ⟨hk.1, by linarith [hk.2]⟩)), hut]
    · obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico hl t
      have hσ1 : σ r = 1 := stripReparam_of_ge zero_le_one (by linarith)
      have hxt : x (t - k) = x t := by simpa using (hxk (t - k) k).symm
      rw [hfeq T i k hk]
      simp only [h, g, G, e]
      rw [hσ1, ((hT.2 i).1 (t - k) (by linarith [hk.2])).2,
        (extChartAt I (x (p i))).left_inv
          ((hP i).2.2.2.1 _ (hA i ⟨hk.1, by linarith [hk.2]⟩)), hxt]
    · obtain ⟨r, t⟩ := z
      have := periodicPiecewise_eq_of_mem_Icc hτ hl hcut hwrap i 0 (r := r) (t := t)
        (by simpa using hz.2)
      simp only [Int.cast_zero, sub_zero] at this
      exact this
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty C, ?_⟩
    filter_upwards [eventually_all.2 hreg] with T hT i z hz
    obtain ⟨hc, -, hC⟩ := hT i _ (hbox i hz.2)
    simp only [g]
    rw [(fderiv_comp_reparam_fst (hσd z.1) (hc.differentiableAt (by simp))).2]
    exact hC.trans (Finset.le_sup' C (Finset.mem_univ i))
  · intro ε hε
    filter_upwards [eventually_all.2 hreg, eventually_all.2 fun i ↦ hsmall i (ε / 4) (by positivity)]
      with T hT hT' i z hz
    obtain ⟨hc, -, -⟩ := hT i _ (hbox i hz.2)
    simp only [g]
    rw [(fderiv_comp_reparam_fst (hσd z.1) (hc.differentiableAt (by simp))).1, norm_smul]
    have hd := deriv_stripReparam_mem_Icc 0 1 z.1
    rw [Real.norm_of_nonneg hd.1]
    calc _ ≤ 4 * (ε / 4) := mul_le_mul hd.2 (hT' i _ (hbox i hz.2)).1 (norm_nonneg _) (by norm_num)
      _ = ε := by ring
  · intro W hW
    have hW' (i : Fin n) := eventually_extChartAt_symm_stripBlend_mem (p' := x (q i)) (hac i)
      (hw i) (fun t _ ↦ hwI i t) (hw0 i) hx (fun t ht ↦ (hP i).2.2.2.1 t (hA i ht))
      (fun t ht ↦ (hQ i).2.1 t (hA' i ht)) (Eventually.of_forall fun s t _ ↦ hu.contMDiffAt)
      ((hP i).2.2.1.mono fun s hs t ht ↦ hs t (hA i ht)) ((hP i).2.2.2.2.1.mono (hA i))
      ((hQ i).1.mono fun s hs t ht ↦ hs t (hA' i ht)) ((hQ i).2.2.mono (hA' i)) hW
    filter_upwards [eventually_all.2 hW'] with T hT r hr t
    obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico hl t
    have hxt : x t = x (t - k) := by simpa using hxk (t - k) k
    rw [hfeq T i k hk, hxt]
    exact hT i (σ r, t - k) (hbox i (z := (r, t - k)) ⟨hk.1, hk.2.le⟩)

end SymplecticGeometry.Floer

end

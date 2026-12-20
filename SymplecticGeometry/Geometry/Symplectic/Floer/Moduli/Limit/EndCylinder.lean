/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndStrip
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.RectangleBound
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.PeriodicGlue
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndSubdivision
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder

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
  of the strip and, on a band before the cut `τ (i + 1)`, blends this by the weight
  `TauCeti.linearCutoff` into the interpolation in the chart of the next strip. At the last cut
  the next strip is the first one, translated by one, and
  `tendstoUniformlyOn_loopC1Dist_Icc_add_one` carries the convergence over to it.
  `exists_isCompact_eventually_stripBlend` gives the estimates on each strip.
* The variable `r` is reparametrized by `stripReparam 0 1`, which takes values in `[0, 1]`, is `0`
  for `r ≤ 1 / 4` and is `1` for `r ≥ 3 / 4`. This gives collars on which `f T` does not
  depend on `r`, and lets the estimates on `[0, 1]` hold for every `r`. Near each cut the pieces
  agree, read on `M`, so `periodicPiecewise` glues them to a smooth map
  (`contMDiff_periodicPiecewise`).

`SymplecticGeometry.Floer.exists_endCylinder_tendsto_rectangleIntegral` deduces that the integral
of a continuous two-form `φ` over `f T` on `[0, 1] × [0, 1]` tends to `0`. By periodicity in `t`
(`TauCeti.rectangleIntegral_comp_add_snd_of_periodic`) this integral is the sum of the integrals
over the strips, and on each strip it is bounded through the strip's chart
(`TauCeti.norm_rectangleIntegral_le_of_eqOn_extChartAt_symm_comp`) by a bound on `φ` in that chart
times the bounded `t`-derivative times the `r`-derivative, which tends to `0`. This replaces, for
ends that converge only in local charts, the estimate that Tau Ceti makes for its blend of a
cylinder into a loop inside one partial diffeomorphism (the private
`norm_rectangleIntegral_blend_le` of `TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area`).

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

/-- For a subdivision `τ` of `[τ 0, τ 0 + 1]` with a chart and an interval of convergence around
each strip, the chart and interval of the strip after the cut `τ (i + 1)`: that of the next strip,
or at the last cut that of the first strip, translated by one. -/
private theorem exists_next_extChartAt {n : ℕ} [NeZero n] {τ : Fin (n + 1) → ℝ}
    (hτ : StrictMono τ) (hl : τ (Fin.last n) = τ 0 + 1) {x : ℝ → M} {u : ℝ × ℝ → M}
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hxper : ∀ t, x (t + 1) = x t)
    {p a b : Fin n → ℝ} (ha : ∀ i, a i < τ i.castSucc) (hb : ∀ i, τ i.succ < b i)
    (hsrc : ∀ i,
      ∀ᶠ s in atTop, ∀ t ∈ Icc (a i) (b i), u (s, t) ∈ (extChartAt I (x (p i))).source)
    (hxs : ∀ i, ∀ t ∈ Icc (a i) (b i), x t ∈ (extChartAt I (x (p i))).source)
    (hconv : ∀ i,
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x (p i))) u x) 0 atTop (Icc (a i) (b i)))
    (i : Fin n) : ∃ q a' b' : ℝ, a' < τ i.succ ∧ τ i.succ < b' ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc a' b', u (s, t) ∈ (extChartAt I (x q)).source) ∧
      (∀ t ∈ Icc a' b', x t ∈ (extChartAt I (x q)).source) ∧
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x q)) u x) 0 atTop (Icc a' b') ∧
      (∀ j : Fin n, i.succ = j.castSucc → q = p j) ∧ (i.succ = Fin.last n → q = p 0) := by
  by_cases hi : i.succ = Fin.last n
  · have hmem {t : ℝ} (ht : t ∈ Icc (a 0 + 1) (b 0 + 1)) : t - 1 ∈ Icc (a 0) (b 0) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨p 0, a 0 + 1, b 0 + 1, ?_, ?_, (hsrc 0).mono fun s hs t ht ↦ ?_, fun t ht ↦ ?_,
      tendstoUniformlyOn_loopC1Dist_Icc_add_one huper hxper (hconv 0),
      fun j hj ↦ absurd (hi ▸ hj) (Fin.castSucc_lt_last j).ne', fun _ ↦ rfl⟩
    · rw [hi, hl]; simpa using ha 0
    · rw [hi, hl]
      have h0 := hτ (Fin.castSucc_lt_succ (i := (0 : Fin n)))
      simp only [Fin.castSucc_zero] at h0
      linarith [hb 0]
    · have := hs _ (hmem ht)
      rwa [← huper s (t - 1), sub_add_cancel] at this
    · have := hxs 0 _ (hmem ht)
      rwa [← hxper (t - 1), sub_add_cancel] at this
  · have hlt : (i : ℕ) + 1 < n := by simpa using Fin.val_lt_last hi
    set j : Fin n := ⟨i + 1, hlt⟩
    have hj : i.succ = j.castSucc := Fin.ext (by simp [j])
    refine ⟨p j, a j, b j, hj ▸ ha j, hj ▸ (hτ Fin.castSucc_lt_succ).trans (hb j), hsrc j,
      hxs j, hconv j, fun j' hj' ↦ by rw [Fin.castSucc_injective n (hj.symm.trans hj')],
      fun h ↦ absurd h hi⟩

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
  for `r ≥ 3 / 4`; and on each strip `ℝ × [τ i, τ (i + 1)]` it is `eᵢ.symm ∘ g T i`, where
  `g T i` is smooth near each point of the strip and takes values in `K i`;
* the derivative of `g T i` along `t` is bounded on the strips uniformly in large `T`, and its
  derivative along `r` tends to `0` uniformly on the strips;
* `f T` converges to `x` uniformly on `ℝ × ℝ`: for every neighbourhood `W` of the diagonal,
  for `T` large, `(f T (r, t), x t) ∈ W` for all `r` and `t`. -/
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
          ∀ i, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (τ i.castSucc) (τ i.succ),
            f T z = (extChartAt I (x (p i))).symm (g T i z) ∧
            ContDiffAt ℝ ∞ (g T i) z ∧ g T i z ∈ K i) ∧
        (∃ C, ∀ᶠ T in atTop, ∀ i, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (τ i.castSucc) (τ i.succ),
          ‖fderiv ℝ (g T i) z (0, 1)‖ ≤ C) ∧
        (∀ ε > 0, ∀ᶠ T in atTop, ∀ i, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (τ i.castSucc) (τ i.succ),
          ‖fderiv ℝ (g T i) z (1, 0)‖ ≤ ε) ∧
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ T in atTop, ∀ r t,
          (f T (r, t), x t) ∈ W := by
  obtain ⟨n, hn, τ, hτ, hl, p, a, b, δ, -, hP⟩ :=
    exists_subdivision_extChartAt_of_tendstoUniformlyOn hx.continuous hconv
  choose ha hb hsrcP hxsP hconvP hthick using hP
  clear hthick
  have : NeZero n := ⟨hn.ne'⟩
  have hlen (i : Fin n) : τ i.castSucc < τ i.succ := hτ Fin.castSucc_lt_succ
  have hxk (t : ℝ) (k : ℤ) : x (t + k) = x t := by
    simpa using (Function.Periodic.int_mul (c := 1) hxper k) t
  have huk (s t : ℝ) (k : ℤ) : u (s, t + k) = u (s, t) := by
    simpa using (Function.Periodic.int_mul (c := 1) (f := fun t ↦ u (s, t)) (huper s) k) t
  -- The chart and interval of the strip after the cut `τ (i + 1)`, translated by one at the
  -- last cut.
  choose q a' b' ha' hb' hsrcQ hxsQ hconvQ hqj hq0 using
    exists_next_extChartAt hτ hl huper hxper ha hb hsrcP hxsP hconvP
  -- A width `c₀` for the bands around the cuts.
  set c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦
    min (min ((τ i.succ - τ i.castSucc) / 2) (b i - τ i.succ))
      (min (b' i - τ i.succ) (τ i.succ - a' i))
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ by
    have := hlen i; have := hb i; have := ha' i; have := hb' i
    simp only [lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hc₀i (i : Fin n) : c₀ ≤ (τ i.succ - τ i.castSucc) / 2 ∧ c₀ ≤ b i - τ i.succ ∧
      c₀ ≤ b' i - τ i.succ ∧ c₀ ≤ τ i.succ - a' i := by
    have := Finset.inf'_le (fun i : Fin n ↦
      min (min ((τ i.succ - τ i.castSucc) / 2) (b i - τ i.succ))
        (min (b' i - τ i.succ) (τ i.succ - a' i))) (Finset.mem_univ i)
    simp only [le_min_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  choose hc₀τ hc₀b hc₀b' hc₀a' using hc₀i
  -- The weights, the reparametrization and the pieces.
  set w : Fin n → ℝ → ℝ := fun i ↦ TauCeti.linearCutoff (.id ℝ ℝ) (c₀ / 2)⁻¹ (τ i.succ - c₀)
  have hw (i : Fin n) : ContDiff ℝ ∞ (w i) := TauCeti.contDiff_linearCutoff _ _ _
  have hwI (i : Fin n) (t : ℝ) : w i t ∈ Icc (0 : ℝ) 1 :=
    ⟨TauCeti.linearCutoff_nonneg .., TauCeti.linearCutoff_le_one ..⟩
  have hw0 (i : Fin n) (t : ℝ) (ht : t ≤ τ i.succ - c₀) : w i t = 0 :=
    TauCeti.linearCutoff_eq_zero_of_le (by positivity) ht
  have hw1 (i : Fin n) (t : ℝ) (ht : τ i.succ - c₀ / 2 ≤ t) : w i t = 1 :=
    TauCeti.linearCutoff_inv_eq_one_of_add_le (by positivity) (by simp; linarith)
  set σ := stripReparam 0 1
  have hσI (r : ℝ) : σ r ∈ Icc (0 : ℝ) 1 := stripReparam_mem_Icc zero_le_one r
  set e : Fin n → PartialEquiv M E := fun i ↦ extChartAt I (x (p i))
  set G : ℝ → Fin n → ℝ × ℝ → E := fun T i ↦ stripBlend I (x (p i)) (x (q i)) u x (w i) T
  set g : ℝ → Fin n → ℝ × ℝ → E := fun T i ↦ G T i ∘ Prod.map σ id
  set h : ℝ → Fin n → ℝ × ℝ → M := fun T i z ↦ (e i).symm (g T i z)
  set f : ℝ → ℝ × ℝ → M := fun T ↦ periodicPiecewise τ (h T)
  -- The hypotheses of the estimates on strip `i`, on the interval `[τ i, τ (i + 1) + c₀]`, with
  -- the chart of the next strip on `[τ (i + 1) - c₀, τ (i + 1) + c₀]`.
  have hA (i : Fin n) : Icc (τ i.castSucc) (τ i.succ + c₀) ⊆ Icc (a i) (b i) :=
    Icc_subset_Icc (ha i).le (by linarith [hc₀b i])
  have hA' (i : Fin n) : Icc (τ i.succ - c₀) (τ i.succ + c₀) ⊆ Icc (a' i) (b' i) :=
    Icc_subset_Icc (by linarith [hc₀a' i]) (by linarith [hc₀b' i])
  have hac (i : Fin n) : τ i.castSucc ≤ τ i.succ - c₀ := by linarith [hc₀τ i, hlen i]
  have hwI' (i : Fin n) : ∀ t ∈ Icc (τ i.castSucc) (τ i.succ + c₀), w i t ∈ Icc (0 : ℝ) 1 :=
    fun t _ ↦ hwI i t
  have hxs (i : Fin n) : ∀ t ∈ Icc (τ i.castSucc) (τ i.succ + c₀), x t ∈ (e i).source :=
    fun t ht ↦ hxsP i t (hA i ht)
  have hxs' (i : Fin n) :
      ∀ t ∈ Icc (τ i.succ - c₀) (τ i.succ + c₀), x t ∈ (extChartAt I (x (q i))).source :=
    fun t ht ↦ hxsQ i t (hA' i ht)
  have hus (i : Fin n) : ∀ᶠ s in atTop, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ + c₀),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t) :=
    Eventually.of_forall fun s t _ ↦ hu.contMDiffAt
  have hsrc (i : Fin n) :
      ∀ᶠ s in atTop, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ + c₀), u (s, t) ∈ (e i).source :=
    (hsrcP i).mono fun s hs t ht ↦ hs t (hA i ht)
  have hsrc' (i : Fin n) : ∀ᶠ s in atTop, ∀ t ∈ Icc (τ i.succ - c₀) (τ i.succ + c₀),
      u (s, t) ∈ (extChartAt I (x (q i))).source :=
    (hsrcQ i).mono fun s hs t ht ↦ hs t (hA' i ht)
  have hconv (i : Fin n) := (hconvP i).mono (hA i)
  have hconv' (i : Fin n) := (hconvQ i).mono (hA' i)
  have hest (i : Fin n) := exists_isCompact_eventually_stripBlend (hac i) (hw i) (hwI' i)
    (hw0 i) hx (hxs i) (hxs' i) (hus i) (hsrc i) (hconv i) (hsrc' i) (hconv' i)
  choose K hK hKt C hreg hsmall using hest
  have hsides (i : Fin n) := eventually_stripBlend_sides (p := x (p i)) (p' := x (q i))
    (c' := τ i.succ - c₀ / 2) (b := τ i.succ + c₀) (by linarith) (hw0 i)
    (fun t ht ↦ hw1 i t ht.1) hx.continuous
    (fun t ht ↦ hxs i t ⟨(hac i).trans ht.1, ht.2⟩) (hxs' i) (hsrc' i)
    ((tendstoUniformlyOn_loopC1Dist_iff.1 (hconv' i)).1)
  have hev := (eventually_all.2 hreg).and (eventually_all.2 hsides)
  -- On the strip, the reparametrized point lies in the box of the estimates.
  have hbox (i : Fin n) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (τ i.castSucc) (τ i.succ)) :
      Prod.map σ id z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (τ i.castSucc) (τ i.succ + c₀) :=
    ⟨hσI z.1, hz.1, by rw [Prod.map_snd, id_eq]; linarith [hz.2]⟩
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
        have := hc₀τ j; have := hlen j; rw [hij] at ht; linarith [ht.2])
      simp only [h, g, G, e, comp_apply, Prod.map_apply, id_eq]
      rw [stripBlend_of_eq_zero hw, hqj i j hij]
    · rw [← hi] at ht
      rw [hleft i r t ht]
      have hw : w 0 (t - 1) = 0 := hw0 0 (t - 1) (by
        have h0 := hc₀τ 0
        simp only [Fin.castSucc_zero] at h0
        rw [hi] at ht
        linarith [ht.2])
      have hu1 : u (T, t - 1) = u (T, t) := by simpa using (huper T (t - 1)).symm
      have hx1 : x (t - 1) = x t := by simpa using (hxper (t - 1)).symm
      simp only [h, g, G, e, comp_apply, Prod.map_apply, id_eq]
      rw [stripBlend_of_eq_zero hw, hq0 i hi, hu1, hx1]
  -- On the strips, the maps `g T i` are smooth with values in `K i`, and the pieces are smooth.
  have hgz : ∀ᶠ T in atTop, ∀ i, ∀ z : ℝ × ℝ, z.2 ∈ Icc (τ i.castSucc) (τ i.succ) →
      ContDiffAt ℝ ∞ (g T i) z ∧ g T i z ∈ K i := by
    filter_upwards [eventually_all.2 hreg] with T hT i z hz
    obtain ⟨hc, hK', -⟩ := hT i _ (hbox i hz)
    exact ⟨hc.comp z ((contDiff_stripReparam le_rfl 0 1).prodMap contDiff_id).contDiffAt, hK'⟩
  have hh : ∀ᶠ T in atTop, ∀ i r, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (h T i) (r, t) := by
    filter_upwards [hgz] with T hT i r t ht
    obtain ⟨hc, hK'⟩ := hT i (r, t) ht
    exact ((contMDiffOn_extChartAt_symm (x (p i))).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (hKt i hK'))).comp (r, t) hc.contMDiffAt
  -- The glued map is the piece of the strip of the point, up to a translation in `t`.
  have hfeq (T : ℝ) (i : Fin n) (k : ℤ) {r t : ℝ} (ht : t - k ∈ Ico (τ i.castSucc) (τ i.succ)) :
      f T (r, t) = h T i (r, t - k) :=
    periodicPiecewise_eq_of_sub_intCast_mem_Ico hτ.monotone hl k ht
  have hσd (r : ℝ) : HasDerivAt σ (deriv σ r) r :=
    (hasDerivAt_stripReparam 0 1 r).differentiableAt.hasDerivAt
  refine ⟨n, hn, τ, hτ, hl, p, K, fun i ↦ ⟨hK i, hKt i⟩, f, g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev, hglue, hgz, hh, eventually_all.2 hsrcP]
      with T hT hTg hTz hTh hTs
    obtain ⟨hcut, hwrap⟩ := eq_on_cuts_of_eq_on_bands hl (by positivity) hTg.1 hTg.2
    refine ⟨contMDiff_periodicPiecewise hτ hl (by positivity) hTg.1 hTg.2 hTh,
      fun r t ↦ periodicPiecewise_add_one r t, fun r hr t ↦ ?_, fun r hr t ↦ ?_,
      fun i z hz ↦ ⟨?_, hTz i z hz.2⟩⟩
    · obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico_castSucc_succ hl t
      have hσ0 : σ r = 0 := stripReparam_of_le zero_le_one (by linarith)
      have hut : u (T, t - k) = u (T, t) := by simpa using (huk T (t - k) k).symm
      rw [hfeq T i k hk]
      simp only [h, g, G, e, comp_apply, Prod.map_apply, id_eq]
      rw [hσ0, ((hT.2 i).1 (t - k) (by linarith [hk.2])).1,
        (extChartAt I (x (p i))).left_inv (hTs i _ (hA i ⟨hk.1, by linarith [hk.2]⟩)), hut]
    · obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico_castSucc_succ hl t
      have hσ1 : σ r = 1 := stripReparam_of_ge zero_le_one (by linarith)
      have hxt : x (t - k) = x t := by simpa using (hxk (t - k) k).symm
      rw [hfeq T i k hk]
      simp only [h, g, G, e, comp_apply, Prod.map_apply, id_eq]
      rw [hσ1, ((hT.2 i).1 (t - k) (by linarith [hk.2])).2,
        (extChartAt I (x (p i))).left_inv (hxsP i _ (hA i ⟨hk.1, by linarith [hk.2]⟩)), hxt]
    · obtain ⟨r, t⟩ := z
      have := periodicPiecewise_eq_of_mem_Icc hτ hl hcut hwrap i 0 (r := r) (t := t)
        (by simpa using hz.2)
      simp only [Int.cast_zero, sub_zero] at this
      exact this
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty C, ?_⟩
    filter_upwards [eventually_all.2 hreg] with T hT i z hz
    obtain ⟨hc, -, hC⟩ := hT i _ (hbox i hz.2)
    obtain ⟨r, t⟩ := z
    simp only [g, G]
    rw [(hσd r).fderiv_comp_prodMap_id_apply (y := t) rfl (hc.differentiableAt (by simp)), mul_zero]
    exact hC.trans (Finset.le_sup' C (Finset.mem_univ i))
  · intro ε hε
    filter_upwards [eventually_all.2 hreg,
      eventually_all.2 fun i ↦ hsmall i (ε / 4) (by positivity)] with T hT hT' i z hz
    obtain ⟨hc, -, -⟩ := hT i _ (hbox i hz.2)
    obtain ⟨r, t⟩ := z
    simp only [g, G]
    rw [(hσd r).fderiv_comp_prodMap_id_apply (y := t) rfl (hc.differentiableAt (by simp)),
      mul_one, show (deriv σ r, (0 : ℝ)) = deriv σ r • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
      norm_smul]
    have hd := deriv_stripReparam_mem_Icc 0 1 r
    rw [Real.norm_of_nonneg hd.1]
    calc _ ≤ 4 * (ε / 4) :=
          mul_le_mul hd.2 (hT' i _ (hbox i hz.2)).1 (norm_nonneg _) (by norm_num)
      _ = ε := by ring
  · intro W hW
    have hW' (i : Fin n) := eventually_extChartAt_symm_stripBlend_mem (hac i) (hw i) (hwI' i)
      (hw0 i) hx (hxs i) (hxs' i) (hus i) (hsrc i) (hconv i) (hsrc' i) (hconv' i) hW
    filter_upwards [eventually_all.2 hW'] with T hT r t
    obtain ⟨i, k, hk⟩ := exists_sub_intCast_mem_Ico_castSucc_succ hl t
    have hxt : x t = x (t - k) := by simpa using hxk (t - k) k
    rw [hfeq T i k hk, hxt]
    exact hT i (σ r, t - k) (hbox i (z := (r, t - k)) ⟨hk.1, hk.2.le⟩)

/-- **Thin smooth cylinders of small area from the far loops of an end.** Let `x : ℝ → M` be a
smooth loop and `u : ℝ × ℝ → M` a smooth cylinder, both of period one in `t`, whose loops
`u (s, ·)` converge to `x` in `C¹` in the charts `extChartAt I (x t₀)` as `s → ∞`, as in
`exists_endCylinder`, and let `φ` be a continuous two-form on `M`.

Then there are maps `f T : ℝ × ℝ → M` such that, for `T` large, `f T` is smooth, has period one
in `t`, is `u (T, t)` for `r ≤ 1 / 4` and `x t` for `r ≥ 3 / 4`; the integral of `φ` over `f T` on
`[0, 1] × [0, 1]` tends to `0` as `T → ∞`; and `f T` converges to `x` uniformly on `ℝ × ℝ`. -/
theorem exists_endCylinder_tendsto_rectangleIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : TauCeti.RoughForm I M F 2} (hφ : TauCeti.IsSmoothForm I 0 φ) {x : ℝ → M}
    (hx : ContMDiff 𝓘(ℝ) I ∞ x) (hxper : ∀ t, x (t + 1) = x t)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (huper : ∀ s t, u (s, t + 1) = u (s, t))
    (hconv : ∀ t₀, ∃ ρ > 0, (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 atTop (Icc (t₀ - ρ) (t₀ + ρ))) :
    ∃ f : ℝ → ℝ × ℝ → M,
      (∀ᶠ T in atTop, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (f T) ∧
        (∀ r t, f T (r, t + 1) = f T (r, t)) ∧
        (∀ r ≤ 1 / 4, ∀ t, f T (r, t) = u (T, t)) ∧
        (∀ r, 3 / 4 ≤ r → ∀ t, f T (r, t) = x t)) ∧
      Tendsto (fun T ↦ TauCeti.rectangleIntegral φ (f T) (0, 0) (1, 1)) atTop (𝓝 0) ∧
      ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ T in atTop, ∀ r t, (f T (r, t), x t) ∈ W := by
  obtain ⟨n, -, τ, hτ, hl, p, K, hK, f, g, hf, ⟨C, hC⟩, hsmall, hW⟩ :=
    exists_endCylinder hx hxper hu huper hconv
  refine ⟨f, hf.mono fun T hT ↦ ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩, ?_, hW⟩
  have hlen (i : Fin n) : τ i.castSucc ≤ τ i.succ := (hτ Fin.castSucc_lt_succ).le
  -- A bound for `φ` in the chart of each strip, on the compact set where `g T i` takes values.
  have hB (i : Fin n) : ∃ B, ∀ q ∈ K i, ‖φ.inChartAt (x (p i)) q‖ ≤ B :=
    (hK i).1.exists_bound_of_continuousOn ((hφ.continuousOn_inChartAt _).mono (hK i).2)
  choose B hB using hB
  -- The integral over each strip is at most a constant times the bound on the `r`-derivative.
  have hstrip : ∀ ε > 0, ∀ᶠ T in atTop, ∀ i : Fin n,
      ‖TauCeti.rectangleIntegral φ (f T) (0, τ i.castSucc) (1, τ i.succ)‖ ≤
        B i * C * (τ i.succ - τ i.castSucc) * ε := by
    intro ε hε
    filter_upwards [hf, hC, hsmall ε hε] with T hT hTC hTε i
    have hsub : uIoo (0 : ℝ) 1 ×ˢ uIoo (τ i.castSucc) (τ i.succ) ⊆
        (univ : Set ℝ) ×ˢ Icc (τ i.castSucc) (τ i.succ) := fun z hz ↦
      ⟨trivial, Ioo_subset_Icc_self (by simpa [uIoo_of_le (hlen i)] using hz.2)⟩
    have hle := TauCeti.norm_rectangleIntegral_le_of_eqOn_extChartAt_symm_comp (φ := φ)
      (a := (0, τ i.castSucc)) (b := (1, τ i.succ)) (A₁ := ε) (A₂ := C)
      (fun z hz ↦ (hT.2.2.2.2 i z ⟨trivial, by simpa [uIcc_of_le (hlen i)] using hz.2⟩).1)
      ((hK i).2.trans_eq (isOpen_extChartAt_target _).interior_eq.symm)
      (fun z hz ↦ (hT.2.2.2.2 i z (hsub hz)).2.1.differentiableAt (by simp))
      (fun z hz ↦ (hT.2.2.2.2 i z (hsub hz)).2.2) (hB i) (fun z hz ↦ hTε i z (hsub hz))
      (fun z hz ↦ hTC i z (hsub hz))
    refine hle.trans_eq ?_
    simp only [sub_zero, abs_one, abs_of_nonneg (sub_nonneg.2 (hlen i))]
    ring
  -- The integral over `[0, 1] × [0, 1]` is the sum of the integrals over the strips.
  set τ' : ℕ → ℝ := fun k ↦ τ ⟨min k n, by omega⟩
  have hτ'0 : τ' 0 = τ 0 := by simp [τ']
  have hτ'n : τ' n = τ 0 + 1 := by rw [← hl]; simp [τ', Fin.last]
  have hτ'i (i : Fin n) : τ' i = τ i.castSucc :=
    congrArg τ (Fin.ext (by simp))
  have hτ'i1 (i : Fin n) : τ' (i + 1) = τ i.succ :=
    congrArg τ (Fin.ext (by simp))
  have hsum : ∀ᶠ T in atTop, TauCeti.rectangleIntegral φ (f T) (0, 0) (1, 1) =
      ∑ i : Fin n, TauCeti.rectangleIntegral φ (f T) (0, τ i.castSucc) (1, τ i.succ) := by
    filter_upwards [hf] with T hT
    have hmd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I (f T) := hT.1.mdifferentiable (by simp)
    -- By periodicity, the integral over `[0, 1] × [0, 1]` is that over `[0, 1] × [τ 0, τ 0 + 1]`.
    have hrot := TauCeti.rectangleIntegral_comp_add_snd_of_periodic φ hmd (T := 1)
      (fun z ↦ hT.2.1 z.1 z.2) (τ 0) 0 1 0
    rw [TauCeti.rectangleIntegral_comp_add_right φ hmd] at hrot
    have hadd := TauCeti.sum_rectangleIntegral_adjacent_snd hφ (hT.1.of_le (by simp)) 0 1 τ' n
    rw [hτ'0, hτ'n, ← Fin.sum_univ_eq_sum_range] at hadd
    simp only [hτ'i, hτ'i1] at hadd
    rw [hadd]
    simpa [add_comm] using hrot.symm
  -- Hence the integral is at most a fixed constant times any bound on the `r`-derivatives.
  set D := ∑ i : Fin n, B i * C * (τ i.succ - τ i.castSucc)
  refine NormedAddGroup.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hε : 0 < δ / (|D| + 1) := by positivity
  filter_upwards [hsum, hstrip _ hε] with T hT hT'
  rw [hT]
  calc _ ≤ ∑ i : Fin n, ‖TauCeti.rectangleIntegral φ (f T) (0, τ i.castSucc) (1, τ i.succ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin n, B i * C * (τ i.succ - τ i.castSucc) * (δ / (|D| + 1)) :=
        Finset.sum_le_sum fun i _ ↦ hT' i
    _ = D * (δ / (|D| + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ |D| * (δ / (|D| + 1)) := by gcongr; exact le_abs_self D
    _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg D]

end SymplecticGeometry.Floer

end

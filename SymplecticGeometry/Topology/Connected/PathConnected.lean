/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Path.Extend.Basic
import TauCeti.Topology.UnitInterval

/-!
# Paths to the limit of a curve, and extending maps across a band

`IsPathConnected.exists_continuous_eventuallyEq_nhdsSet_ends`: a map from the plane into a
topological space, continuous on an open set `V` containing the two ends `{±1} × [-1, 1]` of the
square `[-1, 1]²` and with values on `V` in a path-connected set `S`, agrees near the two ends with
a continuous map from the whole plane into `S`.

This is the topological part of attaching a band, or a handle of index one, along its two ends,
as in Milnor's handle decompositions. The map is built in three pieces: near each end it is the
given map, precomposed with a map that clamps the coordinates and shrinks the second coordinate
to `0`; in the middle it follows a path in `S` joining the two values so reached.

`joined_of_tendsto_atBot`: every value of a continuous curve `f : ℝ → X` that converges to `y`
as `s → -∞` is joined to `y` by a path, which follows `f` reparametrized by a logarithm.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963, §3 (attaching a handle).
-/

public section

open Set Topology Filter

/-- **A curve is joined to its limit at `-∞`.** If a continuous curve `f : ℝ → X` converges to
`y` as `s → -∞`, then each value `f s` is joined to `y` by a path. -/
theorem joined_of_tendsto_atBot {X : Type*} [TopologicalSpace X] {f : ℝ → X} {y : X}
    (hf : Continuous f) (hy : Tendsto f atBot (𝓝 y)) (s : ℝ) : Joined (f s) y := by
  -- The curve `r ↦ f (s + log r)` on `(0, ∞)`, extended by `y` on `(-∞, 0]`.
  let g : ℝ → X := fun r ↦ if r ≤ 0 then y else f (s + Real.log r)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun r ↦ ?_
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · refine (continuousAt_const (y := y)).congr ?_
      filter_upwards [Iio_mem_nhds hr] with x hx
      simp [g, (mem_Iio.1 hx).le]
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [g, (mem_Iio.1 hx).le]
      · have h := hy.comp (tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero)
        refine (by simpa [g] using h : Tendsto _ _ (𝓝 (g 0))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [g, not_le.2 (mem_Ioi.1 hx)]
    · have h : ContinuousAt (fun x ↦ f (s + Real.log x)) r :=
        hf.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hr.ne'))
      refine h.congr ?_
      filter_upwards [Ioi_mem_nhds hr] with x hx
      simp [g, not_le.2 (mem_Ioi.1 hx)]
  simpa [g, not_le.2 one_pos] using (PathConnectedSpace.joined (1 : ℝ) 0).map hg

/-- The strips `1 - 2δ ≤ |s| ≤ 1 + δ`, `|t| ≤ 1 + δ` lie in the `ε`-thickening of the two ends
`{±1} × [-1, 1]` of the square, for `3δ ≤ ε`. -/
private theorem mem_thickening_ends {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε / 3) {p : ℝ × ℝ}
    (h1 : 1 - 2 * δ ≤ |p.1|) (h2 : |p.1| ≤ 1 + δ) (h3 : |p.2| ≤ 1 + δ) :
    p ∈ Metric.thickening ε (({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  refine Metric.mem_thickening_iff.2
    ⟨(if 0 ≤ p.1 then 1 else -1, max (-1) (min 1 p.2)), ⟨?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
  rw [abs_le] at h3
  have ht : -ε < p.2 - max (-1) (min 1 p.2) ∧ p.2 - max (-1) (min 1 p.2) < ε := by
    rcases min_cases 1 p.2 with h4 | h4 <;>
      rcases max_cases (-1) (min 1 p.2) with h5 | h5 <;>
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  split_ifs with h
  · rw [abs_of_nonneg h] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ht⟩
  · rw [abs_of_neg (not_le.1 h)] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ht⟩

/-- For `0 ≤ b` and `b + δ ≤ r`, there is a continuous map `ψ` of the plane that sends the strips
`b ≤ |s|` into the strips `b ≤ |s| ≤ r`, `|t| ≤ r`, sends each point `(±b, t)` to `(±b, 0)`, and
fixes each point with `b + δ ≤ |s| ≤ r` and `|t| ≤ r`. It clamps both coordinates to `[-r, r]` and
then scales the second by a cut-off in the first. -/
private theorem exists_retraction_strips {b δ r : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hbr : b + δ ≤ r) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, Continuous ψ ∧
      (∀ p, b ≤ |p.1| → b ≤ |(ψ p).1| ∧ |(ψ p).1| ≤ r ∧ |(ψ p).2| ≤ r) ∧
      (∀ p, |p.1| = b → ψ p = (p.1, 0)) ∧
      (∀ p, b + δ ≤ |p.1| → |p.1| ≤ r → |p.2| ≤ r → ψ p = p) := by
  have h : -r ≤ r := by linarith
  let c : ℝ → ℝ := fun x ↦ projIcc (-r) r h x
  let μ : ℝ → ℝ := fun s ↦ projIcc 0 1 zero_le_one ((|s| - b) / δ)
  have hc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have hμ : Continuous μ :=
    continuous_subtypeVal.comp (continuous_projIcc.comp (by fun_prop))
  have hc_abs (x : ℝ) : |c x| ≤ r := abs_projIcc_le h x
  have hc_eq {x : ℝ} (hx : |x| ≤ r) : c x = x := by
    simp only [c, projIcc_of_mem h (abs_le.1 hx)]
  -- Clamping keeps points with `b ≤ |x|` there, since `b ≤ r`.
  have hc_ge {x : ℝ} (hx : b ≤ |x|) : b ≤ |c x| := by
    rcases le_or_gt x (-r) with h1 | h1
    · simp only [c, projIcc_of_le_left h h1, abs_neg]
      exact (show b ≤ r by linarith).trans (le_abs_self r)
    rcases le_or_gt r x with h2 | h2
    · simp only [c, projIcc_of_right_le h h2]
      exact (show b ≤ r by linarith).trans (le_abs_self r)
    · rwa [hc_eq (abs_le.2 ⟨h1.le, h2.le⟩)]
  have hμ_mem (s : ℝ) : μ s ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one _).property
  refine ⟨fun p ↦ (c p.1, μ (c p.1) * c p.2), by fun_prop, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun p h1 h2 h3 ↦ ?_⟩
  · refine ⟨hc_ge hp, hc_abs _, ?_⟩
    rw [abs_mul, abs_of_nonneg (hμ_mem _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hμ_mem _).2).trans (hc_abs _)
  · have h0 : μ p.1 = 0 := by
      simp only [μ, hp, sub_self, zero_div, projIcc_left]
    simp [hc_eq (hp.trans_le (by linarith)), h0]
  · have h1' : μ p.1 = 1 := by
      have : 1 ≤ (|p.1| - b) / δ := by rw [le_div_iff₀ hδ]; linarith
      simp only [μ, projIcc_of_right_le zero_le_one this]
    simp [hc_eq h2, hc_eq h3, h1']

/-- **Extending a map into a path-connected set across a band.** Let `S` be a path-connected set
in a topological space `X`, and `g : ℝ × ℝ → X` a map that is continuous on an open set `V`
containing the two ends `{±1} × [-1, 1]` of the square `[-1, 1]²` and sends `V` into `S`. Then
some continuous map `γ` from the plane into `S` agrees with `g` on a neighbourhood of the two
ends. -/
theorem IsPathConnected.exists_continuous_eventuallyEq_nhdsSet_ends {X : Type*}
    [TopologicalSpace X] {S : Set X} (hS : IsPathConnected S) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hends : ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ V) {g : ℝ × ℝ → X} (hg : ContinuousOn g V)
    (hgS : MapsTo g V S) :
    ∃ γ : C(ℝ × ℝ, X), (∀ x, γ x ∈ S) ∧
      ⇑γ =ᶠ[𝓝ˢ (({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)] g := by
  -- A margin `δ` such that the strips `1 - 2δ ≤ |s| ≤ 1 + δ`, `|t| ≤ 1 + δ` lie in `V`.
  obtain ⟨ε, hε, hεV⟩ := ((Set.toFinite ({-1, 1} : Set ℝ)).isCompact.prod
    isCompact_Icc).exists_thickening_subset_open hV hends
  set δ := min (ε / 3) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = 1 - 2 * δ := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 1 + δ := ⟨_, rfl⟩
  have hb : 0 < b := by linarith
  have hW (p : ℝ × ℝ) (h1 : b ≤ |p.1|) (h2 : |p.1| ≤ r) (h3 : |p.2| ≤ r) : p ∈ V :=
    hεV (mem_thickening_ends hδ0 (min_le_left _ _) (hb_def ▸ h1) (hr_def ▸ h2) (hr_def ▸ h3))
  obtain ⟨ψ, hψ, hψW, hψb, hψid⟩ := exists_retraction_strips hb.le hδ0 (by linarith : b + δ ≤ r)
  have hψV {p : ℝ × ℝ} (hp : b ≤ |p.1|) : ψ p ∈ V :=
    have h := hψW p hp
    hW _ h.1 h.2.1 h.2.2
  -- A path in `S` joining the values at `(-b, 0)` and `(b, 0)`.
  have hm (s : ℝ) (hs : |s| = b) : g (s, 0) ∈ S :=
    hgS (hW _ hs.ge (by rw [hs]; linarith) (by simp; linarith))
  have hbb : |b| = b := abs_of_pos hb
  let p := (hS.joinedIn _ (hm (-b) (by rw [abs_neg, hbb])) _ (hm b hbb)).somePath
  have hp_mem : ∀ t, p.extend t ∈ S := p.forall_extend_iff.2 (JoinedIn.somePath_mem _)
  -- The continuous family: the path in the middle, `g ∘ ψ` on the two sides.
  let γf : ℝ × ℝ → X := fun x ↦
    if |x.1| ≤ b then p.extend ((x.1 / b + 1) / 2) else g (ψ x)
  have hγf : Continuous γf := by
    refine continuous_if_le (continuous_abs.comp continuous_fst) continuous_const
      (p.extend.continuous.comp (by fun_prop)).continuousOn
      (hg.comp hψ.continuousOn fun x hx ↦ hψV hx) fun x hx ↦ ?_
    rw [hψb x hx]
    rcases (abs_eq hb.le).1 hx with h | h
    · rw [h, div_self hb.ne']
      norm_num
    · rw [h, neg_div, div_self hb.ne']
      norm_num
  refine ⟨⟨γf, hγf⟩, fun x ↦ ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, γf]
    split_ifs with h
    · exact hp_mem _
    · exact hgS (hψV (not_le.1 h).le)
  -- On the open set where `1 - δ < |s| < 1 + δ` and `|t| < 1 + δ`, which contains the ends, the
  -- map is `g`.
  let U : Set (ℝ × ℝ) := {x | 1 - δ < |x.1|} ∩ {x | |x.1| < r} ∩ {x | |x.2| < r}
  have hUo : IsOpen U :=
    ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hQU : ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ U := by
    rintro x ⟨h1, h2⟩
    have ha : |x.1| = 1 := by
      rcases (by simpa using h1 : x.1 = -1 ∨ x.1 = 1) with h | h <;> simp [h]
    have hb2 : |x.2| ≤ 1 := abs_le.2 h2
    exact ⟨⟨show 1 - δ < |x.1| by linarith, show |x.1| < r by linarith⟩,
      show |x.2| < r by linarith⟩
  filter_upwards [hUo.mem_nhdsSet.2 hQU] with x hx
  have h1 : 1 - δ < |x.1| := hx.1.1
  have hn : ¬ |x.1| ≤ b := by intro h; linarith
  simp only [ContinuousMap.coe_mk, γf, hn, ↓reduceIte,
    hψid x (by linarith) hx.1.2.le hx.2.le]

end

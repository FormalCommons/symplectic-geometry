/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.EndArea
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.Asymptotic.Area

/-!
# The area of a cap carried along an end that converges in local charts

Let `u : ℝ × ℝ → M` be a smooth cylinder of period one in `t`, in a compact manifold, whose loops
converge in `C¹` to a smooth loop `x` of period one as `s → ∞`, in the charts `extChartAt I (x t₀)`:
for every `t₀`, on an interval `[t₀ - ρ, t₀ + ρ]`, eventually `u (s, t)` lies in the source of the
chart and `loopC1Dist (extChartAt I (x t₀)) u x` tends to `0` uniformly. This is the form of the
conclusion of
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`.
This file computes, under this hypothesis, the area of a cap carried along the end of `u` from its
loop at height `0` to `x`.

## Main results

* `SymplecticGeometry.Floer.tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`: convergence
  in `C¹` in one chart gives the convergence of the points `u (s, t)` with their velocities along
  `t` in the tangent bundle.
* `RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_tendsto_tangentBundle`:
  if the loops of `u` with their velocities converge in the tangent bundle to `x` with its velocity
  as `s → ∞`, then for a closed `C¹` two-form `φ` and a raw cap `D` of the loop at height `0`, the
  integrals of `φ` over `u` on `[0, T] × [0, 1]` tend to the area of `D` minus that of `D` carried
  along the free homotopy that `u` traces on `[0, ∞)`. This is the counterpart at `s → ∞` of Tau
  Ceti's
  `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`.
* `RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist`:
  the same under convergence in `C¹` in local charts. This is Tau Ceti's
  `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong` with the
  convergence read in local charts instead of in one partial diffeomorphism whose source contains
  the whole loop.
* `SphericalCapClass.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist`:
  the same for cap classes.

The theorems about Tau Ceti's caps and cap classes are in Tau Ceti's namespaces
`TauCeti.Floer.RawCap` and `TauCeti.Floer.SphericalCapClass`, next to their analogues there.

The proof of the second reduces to Tau Ceti's
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`,
which needs no chart around the whole loop: it asks for the convergence of the loops with their
velocities in the tangent bundle, at `s → -∞`. The convergence at the ends of `[0, 1]` from both
sides follows from periodicity. The cylinder is reflected in `s`
(`TauCeti.rectangleIntegral_comp_prodMap_neg_id`); the free
homotopy that the reflected cylinder traces below the height `0` is the reverse of the one that
`u` traces on `[0, ∞)` (`TauCeti.eq_asymptoticLoopHomotopy`), and carrying a cap back along the
reversed homotopy gives it back (`TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`).
The loop of the free homotopy at time `0` is the loop of `u` at height `0` by
`TauCeti.Floer.ConvergentEnd.apply_zero_eq`, a public copy of a private lemma of Tau Ceti. For the
third, the convergence in the tangent bundle is read in the trivialization at `x t₀`, where the
velocity of a curve is the derivative of the curve read in the chart (Tau Ceti's
`TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`).

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace SymplecticGeometry.Floer

open TauCeti TauCeti.Manifold TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **`C¹` convergence of loops in a chart gives convergence of their velocities in the tangent
bundle.** Let `u` be a `C¹` cylinder and `x` a `C¹` loop, and suppose that, as `s` runs along a
filter `l`, the points `u (s, t)` eventually lie in the source of the extended chart `e` at
`x t₀` for `t ∈ [t₀ - ρ, t₀ + ρ]`, and the `C¹` distance `loopC1Dist e u x` tends to `0` uniformly
there. Then the points `u (s, t)` with their velocities along `t` tend to `x t₀` with its velocity,
in the tangent bundle, as `s` runs along `l` and `t → t₀`. -/
theorem tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist [IsManifold I 1 M]
    {u : ℝ × ℝ → M} {x : ℝ → M} {l : Filter ℝ} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hx : ContMDiff 𝓘(ℝ) I 1 x)
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source)
    (hconv : TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 l
      (Icc (t₀ - ρ) (t₀ + ρ))) :
    Tendsto (fun p : ℝ × ℝ ↦
      (⟨u p, curveVelocity I (fun t ↦ u (p.1, t)) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨x t₀, curveVelocity I x t₀⟩) := by
  set e := extChartAt I (x t₀)
  have hIcc : Icc (t₀ - ρ) (t₀ + ρ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  -- The distance tends to `0` jointly in `s` and `t → t₀`.
  have hd : Tendsto (fun p : ℝ × ℝ ↦ loopC1Dist e u x p.1 p.2) (l ×ˢ 𝓝 t₀) (𝓝 0) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(hconv ε hε).prod_mk hIcc] with p hp
    simpa [dist_comm] using hp.1 p.2 hp.2
  have hsrc' : ∀ᶠ p in l ×ˢ 𝓝 t₀, u p ∈ e.source := by
    filter_upwards [hsrc.prod_mk hIcc] with p hp
    exact hp.1 p.2 hp.2
  -- The loop read in the chart is `C¹` near `t₀`.
  have hO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source _).preimage hx.continuous
  have ht₀ : x ⁻¹' e.source ∈ 𝓝 t₀ := hO.mem_nhds (mem_extChartAt_source _)
  have hex : ContDiffOn ℝ 1 (e ∘ x) (x ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp hx.contMDiffOn
      fun _ h ↦ by simpa [e] using h)
  have hsnd : Tendsto (fun p : ℝ × ℝ ↦ p.2) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  have hxv := ((hex.continuousOn.continuousAt ht₀).tendsto).comp hsnd
  have hxd := ((hex.continuousOn_deriv_of_isOpen hO le_rfl).continuousAt ht₀).tendsto.comp hsnd
  -- The points converge.
  have hval : Tendsto (fun p ↦ e (u p)) (l ×ˢ 𝓝 t₀) (𝓝 (e (x t₀))) := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ e (u p) - e (x p.2)) (l ×ˢ 𝓝 t₀) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun p ↦ norm_sub_le_loopC1Dist p.1 p.2) hd)
    simpa using h0.add hxv
  have hbase : Tendsto u (l ×ˢ 𝓝 t₀) (𝓝 (x t₀)) :=
    ((chartAt H (x t₀)).tendsto_extend_comp_iff (I := I)
      (by simpa [e, extChartAt_source] using hsrc') (mem_chart_source H (x t₀))).1 hval
  simp only [curveVelocity_apply]
  refine tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp
    (Q := fun (p : ℝ × ℝ) t ↦ u (p.1, t)) (z := Prod.snd) hx.continuous.continuousAt
    (mem_extChartAt_source _) (Eventually.of_forall fun p : ℝ × ℝ ↦
      (hu.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ ↦ (p.1, t))).continuousAt) hbase 1 ?_
  simp only [fderiv_apply_one_eq_deriv]
  -- The derivatives along `t` converge.
  have hder : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (e ∘ u) p (0, 1)) (l ×ˢ 𝓝 t₀)
      (𝓝 (deriv (e ∘ x) t₀)) := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ (e ∘ u) p (0, 1) - deriv (e ∘ x) p.2)
        (l ×ˢ 𝓝 t₀) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun p ↦ norm_fderiv_apply_sub_deriv_le_loopC1Dist p.1 p.2) hd)
    simpa using h0.add hxd
  refine hder.congr' ?_
  filter_upwards [hsrc'] with ⟨s, t⟩ hp
  have hdiff : DifferentiableAt ℝ (e ∘ u) (s, t) :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_extChartAt
      (by simpa [e] using hp)).comp _ (hu.mdifferentiable one_ne_zero _))
  exact (hasDerivAt_slice_right hdiff).deriv.symm

end SymplecticGeometry.Floer

namespace TauCeti.Floer

open TauCeti.Manifold SymplecticGeometry.Floer

section Area

open scoped Topology.Homotopy ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : RoughForm I M W 2}

/-- **The area of a cap carried along an end whose loops converge in the tangent bundle.** Let `u`
be a smooth map of the plane of period one in its second coordinate, into a compact manifold, and
`x` a smooth loop of period one, such that for every `t ∈ [0, 1]` the points `u (s, t')` with their
velocities along `t'` converge in the tangent bundle to `x t` with its velocity, as `s → ∞` and
`t' → t` in `[0, 1]`. Let `F` be the free homotopy of loops traced by `u` along `[0, ∞)`, from its
loop `γ₀` at height `0` to the loop `γ₁` of `x`, and let `φ` be a closed `C¹` two-form. If both
loops have smooth based caps, then for every raw cap `D` of `γ₀` the integral of `φ` over `u` on
`[0, T] × [0, 1]` converges as `T → ∞`, to the area of `D` minus that of the cap carried along `F`.

This is the counterpart at `s → ∞`, with the homotopy `F` traced along `[0, ∞)`, of Tau Ceti's
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`,
and has the conclusion of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong` without its
hypotheses on one partial diffeomorphism whose source contains the whole loop. -/
theorem RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_tendsto_tangentBundle
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I ∞ x) (hxp : Periodic x 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℝ × ℝ ↦
      (⟨u p, curveVelocity I (fun t ↦ u (p.1, t)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, curveVelocity I x t⟩))
    {y z : M} {γ₀ : Ω M y} {γ₁ : Ω M z} (hγ₁ : ∀ t : unitInterval, γ₁ t = x t)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    Tendsto (fun T ↦ rectangleIntegral φ u (0, 0) (T, 1)) atTop
      (𝓝 (RawCap.area φ h₀ D - RawCap.area φ h₁ (RawCap.transportAlong F D))) := by
  -- The points of `u` converge to those of `x`, at `t ∈ [0, 1]` and from both sides, by
  -- periodicity at the ends of `[0, 1]`.
  have hπ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto u (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (x t)) :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt.tendsto.comp
      (hlim t ht)
  have hux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t)) := by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [← nhdsLE_sup_nhdsGE, prod_sup]
      refine Tendsto.sup ?_ ?_
      · have h1 := hπ 1 ⟨zero_le_one, le_rfl⟩
        rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at h1
        have hm : Tendsto (fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) (atTop ×ˢ 𝓝[≤] 0)
            (atTop ×ˢ 𝓝[≤] 1) :=
          tendsto_id.prodMap (by
            have hc : Continuous fun s : ℝ ↦ s + 1 := by fun_prop
            simpa using hc.continuousWithinAt.tendsto_nhdsWithin (x := 0) (s := Iic 0) (t := Iic 1)
              fun s (hs : s ≤ 0) ↦ show s + 1 ≤ 1 by linarith)
        simpa [comp_def, hup, ← hxp 0] using h1.comp hm
      · rw [← nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
        exact hπ 0 ht
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [← nhdsLE_sup_nhdsGE, prod_sup]
      refine Tendsto.sup ?_ ?_
      · rw [← nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
        exact hπ 1 ht
      · have h1 := hπ 0 ⟨le_rfl, zero_le_one⟩
        rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h1
        have hm : Tendsto (fun p : ℝ × ℝ ↦ (p.1, p.2 - 1)) (atTop ×ˢ 𝓝[≥] 1)
            (atTop ×ˢ 𝓝[≥] 0) :=
          tendsto_id.prodMap (by
            have hc : Continuous fun s : ℝ ↦ s - 1 := by fun_prop
            simpa using hc.continuousWithinAt.tendsto_nhdsWithin (x := 1) (s := Ici 1) (t := Ici 0)
              fun s (hs : 1 ≤ s) ↦ show 0 ≤ s - 1 by linarith)
        have hu1 (z : ℝ × ℝ) : u (z.1, z.2 - 1) = u z := by
          simpa using (hup (z.1, z.2 - 1)).symm
        simpa [comp_def, hu1, ← hxp 0] using h1.comp hm
    rw [← nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0 h1)]
    exact hπ t ht
  -- The reflected cylinder `w`, whose loops converge to `x` as `s → -∞`.
  set w : ℝ × ℝ → M := u ∘ Prod.map Neg.neg id with hw_def
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w :=
    hu.comp (contDiff_neg.prodMap contDiff_id).contMDiff
  have hwp (z : ℝ × ℝ) : w (z.1, z.2 + 1) = w z := hup (-z.1, z.2)
  have hlimw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (fun p : ℝ × ℝ ↦
      (⟨w p, curveVelocity I (fun t ↦ w (p.1, t)) p.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, curveVelocity I x t⟩) :=
    (hlim t ht).comp (tendsto_neg_atBot_atTop.prodMap tendsto_id)
  have hwx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto w (atBot ×ˢ 𝓝 t) (𝓝 (x t)) :=
    (hux t ht).comp (tendsto_neg_atBot_atTop.prodMap tendsto_id)
  -- The loop of `u` at height `0` is `γ₀`.
  have hγ₀ (t : unitInterval) : γ₀ t = w (0, t) := by
    simpa [hw_def] using (ConvergentEnd.apply_zero_eq hF t).symm
  have hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 0, z.2) :=
    hw.continuous.comp (by fun_prop)
  have hloop (s : ℝ) : w (min s 0, 0) = w (min s 0, 1) := by
    simpa using (hwp (min s 0, 0)).symm
  have hb (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 0, z.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₁ t)) := by
    rw [hγ₁]
    refine (hwx t t.property).congr' ?_
    filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    rw [min_eq_left hz]
  have ht (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 0, z.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₀ t)) := by
    rw [hγ₀]
    have hc : Tendsto (fun z : ℝ × ℝ ↦ w (0, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (w (0, t))) :=
      ((hw.continuous.comp (continuous_const.prodMk continuous_id)).tendsto (t : ℝ)).comp
        tendsto_snd
    refine hc.congr' ?_
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    rw [min_eq_right hz]
  -- The free homotopy traced by `w` below the height `0` is `F` reversed.
  have hG : F.symm = asymptoticLoopHomotopy hv hloop hb ht := by
    refine eq_asymptoticLoopHomotopy hv hloop hb ht fun r t hr ↦ ?_
    have hr' : ((unitInterval.symm r : unitInterval) : ℝ) ∈ Ioo 0 1 := by
      rw [unitInterval.coe_symm_eq]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [ContinuousMap.HomotopyWith.symm_apply, hF _ _ hr']
    simp only [hw_def, comp_apply, Prod.map_apply, id, unitInterval.coe_symm_eq, sub_sub_cancel]
    congr 2
    rw [show Real.log ((1 - (r : ℝ)) / r) = -Real.log (r / (1 - r)) by rw [← Real.log_inv, inv_div]]
    rw [← max_neg_neg, neg_zero]
  have key := RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy hφ hdφ
    hw hwp hx hxp hlimw hγ₁
    hγ₀ hv hloop hb ht h₁ h₀ (RawCap.transportAlong F D)
  rw [← hG, RawCap.transportAlong_symm_transportAlong] at key
  have hT := (key.comp tendsto_neg_atTop_atBot).neg
  rw [neg_sub] at hT
  refine hT.congr fun T ↦ ?_
  simp only [comp_apply, hw_def]
  rw [rectangleIntegral_comp_prodMap_neg_id φ (hu.mdifferentiable (by simp)), neg_neg, neg_zero,
    rectangleIntegral_symm_fst, neg_neg]

/-- **The area of a cap carried along an end that converges in local charts.** Let `u` be a smooth
map of the plane of period one in its second coordinate, into a compact manifold, and `x` a smooth
loop of period one, such that the loops of `u` converge to `x` in `C¹` in local charts as
`s → ∞`: for every `t₀` there is `ρ > 0` such that, with `e` the extended chart at `x t₀`,
eventually `u (s, t)` lies in the source of `e` for `t ∈ [t₀ - ρ, t₀ + ρ]`, and
`loopC1Dist e u x` tends to `0` uniformly there. Let `F` be the free homotopy of loops traced by
`u` along `[0, ∞)`, from its loop `γ₀` at height `0` to the loop `γ₁` of `x`, and let `φ` be a
closed `C¹` two-form. If both loops have smooth based caps, then for every raw cap `D` of `γ₀`
the integral of `φ` over `u` on `[0, T] × [0, 1]` converges as `T → ∞`, to the area of `D` minus
that of the cap carried along `F`.

This is Tau Ceti's `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`
with the convergence read in the charts at the points of `x` in place of one partial
diffeomorphism whose source contains the whole loop. -/
theorem RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I ∞ x) (hxp : Periodic x 1)
    (hconv : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    {y z : M} {γ₀ : Ω M y} {γ₁ : Ω M z} (hγ₁ : ∀ t : unitInterval, γ₁ t = x t)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    Tendsto (fun T ↦ rectangleIntegral φ u (0, 0) (T, 1)) atTop
      (𝓝 (RawCap.area φ h₀ D - RawCap.area φ h₁ (RawCap.transportAlong F D))) := by
  refine RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_tendsto_tangentBundle hφ
    hdφ hu hup hx hxp (fun t _ ↦ ?_) hγ₁ F hF h₀ h₁ D
  obtain ⟨ρ, hρ, hsrc, hc⟩ := hconv t
  exact (tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist hρ (hu.of_le (by simp))
    (hx.of_le (by simp)) hsrc hc).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end Area

namespace SphericalCapClass

open AlgebraicTopology HomotopyGroup
open scoped Topology.Homotopy

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not used, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The area of a cap class carried along an end that converges in local charts.** Under the
hypotheses of
`RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist`,
for every cap class `q` of the loop `γ₀` of `u` at height `0`, the integral of `σ` over `u` on
`[0, T] × [0, 1]` converges as `T → ∞`, to the area of `q` minus that of `q` carried along `F` to
the loop of `x`. -/
theorem tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {x : ℝ → M}
    (hx : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x) (hxp : Periodic x 1)
    (hconv : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x t₀)) u x) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    {y z : M} {γ₀ : Ω M y} {γ₁ : Ω M z} (hγ₁ : ∀ t : unitInterval, γ₁ t = x t)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M z 1 a) = sphereIntegralHom z hσ hdσ a)
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₀) :
    Tendsto (fun T ↦ rectangleIntegral σ u (0, 0) (T, 1)) atTop
      (𝓝 (area hσ hdσ hω₀ h₀ q - area hσ hdσ hω₁ h₁ (transportAlong F q))) := by
  induction q using induction_on with
  | h D =>
    rw [transportAlong_mk, area_mk, area_mk]
    exact RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist hσ hdσ hu hup
      hx hxp hconv hγ₁ F hF h₀ h₁ D

end SphericalCapClass

end TauCeti.Floer

end

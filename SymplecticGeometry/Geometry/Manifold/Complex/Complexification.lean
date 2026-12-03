/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall

/-!
# Holomorphic extension of a real analytic map into a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, seen as a real analytic manifold modelled on
`𝓘(ℝ, E)` with the same charts (Tau Ceti's `IsManifold.restrictScalars_of_ne_zero`), and let `ι`
be finite. A map `φ : (ι → ℝ) → M` that is `C^ω` extends holomorphically to a neighbourhood of the
real points in `ι → ℂ`, and such an extension is unique.

## Main results

* `ContMDiffAt.exists_complexification`: a map `(ι → ℝ) → M` that is `C^ω` at `x` agrees at the
  real points of a polydisc about `x` with a map holomorphic on that polydisc.
* `MDifferentiableOn.eqOn_of_forall_real`: two holomorphic maps into a Hausdorff `M` on an open
  convex set `C ⊆ ι → ℂ` that contains the real part of each of its points, and that agree at the
  real points of `C`, agree on `C`.
* `ContMDiffOn.exists_complexification`: a map that is `C^ω` on an open set `U ⊆ ι → ℝ` agrees at
  the points of `U` with a map holomorphic on an open set `W ⊆ ι → ℂ` whose real points are
  exactly those of `U`.

The first is proved in a chart, from Tau Ceti's `AnalyticAt.exists_complexification_pi` applied to
the coordinates in a real basis. The second follows the proof of Tau Ceti's
`TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt` (the identity theorem for functions
on an analytic manifold), here for maps into a manifold instead of out of it, with Tau Ceti's
`AnalyticAt.eventuallyEq_of_eventually_real` giving a point near which the maps agree. The third
glues the local extensions as the proof of Tau Ceti's `AnalyticOnNhd.exists_complexification`
does (its private gluing step `exists_complexification_of_local`, there for functions into a
normed space).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 5.40.
-/

public section

open Set Metric Filter
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A map from a finite-dimensional complex space into `M` that is holomorphic on an open set
`C`, read in a holomorphic chart of `M` whose source contains its value at `z ∈ C`, is analytic
at `z`. -/
theorem _root_.MDifferentiableOn.analyticAt_extChartAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : F → M} {C : Set F}
    (hΦ : MDifferentiableOn 𝓘(ℂ, F) 𝓘(ℂ, E) Φ C) (hC : IsOpen C) {z : F} (hz : z ∈ C)
    {p : M} (hp : Φ z ∈ (chartAt E p).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ, E) p ∘ Φ) z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hcont : ContinuousAt Φ z := (hΦ.mdifferentiableAt (hC.mem_nhds hz)).continuousAt
  set O := C ∩ Φ ⁻¹' (chartAt E p).source
  have hO : O ∈ 𝓝 z := inter_mem (hC.mem_nhds hz)
    (hcont.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds hp))
  refine DifferentiableOn.analyticAt_of_finiteDimensional (s := interior O) (fun w hw ↦ ?_)
    (interior_mem_nhds.2 hO)
  have hwO := interior_subset hw
  have hw' : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p ∘ Φ) w :=
    (mdifferentiableAt_extChartAt hwO.2).comp w
      (hΦ.mdifferentiableAt (hC.mem_nhds hwO.1))
  exact (mdifferentiableAt_iff_differentiableAt.1 hw').differentiableWithinAt

/-- **Local holomorphic extension of a real analytic map into a complex manifold.** A map
`φ : (ι → ℝ) → M` that is `C^ω` at `x`, for the real analytic structure of the complex manifold
`M`, agrees at the real points of a polydisc about `x` with a map `Φ : (ι → ℂ) → M` holomorphic on
that polydisc. -/
theorem _root_.ContMDiffAt.exists_complexification {φ : (ι → ℝ) → M} {x : ι → ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω φ x) :
    ∃ s > (0 : ℝ), ∃ Φ : (ι → ℂ) → M,
      MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ (ball (fun i ↦ (x i : ℂ)) s) ∧
        ∀ y ∈ ball x s, Φ (fun i ↦ (y i : ℂ)) = φ y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨hcont, hg⟩ := contMDiffAt_iff_target.1 hφ
  set e := extChartAt 𝓘(ℂ, E) (φ x)
  -- `φ` read in the chart at `φ x`, which is also the real chart there
  set g : (ι → ℝ) → E := e ∘ φ
  have hga : AnalyticAt ℝ g x := (contMDiffAt_iff_contDiffAt.1 hg).analyticAt
  -- its coordinates in a real basis of `E` complexify
  let b := Module.finBasis ℝ E
  obtain ⟨r, hr, F, hF, hFg, -⟩ :=
    (b.equivFunL.analyticAt (g x) |>.comp hga).exists_complexification_pi
  let G : (ι → ℂ) → E := fun z ↦ ∑ k, F z k • (b k : E)
  have hG : AnalyticOnNhd ℂ G (ball (fun i ↦ (x i : ℂ)) r) := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun k _ ↦
      ((analyticAt_pi_iff.1 (hF z hz)) k).smul analyticAt_const
  have hGg (y : ι → ℝ) (hy : y ∈ ball x r) : G (fun i ↦ (y i : ℂ)) = g y := by
    simp only [G, hFg y hy, Function.comp_apply, Complex.coe_smul]
    exact b.sum_equivFun (g y)
  have hx : (fun i ↦ (x i : ℂ)) ∈ ball (fun i ↦ (x i : ℂ)) r := mem_ball_self hr
  -- shrink the polydisc so that `G` maps it into the chart's target, and its real points into
  -- the chart's source
  have hGt : G ⁻¹' e.target ∈ 𝓝 fun i ↦ (x i : ℂ) :=
    (hG _ hx).continuousAt.preimage_mem_nhds (by
      rw [hGg x (mem_ball_self hr)]
      exact extChartAt_target_mem_nhds (φ x))
  have hφs : φ ⁻¹' (chartAt E (φ x)).source ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (chart_source_mem_nhds E (φ x))
  obtain ⟨s₁, hs₁, hs₁t⟩ := Metric.mem_nhds_iff.1 hGt
  obtain ⟨s₂, hs₂, hs₂s⟩ := Metric.mem_nhds_iff.1 hφs
  refine ⟨min r (min s₁ s₂), lt_min hr (lt_min hs₁ hs₂), e.symm ∘ G, ?_, fun y hy ↦ ?_⟩
  · have hsub : ball (fun i ↦ (x i : ℂ)) (min r (min s₁ s₂)) ⊆ ball (fun i ↦ (x i : ℂ)) r :=
      ball_subset_ball (min_le_left _ _)
    refine (mdifferentiableOn_extChartAt_symm (x := φ x)).comp
      (fun z hz ↦ ((hG z (hsub hz)).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt)
      fun z hz ↦ hs₁t (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  · have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
    have hys : φ y ∈ (chartAt E (φ x)).source :=
      hs₂s (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    simp only [Function.comp_apply, hGg y hyr, g]
    exact e.left_inv (by rwa [extChartAt_source])

variable [T2Space M]

/-- **Uniqueness of holomorphic extensions into a complex manifold.** Two maps into a Hausdorff
complex manifold `M` that are holomorphic on an open convex set `C ⊆ ι → ℂ`, which contains the
real part of each of its points, and that agree at the real points of `C`, agree on `C`. -/
theorem _root_.MDifferentiableOn.eqOn_of_forall_real {Φ Ψ : (ι → ℂ) → M} {C : Set (ι → ℂ)}
    (hΦ : MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ C)
    (hΨ : MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Ψ C) (hC : IsOpen C) (hCc : Convex ℝ C)
    (hre : ∀ z ∈ C, (fun i ↦ ((z i).re : ℂ)) ∈ C)
    (h : ∀ x : ι → ℝ, (fun i ↦ (x i : ℂ)) ∈ C → Φ (fun i ↦ (x i : ℂ)) = Ψ fun i ↦ (x i : ℂ)) :
    EqOn Φ Ψ C := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  rcases C.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hcΦ : ContinuousOn Φ C := hΦ.continuousOn
  have hcΨ : ContinuousOn Ψ C := hΨ.continuousOn
  -- near a point `z` of `C`, both maps read in the chart at `Φ z`, if `Ψ z = Φ z`
  have hchart {z : ι → ℂ} (hz : z ∈ C) (hzz : Φ z = Ψ z) :
      AnalyticAt ℂ (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Φ) z ∧
        AnalyticAt ℂ (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Ψ) z ∧
          ∀ᶠ w in 𝓝 z, Φ w ∈ (chartAt E (Φ z)).source ∧ Ψ w ∈ (chartAt E (Φ z)).source := by
    have hsrc := chart_source_mem_nhds E (Φ z)
    refine ⟨hΦ.analyticAt_extChartAt_comp hC hz (mem_chart_source E _),
      hΨ.analyticAt_extChartAt_comp hC hz (hzz ▸ mem_chart_source E _),
      Filter.Eventually.and
        ((hcΦ.continuousAt (hC.mem_nhds hz)).preimage_mem_nhds hsrc :
          ∀ᶠ w in 𝓝 z, Φ w ∈ (chartAt E (Φ z)).source)
        ((hcΨ.continuousAt (hC.mem_nhds hz)).preimage_mem_nhds (hzz ▸ hsrc))⟩
  -- two maps that agree near `z` after the chart at their common value agree near `z`
  have hback {z : ι → ℂ} (hs : ∀ᶠ w in 𝓝 z,
      Φ w ∈ (chartAt E (Φ z)).source ∧ Ψ w ∈ (chartAt E (Φ z)).source)
      (heq : extChartAt 𝓘(ℂ, E) (Φ z) ∘ Φ =ᶠ[𝓝 z] extChartAt 𝓘(ℂ, E) (Φ z) ∘ Ψ) :
      Φ =ᶠ[𝓝 z] Ψ := by
    filter_upwards [hs, heq] with w hw hwe
    exact (extChartAt 𝓘(ℂ, E) (Φ z)).injOn (by rw [extChartAt_source]; exact hw.1)
      (by rw [extChartAt_source]; exact hw.2) hwe
  set S := {z | ∀ᶠ y in 𝓝 z, Φ y = Ψ y}
  -- `S` meets `C`, at the real part of `z₀`
  have hS : (C ∩ S).Nonempty := by
    set a : ι → ℝ := fun i ↦ (z₀ i).re
    have ha : (fun i ↦ (a i : ℂ)) ∈ C := hre z₀ hz₀
    obtain ⟨hFa, hGa, hs⟩ := hchart ha (h a ha)
    refine ⟨_, ha, hback hs (hFa.eventuallyEq_of_eventually_real hGa ?_)⟩
    have hcont : Continuous fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ) :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hC.mem_nhds ha)] with y hy
    simp only [Function.comp_apply, h y hy]
  -- `S` contains its limit points in `C`, by the identity theorem in a chart
  have hcl : closure S ∩ C ⊆ S := by
    rintro z ⟨hzS, hz⟩
    have hzz : Φ z = Ψ z := by
      have hcl' : z ∈ closure {w | Φ w = Ψ w} :=
        closure_mono (fun _ hw ↦ Filter.Eventually.self_of_nhds hw) hzS
      by_contra hne
      obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := t2_separation hne
      have hO : Φ ⁻¹' U ∩ Ψ ⁻¹' V ∈ 𝓝 z :=
        inter_mem ((hcΦ.continuousAt (hC.mem_nhds hz)).preimage_mem_nhds (hU.mem_nhds hzU))
          ((hcΨ.continuousAt (hC.mem_nhds hz)).preimage_mem_nhds (hV.mem_nhds hzV))
      obtain ⟨w, hw, hwe⟩ := mem_closure_iff_nhds.1 hcl' _ hO
      exact hUV.le_bot ⟨hw.1, (show Φ w = Ψ w from hwe) ▸ hw.2⟩
    obtain ⟨hFa, hGa, hs⟩ := hchart hz hzz
    -- a ball about `z` on which both readings are analytic
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1
      (hFa.eventually_analyticAt.and (hGa.eventually_analyticAt.and hs))
    obtain ⟨w, hwz, hwS⟩ := mem_closure_iff_nhds.1 hzS _ (ball_mem_nhds z hε)
    have hagree : EqOn (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Φ) (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Ψ)
        (ball z ε) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun v hv ↦ (hεb hv).1)
        (fun v hv ↦ (hεb hv).2.1) (convex_ball z ε).isPreconnected hwz
        (by
          filter_upwards [show Φ =ᶠ[𝓝 w] Ψ from hwS] with v hv
          simp only [Function.comp_apply, hv])
    exact hback hs (eventually_of_mem (ball_mem_nhds z hε) hagree)
  intro z hz
  exact (hCc.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds hS
    hcl hz).self_of_nhds

/-- **Holomorphic extension of a real analytic map into a complex manifold.** A map
`φ : (ι → ℝ) → M` into a Hausdorff complex manifold that is `C^ω` on an open set `U`, for the real
analytic structure of `M`, agrees at the points of `U` with a map `Φ : (ι → ℂ) → M` that is
holomorphic on an open set `W ⊆ ι → ℂ` whose real points are exactly those of `U`. -/
theorem _root_.ContMDiffOn.exists_complexification {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)}
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω φ U) (hU : IsOpen U) :
    ∃ W : Set (ι → ℂ), IsOpen W ∧ (∀ x : ι → ℝ, (fun i ↦ (x i : ℂ)) ∈ W ↔ x ∈ U) ∧
      ∃ Φ : (ι → ℂ) → M, MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ W ∧
        ∀ x ∈ U, Φ (fun i ↦ (x i : ℂ)) = φ x := by
  classical
  have : Nonempty M := ⟨φ 0⟩
  -- local extensions on polydiscs about the points of `U`, whose real points lie in `U`
  have hloc (x : U) : ∃ r > (0 : ℝ), ball (x : ι → ℝ) r ⊆ U ∧ ∃ Φ : (ι → ℂ) → M,
      MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ (ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) r) ∧
        ∀ y ∈ ball (x : ι → ℝ) r, Φ (fun i ↦ (y i : ℂ)) = φ y := by
    obtain ⟨r, hr, Φ, hΦ, hΦφ⟩ :=
      (hφ.contMDiffAt (hU.mem_nhds x.property)).exists_complexification
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x x.property
    exact ⟨min r ε, lt_min hr hε, (ball_subset_ball (min_le_right _ _)).trans hεU, Φ,
      hΦ.mono (ball_subset_ball (min_le_left _ _)),
      fun y hy ↦ hΦφ y (ball_subset_ball (min_le_left _ _) hy)⟩
  choose r hr hrU Φ hΦ hΦφ using hloc
  -- two local extensions agree on the intersection of their polydiscs
  have hagree (x y : U) : EqOn (Φ x) (Φ y)
      (ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x) ∩ ball (fun i ↦ ((y : ι → ℝ) i : ℂ)) (r y)) := by
    refine (hΦ x).mono inter_subset_left |>.eqOn_of_forall_real
      ((hΦ y).mono inter_subset_right) (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _))
      (fun z hz ↦ ⟨Complex.pi_ofReal_re_mem_ball hz.1, Complex.pi_ofReal_re_mem_ball hz.2⟩)
      fun v hv ↦ ?_
    have hvx := Complex.pi_re_mem_ball hv.1
    have hvy := Complex.pi_re_mem_ball hv.2
    simp only [Complex.ofReal_re] at hvx hvy
    rw [hΦφ x v hvx, hΦφ y v hvy]
  set W := ⋃ x : U, ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x)
  -- the glued extension, using any polydisc containing the point
  let G : (ι → ℂ) → M := fun z ↦
    if h : z ∈ W then Φ (mem_iUnion.1 h).choose z else Classical.arbitrary M
  have hG (x : U) {z : ι → ℂ} (hz : z ∈ ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x)) :
      G z = Φ x z := by
    have h : z ∈ W := mem_iUnion.2 ⟨x, hz⟩
    simp only [G, h, ↓reduceDIte]
    exact hagree _ _ ⟨(mem_iUnion.1 h).choose_spec, hz⟩
  refine ⟨W, isOpen_iUnion fun _ ↦ isOpen_ball,
    fun _ ↦ Complex.pi_ofReal_mem_iUnion_ball_iff hr hrU, G, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact ((hΦ x z hx).mdifferentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun z' hz' ↦ hG x hz')
      |>.mdifferentiableWithinAt
  · rw [hG ⟨x, hx⟩ (mem_ball_self (hr _)), hΦφ ⟨x, hx⟩ x (mem_ball_self (hr _))]

end SymplecticGeometry

end

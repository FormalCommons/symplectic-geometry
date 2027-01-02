/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.HolomorphicTwoJet
public import SymplecticGeometry.Geometry.Manifold.Complex.Transversality.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviMetricChart
import SymplecticGeometry.Analysis.InnerProductSpace.UnitaryFrame
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic charts for quantitative transversality

This file collects the local coordinates that Giroux–Pardon use at the points of a compact set of
a Stein manifold. It starts with the one-chart form of their Lemma 2.6: near a point where the
Levi form of a real function is the identity, the function minus the squared norm is, to second
order, the real part of the holomorphic polynomial `SymplecticGeometry.holomorphicTwoJet`, whose
real part is the constant, linear and `(2,0) + (0,2)` part of the second-order Taylor polynomial.
The estimate comes from `SymplecticGeometry.isLittleO_re_holomorphicTwoJet_sub`; its form with
one radius for all points of a compact set is
`SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le`.

## Main results

* `SymplecticGeometry.exists_holomorphic_re_sub_le`: if the Levi form of a function `φ` of class
  `C²` at `0` is the identity at `0`, then for every `ε > 0` there is a ball about `0` on which
  `|Re u z - (φ z - ‖z‖²)| ≤ ε ‖z‖²`, for the holomorphic polynomial `u = holomorphicTwoJet φ 0`.
* `SymplecticGeometry.exists_normalized_chart_family`: the normalized holomorphic charts at the
  points of a compact set described below, with the functions `u` of Lemma 2.6.
* `SymplecticGeometry.IsSteinFunction.exists_chart_family`: the same for a Stein function.

Giroux and Pardon state their lemma for a smooth strictly plurisubharmonic germ `φ` on `ℂⁿ`,
with `½ d_φ(z, 0)²` in the place of `‖z‖²`, where `d_φ` is the distance of the Kähler metric of
`φ`, and find `u` by the same reduction to the degree-two Taylor polynomial. Here the
coordinates are normalized instead, so that the Levi form of `φ` at `0` is the identity on the
diagonal, and the Euclidean norm replaces `d_φ`; the space is any complex normed space, and
only the `C²` regularity of `φ` at `0` is used.

The second part gives the coordinates themselves, with constants uniform over a compact set. Let
`φ` be a smooth real function on a complex manifold `M` of complex dimension `n = card τ + 1`,
strictly plurisubharmonic everywhere, with `0` a regular value, and let `g_φ` be its metric
`SymplecticGeometry.leviMetric φ`. For a compact `K ⊆ M`,
`SymplecticGeometry.exists_normalized_chart_family` gives a radius `r₁ > 0`, a constant `C` and
for each `p ∈ K` a holomorphic chart `ψ` on the ball of radius `r₁` in
`EuclideanSpace ℂ (Option τ)`, with `ψ 0 = p`, such that:

* the pull-back of `g_φ` by `ψ` is the Euclidean metric `Re ⟪v, w⟫` up to `C ‖z‖ ‖v‖ ‖w‖`;
* if `φ p = 0`, then `φ ∘ ψ` is `a * Re (z none)` up to `C ‖z‖²`, where `a > 0` is the
  `g_φ`-norm of `dφ_p`, and the differential of `ψ` at `0` maps the complex hyperplane
  `{v | v none = 0}` onto the complex tangencies `SymplecticGeometry.levelTangency E φ p`;
* some `u : M → ℂ`, holomorphic on the image of `ψ`, satisfies
  `φ - 3/8 ‖z‖² ≤ Re u ≤ φ - 1/8 ‖z‖²` there, read in `ψ`.

Each chart is one of finitely many fixed holomorphic charts covering `K`, read through a
complex-affine map `z ↦ z₀ + A z`
(`PartialDiffeomorph.exists_eq_extChartAt_symm_affine`). Here `A` is a unitary
frame of `g_φ` at `p` read in the fixed chart (`ContinuousLinearMap.exists_unitaryFrame`),
adapted to `dφ_p` when `φ p = 0` (`ContinuousLinearMap.exists_unitaryFrame_adapted`). The bounds
on the metric and on `φ` in the fixed charts, uniform over `K`, come from
`IsCompact.exists_finset_bounds_leviMetricInChart`, and its lower bound on the metric bounds the
norm of `A`. The function `u` is `holomorphicTwoJet` of `φ` read in the fixed chart, at the
coordinate of `p`: since `A` is unitary for `g_φ = 4 Re L`, the Levi form `L` of `φ` in the fixed
chart is `‖z‖² / 4` on `A z`, and a radius uniform over each compact piece of `K`
(`IsCompact.exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le`, from
`SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le`) bounds the error by
`‖z‖² / 8`. These are the coordinates in which Giroux and Pardon work from the start of their
§3. They ask for `ψ^* g = g_{ℂⁿ} + O(|z|)` for their metric, which is half of `g_φ`; the charts
here are normalized for `g_φ` itself, and their first-order data at points of the level are
made explicit. Their Lemma 2.6 bounds `Re u` by `3/4` and `1/4` of the squared distance of
their metric, which is `‖z‖² / 2` to second order in these charts; the constants `3/8` and
`1/8` are these.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Lemma 2.6 and the start of §3.
-/

public section

open Set Metric TauCeti

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The one-chart form of Giroux–Pardon's Lemma 2.6.** Let `φ` be a real function of class
`C²` at `0` of a complex normed space whose Levi form at `0` is the identity on the diagonal.
Then for every `ε > 0` there is `r > 0` such that the real part of the holomorphic part
`holomorphicTwoJet φ 0` of the 2-jet of `φ` at `0` satisfies
`|Re u z - (φ z - ‖z‖²)| ≤ ε ‖z‖²` on the ball of radius `r` about `0`.

Giroux and Pardon take a smooth strictly plurisubharmonic germ on `ℂⁿ` and bound the error by
the distance `d_φ` of its Kähler metric, with `½ d_φ(z, 0)²` in the place of `‖z‖²`; here the
Levi form at `0` is normalized to the identity, the Euclidean norm replaces `d_φ`, and only the
`C²` regularity of `φ` at `0` is assumed. -/
theorem exists_holomorphic_re_sub_le {φ : V → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hL : ∀ v, (leviForm φ 0 v v).re = ‖v‖ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ ball (0 : V) r,
      |(holomorphicTwoJet φ 0 z).re - (φ z - ‖z‖ ^ 2)| ≤ ε * ‖z‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((isLittleO_re_holomorphicTwoJet_sub hφ).def hε)
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hz' := h z hz
  simp only [sub_zero, hL, Real.norm_eq_abs, abs_pow, abs_norm] at hz'
  exact hz'

/-! ### Normalized holomorphic charts at the points of a compact set -/

section NormalizedCharts

open Module
open scoped Manifold ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
/-- **A uniform radius for the holomorphic 2-jets of a function read in a chart.** Let `φ` be a
smooth real function on `M` and `K` a compact subset of the source of the holomorphic chart
`e = extChartAt 𝓘(ℂ, E) x₀`, and write `f = φ ∘ e.symm`. For every `ε > 0` there is `r > 0`
such that for `x ∈ K` and `‖w - e x‖ ≤ r`, the real part of `holomorphicTwoJet f (e x) w`
differs from `φ (e.symm w)` minus the Levi form of `f` at `e x` on `w - e x` by at most
`ε ‖w - e x‖²`. -/
theorem _root_.IsCompact.exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x₀ : M} {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt E x₀).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ w, ‖w - extChartAt 𝓘(ℂ, E) x₀ x‖ ≤ r →
      |(holomorphicTwoJet (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x) w).re -
        (φ ((extChartAt 𝓘(ℂ, E) x₀).symm w) -
          (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x)
            (w - extChartAt 𝓘(ℂ, E) x₀ x) (w - extChartAt 𝓘(ℂ, E) x₀ x)).re)| ≤
        ε * ‖w - extChartAt 𝓘(ℂ, E) x₀ x‖ ^ 2 := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hsrc : K ⊆ (extChartAt 𝓘(ℂ, E) x₀).source := by
    rw [extChartAt_source]; exact hKs
  have hf : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀).target := by
    rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
    exact contMDiffOn_iff_contDiffOn.1 <|
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  obtain ⟨r, hr, h⟩ := exists_pos_forall_abs_re_holomorphicTwoJet_sub_le
    (hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsrc))
    (f := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hf.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        ((extChartAt 𝓘(ℂ, E) x₀).map_source (hsrc hx)))).of_le (by simp)) hε
  exact ⟨r, hr, fun x hx w hw ↦ h _ ⟨x, hx, rfl⟩ w hw⟩

variable [T2Space M]

/-- **Normalized holomorphic charts at the points of a compact set.** Let `φ` be a smooth real
function on a complex manifold `M` of complex dimension `Fintype.card τ + 1`, strictly
plurisubharmonic at every point, with `0` a regular value, and let `K ⊆ M` be compact. There are
`r₁ > 0` and `C` such that every `p ∈ K` has a smooth partial diffeomorphism
`ψ : EuclideanSpace ℂ (Option τ) → M` with source the ball of radius `r₁` about `0`, holomorphic
there, with `ψ 0 = p`, such that:

* some `u : M → ℂ`, holomorphic on the image of the ball under `ψ`, satisfies
  `φ (ψ z) - 3/8 ‖z‖² ≤ Re u (ψ z) ≤ φ (ψ z) - 1/8 ‖z‖²` for `z` in the ball;
* for `z` in the ball, the metric `g_φ = leviMetric φ` at `ψ z` on the images of `v` and `w`
  under the real differential of `ψ` at `z` differs from `Re ⟪v, w⟫` by at most
  `C ‖z‖ ‖v‖ ‖w‖`;
* if `φ p = 0`, let `a > 0` be the `g_φ`-norm of `dφ_p`, the largest value of `dφ_p` on
  `{v | g_φ(v, v) ≤ 1}`. Then `|φ (ψ z) - a * Re (z none)| ≤ C ‖z‖²` on the ball, and the real
  differential of `ψ` at `0` maps `{v | v none = 0}` onto `levelTangency E φ p`.

These are the coordinates of Giroux–Pardon at the start of their §3, for the metric `g_φ`, which
is twice theirs, and `u` is the function of their Lemma 2.6 at `p`. It is the holomorphic part
`holomorphicTwoJet` of the 2-jet of `φ` at `p`, read in a fixed chart of a finite family; the
radius of `SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le` in each chart
of the family makes `r₁` uniform. -/
theorem exists_normalized_chart_family {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) (h0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0)
    {τ : Type*} [Fintype τ]
    (hE : finrank ℂ E = Fintype.card τ + 1) {K : Set M} (hK : IsCompact K) :
    ∃ r₁ > 0, ∃ C, ∀ p ∈ K, ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Option τ)) M ∞,
      ψ.source = ball 0 r₁ ∧ ψ 0 = p ∧
      ContMDiffOn 𝓘(ℂ, EuclideanSpace ℂ (Option τ)) 𝓘(ℂ, E) ∞ ψ (ball 0 r₁) ∧
      (∃ u : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) u (ψ '' ball 0 r₁) ∧
        ∀ z ∈ ball 0 r₁, φ (ψ z) - 3 / 8 * ‖z‖ ^ 2 ≤ (u (ψ z)).re ∧
          (u (ψ z)).re ≤ φ (ψ z) - 1 / 8 * ‖z‖ ^ 2) ∧
      (∀ z ∈ ball 0 r₁, ∀ v w : EuclideanSpace ℂ (Option τ),
        |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
          C * ‖z‖ * ‖v‖ * ‖w‖) ∧
      (φ p = 0 → ∃ a > 0,
        IsGreatest (mvfderiv 𝓘(ℝ, E) φ p '' {v | leviMetric φ p v v ≤ 1}) a ∧
        (∀ z ∈ ball 0 r₁, |φ (ψ z) - a * (z none).re| ≤ C * ‖z‖ ^ 2) ∧
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 ''
          {v : EuclideanSpace ℂ (Option τ) | v none = 0} = (levelTangency E φ p : Set E)) := by
  classical
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  obtain ⟨s, Ks, hKc, -, hKs, hKU, r, hr, c, hc, C, -, L, hb⟩ :=
    hK.exists_finset_bounds_leviMetricInChart hφ
  -- In each chart of the family, one radius `ρ i` bounds the error of the holomorphic 2-jets of
  -- `φ` at all points of `Ks i` by `c / 8` times the squared distance.
  choose! ρ hρ hρb using fun i (_ : i ∈ s) ↦
    (hKc i).exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le φ (hKs i)
      (ε := c / 8) (by positivity)
  obtain ⟨ρ₀, hρ₀s, hρ₀⟩ : ∃ ρ₀, (∀ i ∈ s, ρ₀ ≤ ρ i) ∧ 0 < ρ₀ :=
    (((Filter.eventually_all_finset s).2 fun i hi ↦ eventually_le_nhds (hρ i hi)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
  set k := (√c)⁻¹ with hk_def
  set L' := max L 0
  refine ⟨√c * min r ρ₀, by positivity, L' * k ^ 3 + L' * k ^ 2, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s, p ∈ Ks i := by simpa [hKU] using hp
  obtain ⟨hU, hz, hD, hG₀⟩ := hb i hi p hpi
  set e := extChartAt 𝓘(ℂ, E) i with he
  set z₀ := e p with hz₀
  set G := leviMetricInChart φ i
  set ℓ := fderiv ℝ (φ ∘ e.symm) z₀
  have hpe : p ∈ e.source := by rw [he, extChartAt_source]; exact hKs i hpi
  have hz₀t : z₀ ∈ e.target := e.map_source hpe
  have hep : e.symm z₀ = p := e.left_inv hpe
  -- The properties of the form `G z₀` that a unitary frame needs.
  have hsymm : ∀ u v, G z₀ u v = G z₀ v u := leviMetricInChart_comm φ hz₀t
  have hI : ∀ u v, G z₀ (Complex.I • u) (Complex.I • v) = G z₀ u v :=
    leviMetricInChart_I_smul_I_smul φ i z₀
  have hlow : ∀ v, c * ‖v‖ ^ 2 ≤ G z₀ v v := fun v ↦ ((hz z₀ (mem_closedBall_self hr.le)).1 v).1
  have hpos : ∀ v, v ≠ 0 → 0 < G z₀ v v := fun v hv ↦
    (by positivity : 0 < c * ‖v‖ ^ 2).trans_le (hlow v)
  -- The real differential `De` of the inverse chart at `z₀` is the complex-linear isomorphism
  -- `Dec`, the complex differential. The tangent spaces of `E` are `E` by definition; both are
  -- typed as maps of `E`, so that they compose with `A` and apply to vectors of `E`.
  set De := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z₀
  obtain ⟨Dec, hDec⟩ : ∃ Dec : E ≃L[ℂ] E,
      (Dec : E →L[ℂ] E) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z₀ :=
    isInvertible_mfderiv_extChartAt_symm (I := 𝓘(ℂ, E)) hz₀t
  have hDeDec (v : E) : De v = Dec v := by
    rw [(mdifferentiableAt_extChartAt_symm hz₀t).mfderiv_modelWithCornersSelf_restrictScalars_apply
      ℝ, ← hDec]
    -- The two sides differ only in the coercion of `Dec` through the tangent spaces.
    rfl
  have hDe : De.IsInvertible := ⟨Dec.restrictScalars ℝ, ContinuousLinearMap.ext fun v ↦
    (hDeDec v).symm⟩
  have hφp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (e.symm z₀) :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hchain : ∀ u, mvfderiv 𝓘(ℝ, E) φ p (De u) = ℓ u := fun u ↦ by
    have h := mvfderiv_comp_apply z₀ hφp (mdifferentiableAt_of_isInvertible_mfderiv hDe) u
    rw [hep, mvfderiv_eq_fderiv] at h
    exact h.symm
  -- The unitary frame, adapted to `ℓ` at points of the level.
  obtain ⟨A, hA, hAℓ⟩ : ∃ A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E,
      (∀ v w, G z₀ (A v) (A w) = (⟪v, w⟫_ℂ).re) ∧
      (φ p = 0 → ∃ a > 0, IsGreatest (ℓ '' {v | G z₀ v v ≤ 1}) a ∧
        ∀ v, ℓ (A v) = a * (v none).re) := by
    by_cases hp0 : φ p = 0
    · have hℓ0 : ℓ ≠ 0 := fun h ↦
          isRegularPoint_iff_mvfderiv_ne_zero.1 (h0.isRegularPoint hp0) <| by
        rw [← hep, ← mvfderiv_comp_eq_zero_iff_of_isInvertible hφp hDe, mvfderiv_eq_fderiv]
        exact h
      obtain ⟨A, a, ha, hgr, hA, hAℓ⟩ :=
        ContinuousLinearMap.exists_unitaryFrame_adapted hE hsymm hI hpos hℓ0
      exact ⟨A, hA, fun _ ↦ ⟨a, ha, hgr, hAℓ⟩⟩
    · obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_unitaryFrame (τ := τ) hE hsymm hI hpos
      exact ⟨A, hA, fun h ↦ absurd h hp0⟩
  have hAn : ‖(A : EuclideanSpace ℂ (Option τ) →L[ℂ] E)‖ ≤ k :=
    ContinuousLinearMap.opNorm_le_of_re_inner (fun v ↦ hA v v) hc hlow
  have hAv (v : EuclideanSpace ℂ (Option τ)) : ‖A v‖ ≤ k * ‖v‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ hAn v
  have hAz : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) (√c * min r ρ₀),
      ‖A z‖ ≤ min r ρ₀ := fun z hz' ↦ by
    refine (hAv z).trans ?_
    rw [mem_ball_zero_iff] at hz'
    rw [hk_def, inv_mul_le_iff₀ (by positivity)]
    exact hz'.le
  have hball : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) (√c * min r ρ₀),
      A z + z₀ ∈ closedBall z₀ r := fun z hz' ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (hAz z hz').trans (min_le_left _ _)
  obtain ⟨ψ, hψs, hψ, hψh, hψd⟩ := PartialDiffeomorph.exists_eq_extChartAt_symm_affine i A z₀
    isOpen_ball fun z hz' ↦ hU (hball z hz')
  have hL' : L ≤ L' := le_max_left _ _
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have h0b : (0 : EuclideanSpace ℂ (Option τ)) ∈ ball 0 (√c * min r ρ₀) :=
    mem_ball_self (by positivity)
  have hψ0 (v : EuclideanSpace ℂ (Option τ)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 v = De (A v) := by
    rw [hψd 0 h0b v, map_zero, zero_add]
  refine ⟨ψ, hψs, by rw [hψ, map_zero, zero_add, hep], hψh, ?_, fun z hz' v w ↦ ?_, fun hp0 ↦ ?_⟩
  · -- The holomorphic 2-jet of `φ` read in the chart at `i`, at `z₀`, read back on `M`.
    have hψe : ψ '' ball 0 (√c * min r ρ₀) ⊆ e.source := by
      rintro _ ⟨z, hz', rfl⟩
      rw [hψ z]
      exact e.map_target (hU (hball z hz'))
    refine ⟨fun q ↦ holomorphicTwoJet (φ ∘ e.symm) z₀ (e q),
      (differentiable_holomorphicTwoJet _ _).mdifferentiable.comp_mdifferentiableOn
        ((mdifferentiableOn_extChartAt (I := 𝓘(ℂ, E))).mono ?_), fun z hz' ↦ ?_⟩
    · rw [← extChartAt_source (I := 𝓘(ℂ, E))]
      exact hψe
    have hAz' := hAz z hz'
    have hb := hρb i hi p hpi (A z + z₀) (by
      rw [add_sub_cancel_right]; exact hAz'.trans ((min_le_right _ _).trans (hρ₀s i hi)))
    have hL : (leviForm (φ ∘ e.symm) z₀ (A z) (A z)).re = ‖z‖ ^ 2 / 4 := by
      have h := hA z z
      have hn : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
      rw [leviMetricInChart_apply, hn, ← he] at h
      linarith
    rw [← he, ← hz₀] at hb
    simp only [add_sub_cancel_right, hL] at hb
    rw [hψ z, ← he]
    dsimp only
    rw [e.right_inv (hU (hball z hz'))]
    have hAz2 : c / 8 * ‖A z‖ ^ 2 ≤ 1 / 8 * ‖z‖ ^ 2 := by
      have h1 : ‖A z‖ ^ 2 ≤ (k * ‖z‖) ^ 2 := by gcongr; exact hAv z
      have h2 : c * k ^ 2 = 1 := by
        rw [hk_def, inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']
      nlinarith
    constructor <;> linarith [abs_le.1 hb]
  · -- The metric read in `ψ`.
    have hzt := hU (hball z hz')
    rw [hψd z hz' v, hψd z hz' w, hψ z, leviMetric_mfderiv_extChartAt_symm φ hzt, ← hA v w,
      show ∀ B B' : E →L[ℝ] E →L[ℝ] ℝ, ∀ x y, B x y - B' x y = (B - B') x y by simp]
    have hGl := (hz _ (hball z hz')).2.1
    rw [add_sub_cancel_right] at hGl
    calc |(G (A z + z₀) - G z₀) (A v) (A w)|
        ≤ ‖G (A z + z₀) - G z₀‖ * ‖A v‖ * ‖A w‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (L' * (k * ‖z‖)) * (k * ‖v‖) * (k * ‖w‖) := by
          gcongr
          · exact hGl.trans (mul_le_mul hL' (hAv z) (norm_nonneg _) hL'0)
          · exact hAv v
          · exact hAv w
      _ = L' * k ^ 3 * ‖z‖ * ‖v‖ * ‖w‖ := by ring
      _ ≤ (L' * k ^ 3 + L' * k ^ 2) * ‖z‖ * ‖v‖ * ‖w‖ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  obtain ⟨a, ha, hgr, hAℓ⟩ := hAℓ hp0
  -- The differential of `ψ` at `0` is the complex-linear isomorphism `A.trans Dec`.
  have hDc (v : EuclideanSpace ℂ (Option τ)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 v = A.trans Dec v := by
    rw [hψ0, hDeDec]
    exact (A.trans_apply Dec v).symm
  have hdφ (v : EuclideanSpace ℂ (Option τ)) :
      mvfderiv 𝓘(ℝ, E) φ p (A.trans Dec v) = a * (v none).re := by
    rw [ContinuousLinearEquiv.trans_apply, ← hDeDec]
    exact (hchain _).trans (hAℓ v)
  refine ⟨a, ha, ?_, fun z hz' ↦ ?_, ?_⟩
  · -- The `g_φ`-norm of `dφ_p` is the one of `ℓ` for `G z₀`.
    convert hgr using 1
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u, De u = w := ⟨Dec.symm w, (hDeDec _).trans (Dec.apply_symm_apply w)⟩
      exact ⟨u, (hG₀ u u).symm.le.trans hw, (hchain u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨De u, (hG₀ u u).le.trans hu, hchain u⟩
  · -- `φ` read in `ψ`.
    have hrem := (hz _ (hball z hz')).2.2
    rw [add_sub_cancel_right, hAℓ, hp0, sub_zero] at hrem
    rw [hψ z]
    refine hrem.trans ?_
    calc L * ‖A z‖ ^ 2 ≤ L' * (k * ‖z‖) ^ 2 := by
          gcongr
          exact hAv z
      _ = L' * k ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ (L' * k ^ 3 + L' * k ^ 2) * ‖z‖ ^ 2 := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  · -- The differential of `ψ` at `0` maps the hyperplane `{v none = 0}` onto the complex
    -- tangencies.
    have h : A.trans Dec '' {v | v none = 0} = (levelTangency E φ p : Set E) :=
      (ContinuousLinearEquiv.image_setOf_apply_none_eq_zero (A := A.trans Dec) ha.ne' hdφ).trans
        (Set.ext fun w ↦ mem_levelTangency_iff.symm)
    rw [← h]
    exact Set.image_congr fun v _ ↦ hDc v


/-- **Giroux–Pardon's coordinates at the points of a compact set of a Stein manifold.** Let `φ` be
a Stein function on a complex manifold `M` of complex dimension `Fintype.card τ + 1`, with `0` a
regular value, and let `K ⊆ M` be compact. There are `r₁ > 0` and `C` such that every `p ∈ K`
has a holomorphic chart `ψ` from the ball of radius `r₁` in `EuclideanSpace ℂ (Option τ)` to `M`
with `ψ 0 = p`, and a function `u : M → ℂ` holomorphic on `ψ '' ball 0 r₁`, such that
`φ - 3/8 ‖z‖² ≤ Re u ≤ φ - 1/8 ‖z‖²` there, read in `ψ`; the pull-back of `g_φ = leviMetric φ`
by `ψ` is `Re ⟪v, w⟫` up to `C ‖z‖ ‖v‖ ‖w‖`; and if `φ p = 0`, then `φ ∘ ψ` is
`a * Re (z none)` up to `C ‖z‖²`, with `a > 0` the `g_φ`-norm of `dφ_p`, and the differential of
`ψ` at `0` maps `{v | v none = 0}` onto `levelTangency E φ p`. This is
`SymplecticGeometry.exists_normalized_chart_family`, since a Stein function is strictly
plurisubharmonic.

Giroux and Pardon have `3/4` and `1/4` of the squared distance of their metric, which is half of
`g_φ`; in these coordinates that squared distance is `‖z‖² / 2` to second order. -/
theorem IsSteinFunction.exists_chart_family {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : IsSteinFunction E φ)
    (h0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {τ : Type*} [Fintype τ]
    (hE : finrank ℂ E = Fintype.card τ + 1) {K : Set M} (hK : IsCompact K) :
    ∃ r₁ > 0, ∃ C, ∀ p ∈ K, ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Option τ)) M ∞,
      ψ.source = ball 0 r₁ ∧ ψ 0 = p ∧
      ContMDiffOn 𝓘(ℂ, EuclideanSpace ℂ (Option τ)) 𝓘(ℂ, E) ∞ ψ (ball 0 r₁) ∧
      (∃ u : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) u (ψ '' ball 0 r₁) ∧
        ∀ z ∈ ball 0 r₁, φ (ψ z) - 3 / 8 * ‖z‖ ^ 2 ≤ (u (ψ z)).re ∧
          (u (ψ z)).re ≤ φ (ψ z) - 1 / 8 * ‖z‖ ^ 2) ∧
      (∀ z ∈ ball 0 r₁, ∀ v w : EuclideanSpace ℂ (Option τ),
        |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
          C * ‖z‖ * ‖v‖ * ‖w‖) ∧
      (φ p = 0 → ∃ a > 0,
        IsGreatest (mvfderiv 𝓘(ℝ, E) φ p '' {v | leviMetric φ p v v ≤ 1}) a ∧
        (∀ z ∈ ball 0 r₁, |φ (ψ z) - a * (z none).re| ≤ C * ‖z‖ ^ 2) ∧
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 ''
          {v : EuclideanSpace ℂ (Option τ) | v none = 0} = (levelTangency E φ p : Set E)) :=
  exists_normalized_chart_family hφ.isStrictlyPlurisubharmonic h0 hE hK
end NormalizedCharts

end SymplecticGeometry

end

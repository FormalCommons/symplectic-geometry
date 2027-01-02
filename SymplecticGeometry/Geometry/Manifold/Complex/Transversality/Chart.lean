/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.HolomorphicTwoJet
public import SymplecticGeometry.Geometry.Manifold.Complex.Transversality.Basic
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Distance
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviMetricChart
import SymplecticGeometry.Analysis.InnerProductSpace.UnitaryFrame
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Data.Fintype.Lattice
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
* `SymplecticGeometry.IsSteinFunction.exists_chart_family_riemannianEDist`: these charts on one
  ball of radius `r > 0`, on which the Riemannian distance of `g_φ` compares with the Euclidean
  norm, as the last part below says.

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
made explicit. The constants `3/8` and `1/8` are a normalization: their Lemma 2.6 with
`ε = 1/4` puts `Re u` between `φ - 3/4 d²` and `φ - 1/4 d²`, for the distance `d` to `p`
of their metric, and `d²` is `‖z‖² / 2` to second order in these charts. The bounds here are
in `‖z‖²` itself, not in `d²`, and for this one `ε` only; the form for every `ε > 0` is the
one-chart `SymplecticGeometry.exists_holomorphic_re_sub_le`.

The last part lets `M` carry, as a real manifold, a Riemannian metric whose inner product is
`g_φ`, and compares its distance with the Euclidean norm in these charts. Where
`C ‖z‖ ≤ 1 / 2`, the bound on the pull-back of `g_φ` puts `‖dψ_z v‖²` between `‖v‖² / 2` and
`3 / 2 * ‖v‖²`, so the bounds of `Riemannian/Distance.lean` for a chart from a normed space apply
with the constants `√(3 / 2)` and `√2`. On a ball of radius `r` with `C * r ≤ 1 / 2`, the
distance from `ψ a` to `ψ b` is at most `√(3 / 2) * ‖a - b‖`, `‖z‖` is at most `√2` times the
distance from `ψ 0` to `ψ z`, and a point outside the image of the ball is at distance at least
`r / √2` from `ψ 0`. The constants are absolute, and only the radius depends on `M` and `φ`; the
rescaling of the distance by `√k` is left to where it is used.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Lemma 2.6, the start of §3 and Theorem 3.2.
* [D. Auroux, *Estimated transversality in symplectic geometry and projective
  maps*][Auroux2002].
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
is twice theirs, and `u` plays the part of the function of their Lemma 2.6 at `p`, with the
bounds in `‖z‖²` instead of their squared distance and `ε = 1/4` fixed (see the module
docstring). It is the holomorphic part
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
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos fun i : s ↦ ρ i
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
      rw [add_sub_cancel_right]
      exact hAz'.trans ((min_le_right _ _).trans (hρ₀s ⟨i, hi⟩ (hρ i hi))))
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

The bounds on `Re u` are those of Giroux–Pardon's Lemma 2.6 for `ε = 1/4`, written with `‖z‖²`
in the place of the squared distance `d²` of their metric, which is half of `g_φ`; in these
coordinates `d²` is `‖z‖² / 2` to second order, and the two forms agree only to that order. -/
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

/-! ### The distance of `g_φ` in the charts of `exists_chart_family` -/

section ChartDistance

open Bundle Module
open scoped ENNReal Manifold ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {τ : Type*} [Fintype τ]
  {ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
    (EuclideanSpace ℂ (Option τ)) M ∞} {r C : ℝ}

/-- The squared norm of `dψ_z v` for the metric `g_φ` lies within `‖v‖² / 2` of `‖v‖²`, at the
points `z` of the ball of radius `r` with `C * r ≤ 1 / 2`, if the pull-back of `g_φ` by `ψ` is the
Euclidean metric up to `C ‖z‖ ‖v‖ ‖w‖` there, as for the charts of
`IsSteinFunction.exists_chart_family`. -/
theorem abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    |‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ^ 2 - ‖v‖ ^ 2| ≤
      1 / 2 * ‖v‖ ^ 2 := by
  have h := hψ z hz v v
  have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [← hg, real_inner_self_eq_norm_sq, hv] at h
  refine h.trans ?_
  have hz' : ‖z‖ < r := mem_ball_zero_iff.1 hz
  have hCz : C * ‖z‖ ≤ 1 / 2 := by
    rcases le_or_gt 0 C with hC | hC
    · exact (mul_le_mul_of_nonneg_left hz'.le hC).trans hCr
    · exact (mul_nonpos_of_nonpos_of_nonneg hC.le (norm_nonneg z)).trans (by norm_num)
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right hCz (sq_nonneg _)

/-- **The differential of a chart of `exists_chart_family`.** Let `M` carry a Riemannian metric
whose inner product is `g_φ = leviMetric φ`, and let the pull-back of `g_φ` by `ψ` be the
Euclidean metric up to `C ‖z‖ ‖v‖ ‖w‖` on the ball of radius `r`, with `C * r ≤ 1 / 2`. Then at
the points `z` of that ball, `‖dψ_z v‖ ≤ √(3 / 2) * ‖v‖`. -/
theorem norm_mfderiv_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ≤ √(3 / 2) * ‖v‖ := by
  have h := (abs_le.1 (abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le hg hCr hψ hz v)).2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **The differential of the inverse of a chart of `exists_chart_family`.** Under the
hypotheses of `SymplecticGeometry.norm_mfderiv_le_of_abs_leviMetric_sub_le`, at the points `z`
of the ball of radius `r`, `‖v‖ ≤ √2 * ‖dψ_z v‖`: the inverse of `ψ` stretches `g_φ`-norms by at
most `√2` on the image of that ball. -/
theorem norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) (v : EuclideanSpace ℂ (Option τ)) :
    ‖v‖ ≤ √2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ := by
  have h := (abs_le.1 (abs_norm_mfderiv_sq_sub_le_of_abs_leviMetric_sub_le hg hCr hψ hz v)).1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- **Distances in a chart of `exists_chart_family`, from above.** Let `M` carry a Riemannian
metric whose inner product is `g_φ = leviMetric φ`, and let the source of `ψ` contain the ball
of radius `r` about `0`, on which the pull-back of `g_φ` by `ψ` is the Euclidean metric up to
`C ‖z‖ ‖v‖ ‖w‖`, with `C * r ≤ 1 / 2`. Then for `a` and `b` in that ball, the Riemannian
distance from `ψ a` to `ψ b` is at most `√(3 / 2) * ‖a - b‖`. -/
theorem riemannianEDist_le_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source) (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {a b : EuclideanSpace ℂ (Option τ)} (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r) :
    Manifold.riemannianEDist 𝓘(ℝ, E) (ψ a) (ψ b) ≤ ENNReal.ofReal (√(3 / 2) * ‖a - b‖) :=
  ψ.riemannianEDist_le_of_norm_mfderiv_le (by simp) hr
    (fun _ hz v ↦ norm_mfderiv_le_of_abs_leviMetric_sub_le hg hCr hψ hz v) ha hb

variable [T2Space M]

/-- **Distances in a chart of `exists_chart_family`, from below.** Let `M` be Hausdorff, with a
Riemannian metric whose inner product is `g_φ = leviMetric φ`, and let the source of `ψ` contain
the ball of radius `r` about `0`, on which the pull-back of `g_φ` by `ψ` is the Euclidean metric
up to `C ‖z‖ ‖v‖ ‖w‖`, with `C * r ≤ 1 / 2`. Then for `z` in that ball, `‖z‖` is at most `√2`
times the Riemannian distance from `ψ 0` to `ψ z`. -/
theorem ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source) (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {z : EuclideanSpace ℂ (Option τ)} (hz : z ∈ ball 0 r) :
    ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) (ψ 0) (ψ z) :=
  ψ.ofReal_norm_le_mul_riemannianEDist_of_le_mul_norm_mfderiv (by simp) hr (by positivity)
    (fun _ hz v ↦ norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v) hz

/-- **Points outside a chart of `exists_chart_family` are far.** Under the hypotheses of
`SymplecticGeometry.ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le`, with `r > 0`,
a point `y` that is not `ψ z` for any `z` in the ball of radius `r` about `0` is at Riemannian
distance at least `r / √2` from `ψ 0`. -/
theorem ofReal_le_mul_riemannianEDist_of_abs_leviMetric_sub_le
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w)
    (hr0 : 0 < r) (hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source)
    (hCr : C * r ≤ 1 / 2)
    (hψ : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v w : EuclideanSpace ℂ (Option τ),
      |leviMetric φ (ψ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z w) - (⟪v, w⟫_ℂ).re| ≤
        C * ‖z‖ * ‖v‖ * ‖w‖)
    {y : M} (hy : y ∉ ψ '' ball 0 r) :
    ENNReal.ofReal r ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) (ψ 0) y :=
  ψ.ofReal_le_mul_riemannianEDist_of_le_mul_norm_mfderiv (by simp) hr0 hr (by positivity)
    (fun _ hz v ↦ norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v) hy

/-- **Charts of `exists_chart_family` on one ball, with the distance of `g_φ`.** Let `φ` be a
Stein function on a Hausdorff complex manifold `M` of complex dimension `Fintype.card τ + 1`,
with `0` a regular value, and let `M` carry a Riemannian metric whose inner product is
`g_φ = leviMetric φ`. Then `IsSteinFunction.exists_chart_family` for the compact set
`{x | φ x ≤ 1}` holds with radius `r₁` and constant `C`, and there is `r` with `0 < r ≤ r₁`,
such that each chart `ψ` it gives, centred at `p`, satisfies, besides the properties of that
theorem, on the ball of radius `r` about `0`:

* `‖dψ_z v‖ ≤ √(3 / 2) * ‖v‖` and `‖v‖ ≤ √2 * ‖dψ_z v‖`;
* the Riemannian distance from `ψ a` to `ψ b` is at most `√(3 / 2) * ‖a - b‖`;
* `‖z‖` is at most `√2` times the Riemannian distance from `p` to `ψ z`;
* a point that is not `ψ z` for any `z` in the ball is at distance at least `r / √2` from `p`.

The radius `r` is `r₁` shrunk so that `C * r ≤ 1 / 2`. The charts are the coordinates in which
Giroux and Pardon work from the start of their §3 (see the module docstring). -/
theorem IsSteinFunction.exists_chart_family_riemannianEDist [FiniteDimensional ℂ E]
    (hφ : IsSteinFunction E φ)
    (h0 : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) (hE : finrank ℂ E = Fintype.card τ + 1)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫_ℝ = leviMetric φ x v w) :
    ∃ r₁ > 0, ∃ C, ∃ r > 0, r ≤ r₁ ∧ ∀ p, φ p ≤ 1 →
      ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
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
          {v : EuclideanSpace ℂ (Option τ) | v none = 0} = (levelTangency E φ p : Set E)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ v : EuclideanSpace ℂ (Option τ),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖ ≤ √(3 / 2) * ‖v‖ ∧
        ‖v‖ ≤ √2 * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ z v‖) ∧
      (∀ a ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r, ∀ b ∈ ball 0 r,
        Manifold.riemannianEDist 𝓘(ℝ, E) (ψ a) (ψ b) ≤ ENNReal.ofReal (√(3 / 2) * ‖a - b‖)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) r,
        ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) p (ψ z)) ∧
      (∀ y ∉ ψ '' ball 0 r,
        ENNReal.ofReal r ≤ ENNReal.ofReal √2 * Manifold.riemannianEDist 𝓘(ℝ, E) p y) := by
  obtain ⟨r₁, hr₁, C, h⟩ := hφ.exists_chart_family h0 hE (hφ.isCompact_setOf_le 1)
  set r := min r₁ (1 / (2 * (|C| + 1)))
  have hr0 : 0 < r := lt_min hr₁ (by positivity)
  have hCr : C * r ≤ 1 / 2 := by
    have h1 : C * r ≤ |C| * (1 / (2 * (|C| + 1))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hr0.le).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg C]
  refine ⟨r₁, hr₁, C, r, hr0, min_le_left _ _, fun p hp ↦ ?_⟩
  obtain ⟨ψ, hsrc, hψ0, hhol, hu, hmet, hlev⟩ := h p hp
  have hball : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ball 0 r₁ :=
    ball_subset_ball (min_le_left _ _)
  have hr : ball (0 : EuclideanSpace ℂ (Option τ)) r ⊆ ψ.source := hsrc ▸ hball
  have hψ := fun z hz ↦ hmet z (hball hz)
  refine ⟨ψ, hsrc, hψ0, hhol, hu, hmet, hlev, fun z hz v ↦
    ⟨norm_mfderiv_le_of_abs_leviMetric_sub_le hg hCr hψ hz v,
      norm_le_sqrt_two_mul_norm_mfderiv_of_abs_leviMetric_sub_le hg hCr hψ hz v⟩,
    fun a ha b hb ↦ riemannianEDist_le_of_abs_leviMetric_sub_le hg hr hCr hψ ha hb,
    fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← hψ0]
    exact ofReal_norm_le_mul_riemannianEDist_of_abs_leviMetric_sub_le hg hr hCr hψ hz
  · rw [← hψ0]
    exact ofReal_le_mul_riemannianEDist_of_abs_leviMetric_sub_le hg hr0 hr hCr hψ hy

end ChartDistance

end SymplecticGeometry

end

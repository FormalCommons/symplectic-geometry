/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.HolomorphicTwoJet
public import SymplecticGeometry.Geometry.Manifold.Complex.Transversality.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviMetricChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Analysis.InnerProductSpace.UnitaryFrame
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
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
  points of a compact set described below.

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
  `{v | v none = 0}` onto the complex tangencies `SymplecticGeometry.levelTangency E φ p`.

Each chart is one of finitely many fixed holomorphic charts covering `K`, read through a
complex-affine map `z ↦ z₀ + A z`
(`SymplecticGeometry.exists_partialDiffeomorph_eq_extChartAt_symm_affine`). Here `A` is a unitary
frame of `g_φ` at `p` read in the fixed chart (`ContinuousLinearMap.exists_unitaryFrame`),
adapted to `dφ_p` when `φ p = 0` (`ContinuousLinearMap.exists_unitaryFrame_adapted`). The bounds
on the metric and on `φ` in the fixed charts, uniform over `K`, come from
`IsCompact.exists_finset_bounds_leviMetricInChart`, and its lower bound on the metric bounds the
norm of `A`. These are the coordinates in which Giroux and Pardon work from the start of their
§3. They ask for `ψ^* g = g_{ℂⁿ} + O(|z|)` for their metric, which is half of `g_φ`; the charts
here are normalized for `g_φ` itself, and their first-order data at points of the level are
made explicit.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℂ E] in
/-- **A holomorphic chart read through a complex-affine map.** Let `e` be the holomorphic chart of
`M` at `x₀`, `A : F ≃L[ℂ] E` a complex-linear isomorphism, `w₀ : E`, and `U ⊆ F` open with
`A z + w₀` in the target of `e` for `z ∈ U`. Then `z ↦ e.symm (A z + w₀)` is a smooth partial
diffeomorphism `ψ` from `F` to `M` with source `U`; it is holomorphic on `U`, and its real
differential at `z ∈ U` is that of `e.symm` at `A z + w₀` composed with `A`. -/
theorem exists_partialDiffeomorph_eq_extChartAt_symm_affine (x₀ : M) (A : F ≃L[ℂ] E) (w₀ : E)
    {U : Set F} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, A z + w₀ ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞, ψ.source = U ∧
      (∀ z, ψ z = (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀)) ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ψ U ∧
      ∀ z ∈ U, ∀ v : F, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ z v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) (A v) := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  let Aℝ : F ≃L[ℝ] E := { A.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := A.continuous, continuous_invFun := A.symm.continuous }
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M F ∞ :=
    ((extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ x₀).transSubRight w₀).trans
      (ContinuousLinearEquiv.toPartialDiffeomorph (n := ∞) Aℝ.symm)
  have hAℝ (z : F) : Aℝ z = A z := rfl
  have hcoe : ⇑(Φ.symm.restrOpen U hU) = fun z ↦ (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) := by
    ext z
    simp [Φ, hAℝ]
  have haff : ContDiff ℂ ∞ fun z : F ↦ A z + w₀ := A.contDiff.add contDiff_const
  refine ⟨Φ.symm.restrOpen U hU, ?_, fun z ↦ congrFun hcoe z, ?_, fun z hz v ↦ ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source, inter_eq_right]
    intro z hz
    have := hUt z hz
    simpa [Φ, hAℝ, extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] using this
  · rw [show ⇑(Φ.symm.restrOpen U hU) = _ from hcoe]
    exact (contMDiffOn_extChartAt_symm x₀).comp haff.contMDiff.contMDiffOn
      (fun z hz ↦ hUt z hz)
  · rw [show ⇑(Φ.symm.restrOpen U hU) = _ from hcoe]
    have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀) := by
      rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
      refine mdifferentiableAt_extChartAt_symm ?_
      rw [← extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
      exact hUt z hz
    have hf : HasFDerivAt (fun z : F ↦ A z + w₀) ((A : F →L[ℂ] E).restrictScalars ℝ) z :=
      ((A : F →L[ℂ] E).restrictScalars ℝ).hasFDerivAt.add_const w₀
    rw [show (fun z ↦ (extChartAt 𝓘(ℂ, E) x₀).symm (A z + w₀)) =
      (extChartAt 𝓘(ℂ, E) x₀).symm ∘ fun z : F ↦ A z + w₀ from rfl,
      mfderiv_comp z hg hf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hf.fderiv]
    exact ContinuousLinearMap.comp_apply _ _ _

variable [T2Space M]

/-- **Normalized holomorphic charts at the points of a compact set.** Let `φ` be a smooth real
function on a complex manifold `M` of complex dimension `Fintype.card τ + 1`, strictly
plurisubharmonic at every point, with `0` a regular value, and let `K ⊆ M` be compact. There are
`r₁ > 0` and `C` such that every `p ∈ K` has a smooth partial diffeomorphism
`ψ : EuclideanSpace ℂ (Option τ) → M` with source the ball of radius `r₁` about `0`, holomorphic
there, with `ψ 0 = p`, such that:

* for `z` in the ball, the metric `g_φ = leviMetric φ` at `ψ z` on the images of `v` and `w`
  under the real differential of `ψ` at `z` differs from `Re ⟪v, w⟫` by at most
  `C ‖z‖ ‖v‖ ‖w‖`;
* if `φ p = 0`, let `a > 0` be the `g_φ`-norm of `dφ_p`, the largest value of `dφ_p` on
  `{v | g_φ(v, v) ≤ 1}`. Then `|φ (ψ z) - a * Re (z none)| ≤ C ‖z‖²` on the ball, and the real
  differential of `ψ` at `0` maps `{v | v none = 0}` onto `levelTangency E φ p`.

These are the coordinates of Giroux–Pardon at the start of their §3, for the metric `g_φ`, which
is twice theirs. -/
theorem exists_normalized_chart_family {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) (h0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0)
    {τ : Type*} [Fintype τ]
    (hE : finrank ℂ E = Fintype.card τ + 1) {K : Set M} (hK : IsCompact K) :
    ∃ r₁ > 0, ∃ C, ∀ p ∈ K, ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Option τ)) M ∞,
      ψ.source = ball 0 r₁ ∧ ψ 0 = p ∧
      ContMDiffOn 𝓘(ℂ, EuclideanSpace ℂ (Option τ)) 𝓘(ℂ, E) ∞ ψ (ball 0 r₁) ∧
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
  obtain ⟨s, Ks, -, -, hKs, hKU, r, hr, c, hc, C, -, L, hb⟩ :=
    hK.exists_finset_bounds_leviMetricInChart hφ
  set k := (√c)⁻¹ with hk_def
  set L' := max L 0
  refine ⟨√c * r, by positivity, L' * k ^ 3 + L' * k ^ 2, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s, p ∈ Ks i := by simpa [hKU] using hp
  obtain ⟨hU, hz, hD, hG₀⟩ := hb i hi p hpi
  set e := extChartAt 𝓘(ℂ, E) i with he
  set z₀ := e p
  set G := leviMetricInChart φ i
  set ℓ := fderiv ℝ (φ ∘ e.symm) z₀
  have hpe : p ∈ e.source := by rw [he, extChartAt_source]; exact hKs i hpi
  have hz₀t : z₀ ∈ e.target := e.map_source hpe
  -- The properties of the form `G z₀` that a unitary frame needs.
  have hsymm : ∀ u v, G z₀ u v = G z₀ v u := fun u v ↦ by
    exact (hG₀ u v).symm.trans (((isSymm_leviMetric φ p).eq _ _).trans (hG₀ v u))
  have hI : ∀ u v, G z₀ (Complex.I • u) (Complex.I • v) = G z₀ u v := fun u v ↦ by
    simp only [G, leviMetricInChart_apply, leviForm_I_smul_I_smul]
  have hlow : ∀ v, c * ‖v‖ ^ 2 ≤ G z₀ v v := fun v ↦ ((hz z₀ (mem_closedBall_self hr.le)).1 v).1
  have hpos : ∀ v, v ≠ 0 → 0 < G z₀ v v := fun v hv ↦
    (by positivity : 0 < c * ‖v‖ ^ 2).trans_le (hlow v)
  -- The differential of the inverse chart at `z₀`, and the chain rule for `φ`.
  set De := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z₀
  have hDe : De.IsInvertible := by
    simp only [De, he, extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] at hz₀t ⊢
    exact isInvertible_mfderiv_extChartAt_symm hz₀t
  have hmde : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z₀ := by
    simp only [he, extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ] at hz₀t ⊢
    exact mdifferentiableAt_extChartAt_symm hz₀t
  have hep : e.symm z₀ = p := e.left_inv hpe
  have hchain : ∀ u, mvfderiv 𝓘(ℝ, E) φ p (De u) = ℓ u := fun u ↦ by
    have h := mvfderiv_comp_apply z₀
      ((φ.contMDiff.mdifferentiableAt (by simp)) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (e.symm z₀))
      hmde u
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
        obtain ⟨Deq, hDeq⟩ := hDe
        ext w
        have := hchain (Deq.symm w)
        rw [h, ← hDeq] at this
        erw [Deq.apply_symm_apply] at this
        exact this
      obtain ⟨A, a, ha, hgr, hA, hAℓ⟩ :=
        ContinuousLinearMap.exists_unitaryFrame_adapted hE hsymm hI hpos hℓ0
      exact ⟨A, hA, fun _ ↦ ⟨a, ha, hgr, hAℓ⟩⟩
    · obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_unitaryFrame (τ := τ) hE hsymm hI hpos
      exact ⟨A, hA, fun h ↦ absurd h hp0⟩
  have hAn : ‖(A : EuclideanSpace ℂ (Option τ) →L[ℂ] E)‖ ≤ k :=
    ContinuousLinearMap.opNorm_le_of_re_inner (fun v ↦ hA v v) hc hlow
  have hAv (v : EuclideanSpace ℂ (Option τ)) : ‖A v‖ ≤ k * ‖v‖ :=
    ((A : EuclideanSpace ℂ (Option τ) →L[ℂ] E).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hAn (norm_nonneg v))
  have hball : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Option τ)) (√c * r),
      A z + z₀ ∈ closedBall z₀ r := fun z hz' ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    refine (hAv z).trans ?_
    rw [mem_ball_zero_iff] at hz'
    rw [hk_def, inv_mul_le_iff₀ (by positivity)]
    exact hz'.le
  obtain ⟨ψ, hψs, hψ, hψh, hψd⟩ := exists_partialDiffeomorph_eq_extChartAt_symm_affine i A z₀
    isOpen_ball fun z hz' ↦ hU (hball z hz')
  have hL' : L ≤ L' := le_max_left _ _
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have h0b : (0 : EuclideanSpace ℂ (Option τ)) ∈ ball 0 (√c * r) := mem_ball_self (by positivity)
  have hψ0 (v : EuclideanSpace ℂ (Option τ)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 v = De (A v) := by
    have h := hψd 0 h0b v
    rw [map_zero, zero_add] at h
    exact h
  refine ⟨ψ, hψs, by rw [hψ, map_zero, zero_add, hep], hψh, fun z hz' v w ↦ ?_, fun hp0 ↦ ?_⟩
  · -- The metric read in `ψ`.
    have hzt := hU (hball z hz')
    have hAz : ‖A z‖ ≤ k * ‖z‖ := hAv z
    erw [hψd z hz' v, hψd z hz' w, hψ z, leviMetric_mfderiv_extChartAt_symm φ hzt]
    rw [← hA v w, show G (A z + z₀) (A v) (A w) - G z₀ (A v) (A w) =
      (G (A z + z₀) - G z₀) (A v) (A w) by simp]
    have hGl := (hz _ (hball z hz')).2.1
    rw [add_sub_cancel_right] at hGl
    calc |(G (A z + z₀) - G z₀) (A v) (A w)|
        ≤ ‖G (A z + z₀) - G z₀‖ * ‖A v‖ * ‖A w‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (L' * (k * ‖z‖)) * (k * ‖v‖) * (k * ‖w‖) := by
          gcongr
          · exact hGl.trans (mul_le_mul hL' hAz (norm_nonneg _) hL'0)
          · exact hAv v
          · exact hAv w
      _ = L' * k ^ 3 * ‖z‖ * ‖v‖ * ‖w‖ := by ring
      _ ≤ (L' * k ^ 3 + L' * k ^ 2) * ‖z‖ * ‖v‖ * ‖w‖ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  obtain ⟨a, ha, hgr, hAℓ⟩ := hAℓ hp0
  have hdφ (v : EuclideanSpace ℂ (Option τ)) :
      mvfderiv 𝓘(ℝ, E) φ p (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0 v) =
        a * (v none).re := by
    erw [hψ0, hchain, hAℓ]
  refine ⟨a, ha, ?_, fun z hz' ↦ ?_, ?_⟩
  · -- The `g_φ`-norm of `dφ_p` is the one of `ℓ` for `G z₀`.
    obtain ⟨Deq, hDeq⟩ := hDe
    convert hgr using 1
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Deq.symm w, ?_, ?_⟩
      · have hw' : De (Deq.symm w) = w := by rw [← hDeq]; exact Deq.apply_symm_apply w
        change G z₀ _ _ ≤ 1
        rw [← hG₀]
        erw [hw']
        exact hw
      · rw [← hchain]
        exact congrArg _ (by rw [← hDeq]; exact Deq.apply_symm_apply w)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨De u, ?_, hchain u⟩
      change leviMetric φ p _ _ ≤ 1
      erw [hG₀]
      exact hu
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
    have hhol : MDifferentiableAt 𝓘(ℂ, EuclideanSpace ℂ (Option τ)) 𝓘(ℂ, E) ψ 0 :=
      (hψh.mdifferentiableOn (by simp) 0 h0b).mdifferentiableAt (isOpen_ball.mem_nhds h0b)
    let D : EuclideanSpace ℂ (Option τ) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Option τ)) 𝓘(ℝ, E) ψ 0
    have hIψ (v : EuclideanSpace ℂ (Option τ)) : D (Complex.I • v) = Complex.I • D v :=
      hhol.mfderiv_modelWithCornersSelf_smul ℝ Complex.I v
    have hdφ' (v : EuclideanSpace ℂ (Option τ)) : mvfderiv 𝓘(ℝ, E) φ p (D v) = a * (v none).re :=
      hdφ v
    have hDv (v : EuclideanSpace ℂ (Option τ)) : D v = De (A v) := hψ0 v
    change D '' _ = _
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv : v none = 0 := hv
      refine mem_levelTangency_iff.2 ⟨?_, ?_⟩
      · rw [hdφ', hv]
        simp
      · rw [← hIψ, hdφ']
        simp [hv]
    · intro hw
      obtain ⟨h1, h2⟩ := mem_levelTangency_iff.1 hw
      obtain ⟨Deq, hDeq⟩ := hDe
      have hv : D (A.symm (Deq.symm w)) = w := by
        rw [hDv]
        erw [A.apply_symm_apply]
        rw [← hDeq]
        exact Deq.apply_symm_apply w
      rw [← hv] at h1 h2
      rw [← hIψ, hdφ'] at h2
      rw [hdφ'] at h1
      refine ⟨A.symm (Deq.symm w), Complex.ext ?_ ?_, hv⟩
      · simpa [ha.ne'] using h1
      · simpa [ha.ne'] using h2

end NormalizedCharts

end SymplecticGeometry

end

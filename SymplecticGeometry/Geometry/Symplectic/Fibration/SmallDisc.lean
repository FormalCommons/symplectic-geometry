/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
public import SymplecticGeometry.Geometry.Manifold.ChartDisc
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace

/-!
# The curvature integrand of a connection over small discs

Let `D` be a smooth Ehresmann connection on a smooth map `proj : M → B`, with curvature tensor
`Ω`. Fix `b : B` and `w₁ w₂` in the model space of `B`, and let
`D_r = SymplecticGeometry.chartDisc IB b w₁ w₂ r` be the disc through `b` of radius `r` in the
plane of `w₁` and `w₂`, read in the chart at `b`. For a trivialization `e` of `proj` and a loop
`c` in its fibre, `C_r = hD.transportedCylinder e D_r c` is the cylinder obtained by transporting
`c` around `D_r`. Write `W₁ W₂` for the images of `w₁ w₂` under the derivative of the inverse
chart at the point `D_r (s, t)`.

This file studies the function `τ(Ω(W₁, W₂), ∂_θC_r)` of `(r, s, t, θ)`, for a two-form `τ` on
`M`. Evaluated on the discs `D_r`, the period formula of `HamiltonianHolonomy.lean` integrates
this function against a weight that is `r²` times a function of `s` and `t`; letting `r → 0`
there shows that a connection with Hamiltonian holonomy around discs has Hamiltonian curvature.
This file gives the three ingredients of that limit: the factor `r²`, the continuity in `r`, and
the value at `r = 0`.

This is a step of the equivalence of Hamiltonian holonomy around discs and Hamiltonian curvature
for symplectic connections of McDuff–Salamon [McDuffSalamon2017], Lemma 6.4.8 and
Exercise 6.4.9 (see also [McDuffSalamon2019Errata]), and of Guillemin–Lerman–Sternberg
[GuilleminLermanSternberg1996], §1.4.

## Main results

* `TauCeti.IsEhresmannConnection.curvatureTensor_mfderiv_chartDisc`: on the derivatives of
  `D_r` at a point of a chart, the curvature tensor is `2π r² φ(s) φ'(s) (1 - cos (2πt))` times
  its value on `W₁` and `W₂`, for the profile `φ s = sin (πs/2)`, as for any alternating
  bilinear map (`LinearMap.IsAlt.apply_mfderiv_chartDisc_fst_snd`, from Tau Ceti's
  `LinearMap.IsAlt.apply_smul_add_smul`).
* `TauCeti.IsEhresmannConnection.cylinderCurvatureIntegrand`: for any family of curves `Δ` with
  transported cylinder `C`, and tangent vectors `v₁ v₂` at `Δ (s, t)`, the value
  `τ(Ω(v₁, v₂), ∂_θC)` at `(s, t, θ)`, which `HamiltonianHolonomy.lean` integrates for
  `v₁ v₂ = ∂ₛΔ, ∂ₜΔ`.
* `TauCeti.IsEhresmannConnection.chartDiscCurvatureIntegrand`: the function `τ(Ω(W₁, W₂), ∂_θC_r)`
  of `(r, s, t, θ)`, that is `cylinderCurvatureIntegrand` for `D_r` on `W₁ W₂`, which the two
  results below are stated with.
* `exists_pos_continuousOn_chartDiscCurvatureIntegrand`, in the namespace
  `TauCeti.IsEhresmannConnection`: for a proper `proj`, the integrand `τ(Ω(W₁, W₂), ∂_θC_r)` at
  `(s₀, t, θ)` is continuous in `(r, t, θ)` for `|r|` small. Near `b`, the vectors `W₁ W₂` are
  the values of Tau Ceti's smooth fields `TauCeti.bumpChartField`, so the integrand is the
  pull-back along `(r, s, t, θ) ↦ C_r (s, t, θ)` (smooth by
  `contMDiffOn_transportedCylinder_param`) of the smooth one-form `ι_K τ`, with `K` the
  curvature of those fields (smooth by `contMDiff_curvature`).
* `TauCeti.IsEhresmannConnection.chartDiscCurvatureIntegrand_zero`: at
  radius `r = 0` the disc is constant at `b`, its transported cylinder in the chart
  `e = A.trivAt b` of an atlas `A` is `(s, t, θ) ↦ e⁻¹ (b, c θ)`, and, when `τ` restricts to `σ`
  on the fibres of `A`, the integrand there is `σ(X (c θ), c' θ)`, for `X` the curvature read in
  `e` of fields through `w₁` and `w₂`; it does not depend on `s` or `t`. Its integral over
  `θ ∈ [0, 1]` is the line integral of `ι_X σ` along `c`
  (`TauCeti.IsEhresmannConnection.integral_chartDiscCurvatureIntegrand_zero`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4, Lemma 6.4.8 and Exercise 6.4.9.
* [D. McDuff and D. Salamon, *Errata*][McDuffSalamon2019Errata]
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace IsEhresmannConnection

section ChartDisc

open Real SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 2 P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I IB n f D)

/-- **The curvature on the derivatives of a small disc in a chart.** Let `Ω` be the curvature
tensor of `D` at a point `x` of `P`, and let `D_r = chartDisc IB b w₁ w₂ r` be the disc through
`b` of radius `r` in the plane of `w₁` and `w₂` in the chart at `b`, with `D_r (s, t)` read in the
target of that chart. With `W₁` and `W₂` the images of `w₁` and `w₂` under the derivative of the
inverse chart there, `Ω(∂ₛD_r, ∂ₜD_r) = 2π r² φ(s) φ'(s) (1 - cos (2πt)) • Ω(W₁, W₂)`, for the
profile `φ s = sin (πs/2)`. In the use, `f x = D_r (s, t)`. -/
theorem curvatureTensor_mfderiv_chartDisc (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I IB 2 f x)
    {b : B} {w₁ w₂ : EB} {r s t : ℝ}
    (hz : chartDiscCoord IB b w₁ w₂ r (s, t) ∈ (extChartAt IB b).target) :
    hD.curvatureTensor hn hf (mfderiv 𝓘(ℝ, ℝ × ℝ) IB (chartDisc IB b w₁ w₂ r) (s, t) (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) IB (chartDisc IB b w₁ w₂ r) (s, t) (0, 1)) =
      (2 * π * r ^ 2 * (sin (π * s / 2) * (π / 2 * cos (π * s / 2))) *
          (1 - cos (2 * π * t))) •
        hD.curvatureTensor hn hf
          (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
          (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t))
            w₂) :=
  (hD.curvatureTensor_isAlt hn hf).apply_mfderiv_chartDisc_fst_snd hz

end ChartDisc

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscIntegrand

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [TopologicalSpace F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

/-- **The curvature integrand of a transported cylinder.** Let `D` be an Ehresmann connection on
a smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization of `proj`, `Δ : ℝ × ℝ → B`,
`c : ℝ → F` and `C = hD.transportedCylinder e Δ c`. For tangent vectors `v₁ v₂` of `B` at
`Δ (s, t)`, this is the value of `τ` at `C (s, t, θ)` on the curvature tensor `Ω(v₁, v₂)` of `D`
there and on the derivative `∂_θC` of `C` in `θ` at `(s, t, θ)`. In the uses, `v₁ v₂` are the
derivatives `∂ₛΔ (s, t)` and `∂ₜΔ (s, t)`, or, for the small chart discs, the vectors of
`chartDiscCurvatureIntegrand`. -/
def cylinderCurvatureIntegrand (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (Δ : ℝ × ℝ → B) (c : ℝ → F) (s t θ : ℝ) (v₁ v₂ : TangentSpace IB (Δ (s, t))) : ℝ :=
  τ.val (hD.transportedCylinder e Δ c (s, t, θ))
    ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) v₁ v₂,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)]

theorem cylinderCurvatureIntegrand_def (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (Δ : ℝ × ℝ → B) (c : ℝ → F) (s t θ : ℝ) (v₁ v₂ : TangentSpace IB (Δ (s, t))) :
    hD.cylinderCurvatureIntegrand τ hf e Δ c s t θ v₁ v₂ =
      τ.val (hD.transportedCylinder e Δ c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp)) v₁ v₂,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e Δ c) (s, t, θ) (0, 0, 1)] :=
  (rfl)

/-- **The curvature integrand of the small chart discs.** Let `D` be an Ehresmann connection on a
smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization of `proj`, `c : ℝ → F`, `b : B` and
`w₁ w₂` vectors of the model space of `B`. For the small disc `D_r = chartDisc IB b w₁ w₂ r` and
its transported cylinder `C_r` in `e`, let `W₁ W₂` be the images of `w₁ w₂` under the derivative of
the inverse of the chart at `b`, taken at the point `chartDiscCoord IB b w₁ w₂ r (s, t)` that
`D_r (s, t)` has in that chart. This is `cylinderCurvatureIntegrand` for `D_r` on `W₁` and `W₂`:
the value of `τ` at `C_r (s, t, θ)` on the curvature tensor `Ω(W₁, W₂)` of `D` there and on the
derivative `∂_θC_r` of `C_r` in `θ` at `(s, t, θ)`. -/
def chartDiscCurvatureIntegrand (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (c : ℝ → F) (b : B) (w₁ w₂ : EB) (r s t θ : ℝ) : ℝ :=
  hD.cylinderCurvatureIntegrand τ hf e (chartDisc IB b w₁ w₂ r) c s t θ
    (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
    (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₂)

theorem chartDiscCurvatureIntegrand_def (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (c : ℝ → F) (b : B) (w₁ w₂ : EB) (r s t θ : ℝ) :
    hD.chartDiscCurvatureIntegrand τ hf e c b w₁ w₂ r s t θ =
      hD.cylinderCurvatureIntegrand τ hf e (chartDisc IB b w₁ w₂ r) c s t θ
        (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
        (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₂) :=
  (rfl)

-- Rewriting with `cylinderCurvatureIntegrand_def` after `chartDiscCurvatureIntegrand_def` fails:
-- `W₁ W₂` are tangent vectors at the inverse chart of `chartDiscCoord …`, which is
-- `chartDisc … (s, t)` only after unfolding `chartDisc`. This lemma takes both steps at once.
/-- `chartDiscCurvatureIntegrand` written out: the value of `τ` at `C_r (s, t, θ)` on `Ω(W₁, W₂)`
and on `∂_θC_r`. -/
theorem chartDiscCurvatureIntegrand_apply (hD : IsEhresmannConnection IM IB ∞ proj D)
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (e : Trivialization F proj)
    (c : ℝ → F) (b : B) (w₁ w₂ : EB) (r s t θ : ℝ) :
    hD.chartDiscCurvatureIntegrand τ hf e c b w₁ w₂ r s t θ =
      τ.val (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c (s, t, θ))
        ![hD.curvatureTensor (by simp) ((hf _).of_le (by simp))
            (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t)) w₁)
            (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm (chartDiscCoord IB b w₁ w₂ r (s, t))
              w₂),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c)
            (s, t, θ) (0, 0, 1)] :=
  (rfl)

end ChartDiscIntegrand

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscContinuity

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {e : Trivialization F proj} {c : ℝ → F}

/-- **The curvature integrand over small discs is continuous in the radius.** Let `D` be a smooth
Ehresmann connection on a proper smooth map `proj`, `τ` a two-form on `M`, `e` a trivialization
with a smooth inverse whose base set contains `b`, `c : ℝ → F` smooth, and `s₀ : ℝ`. For the
small disc `D_r = chartDisc IB b w₁ w₂ r` and its transported cylinder `C_r`, let `W₁ W₂` be the
images of `w₁ w₂` under the derivative of the inverse chart at `D_r (s₀, t)`, and `Ω` the
curvature tensor of `D` at `C_r (s₀, t, θ)`. Then there is `ε > 0` such that
`(r, t, θ) ↦ τ(Ω(W₁, W₂), ∂_θC_r (s₀, t, θ))` is continuous on `{|r| < ε} × ℝ × ℝ`. -/
theorem exists_pos_continuousOn_chartDiscCurvatureIntegrand
    (τ : SmoothTwoForm IM M) (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj)
    (he_symm : ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IF ∞ c) {b : B} (hb : b ∈ e.baseSet) (w₁ w₂ : EB) (s₀ : ℝ) :
    ∃ ε > 0, ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ hD.chartDiscCurvatureIntegrand τ hf e c b w₁ w₂ p.1 s₀ p.2.1 p.2.2)
      (Metric.ball 0 ε ×ˢ univ) := by
  -- Smooth fields `V₁ V₂` on `B` whose values near `b` are the images of `w₁ w₂` under the
  -- derivative of the inverse chart at `b`.
  obtain ⟨ρ, hρ, -⟩ := exists_contDiffBump_extChartAt_subset (I := IB) isOpen_univ (mem_univ b)
  set V₁ := bumpChartField b ρ w₁
  set V₂ := bumpChartField b ρ w₂
  have hV₁ : CMDiff ∞ (T% V₁) := contMDiff_bumpChartField (n := ∞) (m := ⊤) w₁ (by simp) hρ
  have hV₂ : CMDiff ∞ (T% V₂) := contMDiff_bumpChartField (n := ∞) (m := ⊤) w₂ (by simp) hρ
  -- Small discs stay where the fields are the images of `w₁ w₂`.
  have hU : (extChartAt IB b).source ∩ extChartAt IB b ⁻¹' Metric.ball (extChartAt IB b b) ρ.rIn
      ∈ 𝓝 b :=
    Filter.inter_mem (extChartAt_source_mem_nhds b)
      ((continuousAt_extChartAt b).preimage_mem_nhds (Metric.ball_mem_nhds _ ρ.rIn_pos))
  obtain ⟨ε, hε, hdisc⟩ := exists_pos_forall_chartDiscCoord_mem (I := IB) b w₁ w₂ hU
  refine ⟨ε, hε, ?_⟩
  have hr {r : ℝ} (hr : r ∈ Metric.ball (0 : ℝ) ε) : |r| < ε := by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hseam (r s : ℝ) : chartDisc IB b w₁ w₂ r (s, 0) ∈ e.baseSet := by
    rw [chartDisc_zero_right]
    exact hb
  -- The family of discs is smooth for `|r| < ε`, and so is `(r, s, t, θ) ↦ C_r (s, t, θ)`.
  have hΔ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) IB ∞
      (fun p : ℝ × ℝ × ℝ ↦ chartDisc IB b w₁ w₂ p.1 p.2) (Metric.ball 0 ε ×ˢ univ) :=
    contMDiffOn_chartDisc_uncurry fun r hr' z ↦ (hdisc r (hr hr') z).1
  set G : ℝ × ℝ × ℝ × ℝ → M := fun q ↦ hD.transportedCylinder e (chartDisc IB b w₁ w₂ q.1) c q.2
  have hS : IsOpen (Metric.ball (0 : ℝ) ε ×ˢ (univ : Set (ℝ × ℝ × ℝ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM ∞ G (Metric.ball 0 ε ×ˢ univ) := by
    have h := hD.contMDiffOn_transportedCylinder_param (IN := 𝓘(ℝ, ℝ)) hf hfp he_symm
      Metric.isOpen_ball hΔ hc
    exact (contMDiffOn_prod_modelWithCornersSelf_iff.1 h).mono fun q hq ↦ ⟨hq.1, hseam _ _⟩
  -- The smooth one-form `ι_K τ`, for the curvature `K` of `V₁ V₂`.
  have hK : CMDiff ∞ (T% (hD.curvature V₁ V₂)) :=
    hD.contMDiff_curvature (k := ⊤) (m := ⊤) le_rfl (by simp) (hf.of_le (by simp)) hV₁ hV₂
  set β := τ.interiorₗ ⟨hD.curvature V₁ V₂, hK⟩
  have hβ := β.contDiffOn_mpullback hS hG
  have hl : Continuous fun p : ℝ × ℝ × ℝ ↦ ((p.1, s₀, p.2.1, p.2.2) : ℝ × ℝ × ℝ × ℝ) := by
    fun_prop
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ mpullback 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G β.val
      (p.1, s₀, p.2.1, p.2.2) ![(0, 0, 0, 1)]) (Metric.ball 0 ε ×ˢ univ) :=
    (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ × ℝ) ℝ ![(0, 0, 0, 1)]).continuous
    |>.comp_continuousOn hβ.continuousOn).comp hl.continuousOn
    fun p (hp : p ∈ Metric.ball (0 : ℝ) ε ×ˢ univ) ↦ ⟨hp.1, mem_univ _⟩)
  refine hcont.congr fun p hp ↦ ?_
  obtain ⟨r, t, θ⟩ := p
  have hrε : |r| < ε := hr hp.1
  -- The images of `w₁ w₂` under the derivative of the inverse chart are the values of `V₁ V₂`.
  have hW (w : EB) : mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm
      (chartDiscCoord IB b w₁ w₂ r (s₀, t)) w =
        bumpChartField b ρ w (chartDisc IB b w₁ w₂ r (s₀, t)) := by
    obtain ⟨hz, hzU⟩ := hdisc r hrε (s₀, t)
    rw [chartDisc_def, bumpChartField_extChartAt_symm_of_mem_ball w hρ
      (by rw [← extChartAt_chartDisc hz]; exact hzU.2), IB.range_eq_univ, mfderivWithin_univ]
  have hproj : proj (G (r, s₀, t, θ)) = chartDisc IB b w₁ w₂ r (s₀, t) :=
    hD.proj_transportedCylinder (by simp) (hf.of_le (by simp)) hfp
      ((contMDiff_chartDisc fun z ↦ (hdisc r hrε z).1).of_le (by simp)) (hseam r s₀) _ _
  -- The curvature tensor on the values of `V₁ V₂` is the curvature of `V₁ V₂`.
  have key : ∀ x y, proj x = y → ∀ hfx : ContMDiffAt IM IB 2 proj x,
      hD.curvatureTensor (by simp) hfx (V₁ y) (V₂ y) = hD.curvature V₁ V₂ x := by
    rintro x _ rfl hfx
    exact hD.curvatureTensor_apply _ hfx hV₁ hV₂
  -- The derivative of `C_r` in `θ` is that of `G` in the direction of `θ`.
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (hD.transportedCylinder e (chartDisc IB b w₁ w₂ r) c)
      (s₀, t, θ) (0, 0, 1) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G (r, s₀, t, θ) (0, 0, 0, 1) := by
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) IM G (r, s₀, t, θ) :=
      (hG.contMDiffAt (hS.mem_nhds ⟨hp.1, mem_univ _⟩)).mdifferentiableAt (by simp)
    have h := (hGd.hasMFDerivAt.comp (s₀, t, θ)
      (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right r (s₀, t, θ)))).mfderiv
    exact congrArg (· (0, 0, 1)) h
  rw [chartDiscCurvatureIntegrand_apply]
  dsimp only
  rw [mpullback_apply, SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, hW, hW,
    key _ _ hproj, hmf, ContMDiffSection.coeFn_mk]
  -- The two lists of vectors agree entry by entry.
  congr 1
  ext i
  fin_cases i <;> rfl

end ChartDiscContinuity

end IsEhresmannConnection

end TauCeti

namespace TauCeti

namespace IsEhresmannConnection

section ChartDiscZero

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [IB.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {b : B} {c : ℝ → F}

/-- **The curvature integrand at radius `0`.** Let `τ` restrict to `σ` on the fibres of a smooth
atlas `A`, and let `C` be the transported cylinder, in the chart `e = A.trivAt b`, of the small
disc `chartDisc IB b w₁ w₂ 0` of radius `0`, which is constant at `b`. For smooth fields `V₁ V₂`
on `B` with values `w₁ w₂` at `b`, and `c` differentiable at `θ`, the value of `τ` at
`C (s, t, θ) = e⁻¹ (b, c θ)` on the curvature tensor `Ω(W₁, W₂)` of `D` and on `∂_θC`, with
`W₁ W₂` the images of `w₁ w₂` under the derivative of the inverse chart at the disc (as in
`curvatureTensor_mfderiv_chartDisc`), is the value of `σ` at `c θ` on the curvature read in `e`,
`hD.curvatureIn IF e b V₁ V₂ (c θ)`, and on the velocity of `c` at `θ`. It does not depend on
`s` or `t`. -/
theorem chartDiscCurvatureIntegrand_zero {σ : SmoothTwoForm IF F}
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ) (hA : A.IsContMDiff ∞ IB IF IM)
    {w₁ w₂ : EB} {V₁ V₂ : Π b : B, TangentSpace IB b} (hV₁ : CMDiff ∞ (T% V₁))
    (hV₂ : CMDiff ∞ (T% V₂)) (h₁ : V₁ b = w₁) (h₂ : V₂ b = w₂) {s t θ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) IF c θ) :
    hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b w₁ w₂ 0 s t θ =
      σ.val (c θ) ![hD.curvatureIn IF (A.trivAt b) b V₁ V₂ (c θ),
        Manifold.curveVelocity IF c θ] := by
  have hf : ContMDiff IM IB ∞ proj := hA.contMDiff_proj
  have hb : b ∈ (A.trivAt b).baseSet := A.mem_baseSet_trivAt b
  set γ : ℝ → M := fun θ' ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (b, c θ') with hγ_def
  -- The disc of radius `0` is constant at `b`, so the cylinder is `(s, t, θ) ↦ e⁻¹ (b, c θ)`.
  have hC : hD.transportedCylinder (A.trivAt b) (chartDisc IB b w₁ w₂ 0) c =
      fun p ↦ γ p.2.2 := by
    rw [show chartDisc IB b w₁ w₂ 0 = fun _ ↦ b from funext chartDisc_zero_radius]
    exact funext (hD.transportedCylinder_const (by simp) (hf.of_le (by simp)) b)
  -- At radius `0` the inverse chart is read at the chart point of `b`, where its derivative is
  -- the identity.
  have hW (w : EB) : mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b).symm
      (chartDiscCoord IB b w₁ w₂ 0 (s, t)) w = w := by
    rw [chartDiscCoord_zero_radius, (hasMFDerivAt_extChartAt_symm_self b).mfderiv]
    -- `ContinuousLinearMap.id_apply` does not match: the identity is of `EB`, and the map is
    -- applied through the tangent spaces, which are `EB` by definition.
    rfl
  -- The curvature tensor on `w₁ = V₁ b` and `w₂ = V₂ b` is the curvature of `V₁ V₂`.
  have key : ∀ x, proj x = b → ∀ hfx : ContMDiffAt IM IB 2 proj x,
      hD.curvatureTensor (by simp) hfx w₁ w₂ = hD.curvature V₁ V₂ x := by
    rintro x rfl hfx
    rw [← h₁, ← h₂]
    exact hD.curvatureTensor_apply _ hfx hV₁ hV₂
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) IM γ θ := by
    rw [show γ = (A.trivAt b).fiberInclusionMap hb ∘ c by
      rw [(A.trivAt b).coe_fiberInclusionMap hb, hγ_def, comp_def]]
    exact ((A.trivAt b).mdifferentiable_fiberInclusionMap (hA.mdifferentiable_trivAt (by simp) b)
      hb (c θ)).comp θ hc
  -- The derivative of the cylinder in `θ` is the velocity of `γ`.
  have hΘ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IM (fun p : ℝ × ℝ × ℝ ↦ γ p.2.2) (s, t, θ) (0, 0, 1) =
      Manifold.curveVelocity IM γ θ := by
    have hℓ : HasDerivAt (fun θ' : ℝ ↦ (s, t, θ')) ((0, 0, 1) : ℝ × ℝ × ℝ) θ :=
      (hasDerivAt_const θ s).prodMk ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
    exact ((hγ.comp (s, t, θ)
      ((by fun_prop : Differentiable ℝ fun p : ℝ × ℝ × ℝ ↦ p.2.2) (s, t, θ)).mdifferentiableAt
      ).curveVelocity_comp_mfderiv hℓ).symm
  have hp : proj (γ θ) = b := (A.trivAt b).proj_symm_apply' hb
  -- `∂_θC` is vertical: `proj ∘ γ` is constant.
  have hv : Manifold.curveVelocity IM γ θ ∈ (mfderiv IM IB proj (γ θ)).ker := by
    simpa [Manifold.curveVelocityWithin_univ] using
      Manifold.mfderiv_curveVelocityWithin_eq_zero_of_eqOn (I := IM) (J := IB) (f := proj)
        (s := univ) (y := b) (fun θ' _ ↦ (A.trivAt b).proj_symm_apply' hb) (mem_univ θ)
  -- The fibre coordinate of `e` sends `∂_θC` to the velocity of `c`.
  have hsnd : mfderiv IM IF (fun z ↦ (A.trivAt b z).2) (γ θ) (Manifold.curveVelocity IM γ θ) =
      Manifold.curveVelocity IF c θ := by
    have h := Manifold.curveVelocity_map
      ((hA.contMDiffAt_snd_trivAt (b := b) (x := γ θ) (by rw [hp]; exact hb)).mdifferentiableAt
        (by simp)) hγ
    rw [show (fun z ↦ (A.trivAt b z).2) ∘ γ = c from
        funext fun θ' ↦ by rw [comp_apply, hγ_def, (A.trivAt b).apply_symm_apply' hb]] at h
    exact h.symm
  rw [chartDiscCurvatureIntegrand_apply]
  rw [hW, hW,
    key _ (by rw [hC]; exact hp), hC, hΘ,
    hD.apply_curvature_eq_apply_curvatureIn (by simp) hA hτ hb ((hV₁ b).of_le (by simp))
      ((hV₂ b).of_le (by simp)) (c θ) hv, hsnd]

/-- **The integral of the curvature integrand at radius `0`.** In the setting of
`chartDiscCurvatureIntegrand_zero`, for `c` differentiable, the integral
over `θ ∈ [0, 1]` of the value of `τ` at `C (s, t, θ)` on `Ω(W₁, W₂)` and `∂_θC` is the line
integral along `c` from `0` to `1` of the contraction `ι_X σ` of `σ` with the curvature read in
the chart `e = A.trivAt b`, `X = hD.curvatureIn IF e b V₁ V₂`. -/
theorem integral_chartDiscCurvatureIntegrand_zero
    {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ)
    (hA : A.IsContMDiff ∞ IB IF IM) {w₁ w₂ : EB} {V₁ V₂ : Π b : B, TangentSpace IB b}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (h₁ : V₁ b = w₁) (h₂ : V₂ b = w₂)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) IF c) (s t : ℝ) :
    ∫ θ in 0..1,
        hD.chartDiscCurvatureIntegrand τ hA.contMDiff_proj (A.trivAt b) c b w₁ w₂ 0 s t θ =
      pathIntegral (RoughForm.interior (hD.curvatureIn IF (A.trivAt b) b V₁ V₂) σ.val) c 0 1 := by
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [chartDiscCurvatureIntegrand_zero hτ hA hV₁ hV₂ h₁ h₂ (hc θ),
    RoughForm.interior_apply, ← Matrix.vec_single_eq_const]

end ChartDiscZero

end IsEhresmannConnection

end TauCeti

end

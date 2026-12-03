/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelConnection
public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import Mathlib.Algebra.Order.Star.Real
import SymplecticGeometry.Analysis.Normed.Module.Ball.Pointwise
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.LocalSection
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Basic
import SymplecticGeometry.Geometry.Symplectic.Liouville.RadialPrimitive
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import SymplecticGeometry.Topology.FiberBundle.Circle

/-!
# Rescaled unitary charts

Over a chart `χ` that pulls `stdForm ι` back to `σ`, a principal `Circle`-bundle with a connection
form `α` of curvature `-2π σ` has, over any open star-convex subset `s` of the target, a section
in which `α` read in `χ` is the model form `stdConnectionForm ι` of
`AsymptoticallyHolomorphic/ModelConnection.lean`. Starting from a section `τ₀` smooth on the
image `χ⁻¹ '' s`, the reading of `τ₀^* α` in `χ` has exterior derivative `-2π ω₀` on `s`, since the
curvature is `d (τ₀^* α)` and the inverse of `χ` pulls `σ` back to `ω₀`
(`TauCeti.SmoothTwoForm.mpullback_symm_apply_eq_constSmooth`). The gauge lemma
`SymplecticGeometry.exists_contDiffOn_add_mextDeriv_eq_stdConnectionForm` gives `θ` on `s` with
that reading plus `dθ` equal to the model, and rotating `τ₀` by `exp (i θ ∘ χ)` adds `d (θ ∘ χ)`
to `τ₀^* α`
(`SymplecticGeometry.IsCircleConnectionForm.mpullback_apply_op_circleExp_smul_eq_mextDeriv_add`).

The structure `RescaledUnitaryCharts P σ J α ι k₀ ρ₀` collects, for every power `k ≥ k₀` and
every point `x`, a chart centred at `x` whose target contains the ball of radius `ρ₀ * √k`, which
pulls `stdForm ι` back to `2π k σ`, and a section of `P` over the image of that ball in which `k`
times the pull-back of `α`, read in the chart, is `-λ₀`, for `λ₀ = (stdForm ι).radialPrimitive`
the radial primitive `λ₀(z)(v) = ω₀(z, v) / 2` of `ω₀`, so that its exterior derivative is `-ω₀`
(`TauCeti.SymplecticForm.mextDeriv_radialPrimitive`). On that ball, `J` read in these charts
differs from `stdComplexStructure ι` by at most a constant times `k^{-1/2} ‖z‖` at `z`, and its
derivatives of order `r ≥ 1` are `O(k^{-1/2})`, with constants that do not depend on `k` or `x`.
They exist on a compact manifold (`SymplecticGeometry.exists_rescaledUnitaryCharts`): take centred
Darboux charts whose sources lie in base sets of trivializations of `P`, rescale them by
`√(2π k)`, and rotate the preferred local sections of `P` into frames with the model connection
form over the balls of radius `D.radius`. The frames do not depend on `k`, since rescaling the
chart by `c` multiplies the model form read in it by `c⁻²`
(`SymplecticGeometry.CenteredDarbouxCharts.mpullback_rescaledChart_symm_apply` and
`TauCeti.SymplecticForm.mpullback_const_smul_radialPrimitive`, in
`SymplecticGeometry.Geometry.Symplectic.Liouville.RadialPrimitive`). The construction follows
Auroux's local normalization of the charts for `k Ω` [Auroux2002, Lemma 1].

In these charts the quadratic form `2π k σ(v, J v)`, which for `J` compatible with `σ` is `2π k`
times the square of the `g_J`-norm of `v`, is close to `‖u‖ ^ 2`, `u` the image of `v` under the
derivative of the chart: since `ω₀(u, J₀ u) = ‖u‖ ^ 2`, the two differ by at most
`bound 1 * ‖z‖ / √k * ‖u‖ ^ 2` at a point with image `z`, so on the ball of radius `ρ₁ * √k`, for
`ρ₁ ≤ ρ₀` with `|bound 1| * ρ₁ ≤ 1 / 2`, the form lies between `‖u‖ ^ 2 / 2` and `3 / 2 * ‖u‖ ^ 2`.

## Main definitions

* `SymplecticGeometry.RescaledUnitaryCharts`: for every large power `k` and every point, a chart
  centred there, rescaled so that it pulls `stdForm ι` back to `2π k σ`, with a frame of `P` in
  which the connection form read in the chart is the model, and bounds on `J` read in it.
* `SymplecticGeometry.RescaledUnitaryCharts.IsComparisonRadius`: a radius `ρ₁` such that, at
  every point of the source of `D.chart k x` whose image lies in the ball of radius `ρ₁ * √k`,
  `2π k σ(v, J v)` lies between `‖u‖ ^ 2 / 2` and `3 / 2 * ‖u‖ ^ 2` for every tangent vector
  `v`, `u` the image of `v` under the derivative of the chart.

## Main results

* `SymplecticGeometry.IsCircleConnectionForm.exists_mpullback_symm_mpullback_eq_stdConnectionForm`:
  over an open star-convex subset of the target of a Darboux chart, a section of the circle bundle
  in which the connection form read in the chart is the model.
* `SymplecticGeometry.exists_rescaledUnitaryCharts`: rescaled unitary charts exist on a compact
  manifold with a two-form `σ`, a compatible almost complex structure, and a connection form
  of curvature `-2π σ`.
* `SymplecticGeometry.RescaledUnitaryCharts.abs_eval₂_apply_sub_norm_sq_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_forall_isComparisonRadius`: `2π k σ(v, J v)`
  is `‖u‖ ^ 2` up to `bound 1 * ‖z‖ / √k * ‖u‖ ^ 2`, `u` the image of `v` in the chart, and some
  `ρ₁ ≤ ρ₀` is a comparison radius for every `k ≥ k₀` and every point.
* `SymplecticGeometry.RescaledUnitaryCharts.sqrt_eval₂_apply_le`: hence
  `√(σ(v, J v)) ≤ (2π k)^(-1/2) (1 + max (bound 1) 0 * ‖z‖ / √k) ‖u‖` on the ball of radius
  `ρ₀ * √k`; `SymplecticGeometry.RescaledUnitaryCharts.sqrt_eval₂_mfderiv_chart_symm_apply_le`
  is the same bound for the image of `u` under the derivative of the inverse chart, and
  `SymplecticGeometry.RescaledUnitaryCharts.norm_chartPushforward_sub_le` bounds `J_z - J₀` by
  `max (bound 1) 0 * ‖z‖ / √k`, so by `max (bound 1) 0 * k ^ (-1/2)` where `‖z‖ ≤ 1`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_chartPushforward_sub_le_of_norm_le_one`), and
  `SymplecticGeometry.RescaledUnitaryCharts.norm_fderiv_chartPushforward_le` bounds the derivative
  of `J_z` by `bound 1 / √k`, so at the centre by `bound 1 * k ^ (-1/2)`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_fderiv_chartPushforward_zero_le`), and there
  by `max (bound 1) 0` for every `k ≠ 0`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_fderiv_chartPushforward_zero_le_max_bound`).
* `SymplecticGeometry.RescaledUnitaryCharts.isSymplecticBallEmbedding_chart_symm_smul`: the
  inverse of the chart centred at `x`, precomposed with the dilation by `√(2π k)`, is a symplectic
  embedding of the closed ball of radius `δ` into `(M, σ)` when `√(2π k) δ < ρ₀ √k`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 2.5, 2.7, 3.2 and 7.4.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Lemma 1.
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.SymplecticForm Metric

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]

/-! ### Frames in which the connection form is the model -/

section ModelFrame

open Bundle MulOpposite

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

/-- **A frame with the model connection form over a Darboux set.** Let `α` be a connection form on
a principal `Circle`-bundle `P` over a boundaryless manifold `M`, with curvature `-2π σ`, and let
`χ` be a chart of `M` into `StdSpace ι` that pulls `stdForm ι` back to `σ` on its source. Let `s`
be an open subset of the target of `χ`, star-convex with respect to some point, such as a ball,
and `τ₀` a section of `P` that is smooth on `χ⁻¹ '' s`. Then there is a section `τ` of `P`,
smooth on `χ⁻¹ '' s`, such that `χ⁻¹^* (τ^* α)` is the model connection form
`stdConnectionForm ι` at every point of `s`.

The section is `τ₀ · exp (i θ ∘ χ)`, where `θ` is a primitive on `s` of the difference between the
model and `χ⁻¹^* (τ₀^* α)`, two forms whose exterior derivative on `s` is `-2π` times the
constant form `stdForm ι`. -/
theorem IsCircleConnectionForm.exists_mpullback_symm_mpullback_eq_stdConnectionForm
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm I M}
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
    (χ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞)
    (hχ : ∀ x ∈ χ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdForm ι (mvfderiv I χ x v) (mvfderiv I χ x w))
    {s : Set (StdSpace ι)} {z₀ : StdSpace ι} (hs : StarConvex ℝ z₀ s) (hso : IsOpen s)
    (hsχ : s ⊆ χ.target) {τ₀ : ∀ x, P x}
    (hτ₀ : ContMDiffOn I (I.prod (𝓡 1)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ₀ x⟩) (χ.symm '' s)) :
    ∃ τ : ∀ x, P x, ContMDiffOn I (I.prod (𝓡 1)) ∞
        (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ x⟩) (χ.symm '' s) ∧
      ∀ z ∈ s, mpullback 𝓘(ℝ, StdSpace ι) I χ.symm (mpullback I (I.prod (𝓡 1))
          (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ x⟩) α.val) z =
        (stdConnectionForm ι).val z := by
  set t₀ := fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ₀ x⟩
  -- The connection form read in `χ` through `τ₀`.
  set β := mpullback 𝓘(ℝ, StdSpace ι) I χ.symm (mpullback I (I.prod (𝓡 1)) t₀ α.val)
  have hχs {z} (hz : z ∈ χ.target) : ContMDiffAt 𝓘(ℝ, StdSpace ι) I ∞ χ.symm z :=
    χ.symm.contMDiffAt hz
  have hU : IsOpen (χ.symm '' s) :=
    χ.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target hso hsχ
  have ht₀ {z} (hz : z ∈ s) : ContMDiffAt I (I.prod (𝓡 1)) ∞ t₀ (χ.symm z) :=
    hτ₀.contMDiffAt (hU.mem_nhds ⟨z, hz, rfl⟩)
  have hα₀ {z} (hz : z ∈ s) :=
    (α.isSmoothForm.contMDiff _).mpullback_form (ht₀ hz) le_rfl
  have hβ : ContDiffOn ℝ (E := StdSpace ι) (F := StdSpace ι [⋀^Fin 1]→L[ℝ] ℝ) (⊤ : ℕ∞) β s :=
    fun z hz ↦ (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      ((hα₀ hz).mpullback_form (hχs (hsχ hz)) le_rfl).contMDiffWithinAt).mono
        (Set.subset_univ s)
  -- `dβ` is the curvature read in `χ`, that is `-2π ω₀`.
  have hdβ : ∀ z ∈ s, mextDeriv β z = (-(2 * Real.pi) • (stdForm ι).constSmooth).val z := by
    intro z hz
    have hz' := hsχ hz
    rw [← mpullback_mextDeriv_at ((hχs hz').of_le (by simp)) ((hα₀ hz).of_le (by simp)),
      mpullback_apply_congr (hα.curvature_apply_eq_mextDeriv_mpullback (ht₀ hz)).symm, hασ,
      SetLike.val_smul, mpullback_smul, Pi.smul_apply,
      SmoothTwoForm.mpullback_symm_apply_eq_constSmooth hχ hz', SmoothBundleForm.smul_apply]
  obtain ⟨θ, hθ, hθβ⟩ :=
    exists_contDiffOn_add_mextDeriv_eq_stdConnectionForm hs hso le_top hβ hdβ
  have hθ' : ContDiffOn ℝ ∞ θ s := by simpa using hθ
  have hsrc : χ.symm '' s ⊆ χ.source :=
    Set.image_subset_iff.2 fun z hz ↦ χ.map_target (hsχ hz)
  have hθχ : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ θ (χ x)) (χ.symm '' s) :=
    hθ'.contMDiffOn.comp (χ.contMDiffOn.mono hsrc) (by
      rintro _ ⟨z, hz, rfl⟩
      simpa [χ.toPartialEquiv.right_inv (hsχ hz)] using hz)
  refine ⟨fun x ↦ op (Circle.exp (θ (χ x))) • τ₀ x,
    hτ₀.totalSpaceMk_smul (contMDiff_circleExp.comp_contMDiffOn hθχ), fun z hz ↦ ?_⟩
  have hz' := hsχ hz
  have hθχz : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ θ (χ x)) (χ.symm z) := by
    have hθz : ContMDiffAt 𝓘(ℝ, StdSpace ι) 𝓘(ℝ) ∞ θ (χ (χ.symm z)) := by
      rw [show χ (χ.symm z) = z from χ.right_inv hz']
      exact (hθ'.contDiffAt (hso.mem_nhds hz)).contMDiffAt
    exact hθz.comp (χ.symm z)
      (χ.contMDiffAt (χ.map_target hz'))
  -- The change of section adds `d (θ ∘ χ)`, which reads as `dθ` in `χ`.
  rw [mpullback_apply_congr (η := mextDeriv (RoughForm.ofFunction I fun x ↦ θ (χ x)) +
      mpullback I (I.prod (𝓡 1)) t₀ α.val)
      (hα.mpullback_apply_op_circleExp_smul_eq_mextDeriv_add (x := χ.symm.toPartialEquiv z)
        hU hτ₀ ⟨z, hz, rfl⟩ (hθχz.of_le (by simp))),
    mpullback_add, Pi.add_apply, mpullback_mextDeriv_ofFunction_apply
      ((hχs hz').mdifferentiableAt (by simp)) (hθχz.mdifferentiableAt (by simp)),
    add_comm, ← hθβ z hz]
  congr 1
  refine mextDeriv_congr_of_eventuallyEq ?_
  filter_upwards [χ.open_target.mem_nhds hz'] with y hy
  ext v
  rw [RoughForm.ofFunction_apply, RoughForm.ofFunction_apply, Function.comp_apply]
  exact congrArg θ (χ.right_inv hy)

end ModelFrame

/-! ### Rescaled unitary charts -/

section RescaledUnitaryCharts

open Bundle MulOpposite

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

variable (P) in
/-- Rescaled unitary charts for a two-form `σ`, an almost complex structure `J` and a one-form
`α` on the total space of a principal `Circle`-bundle `P`, from the power `k₀` on, with radius
`ρ₀`. For every `k ≥ k₀` and every point `x`, they give a chart `chart k x` of `M` into
`StdSpace ι` and a local section `frame k x` of `P`, such that:
* the chart sends `x` to `0`, and its target contains the ball `B` of radius `ρ₀ * √k`
  about `0`;
* it pulls `stdForm ι` back to `2π k σ` on its source;
* it reads `J` at `0` as `stdComplexStructure ι`;
* the section is smooth over the image of `B`, and on `B` the form `k α`, pulled back along the
  section and read in the chart, is the model `-λ₀`, minus the radial primitive
  `λ₀ = (stdForm ι).radialPrimitive`, `λ₀(z)(v) = ω₀(z, v) / 2`, whose exterior derivative is
  `ω₀` (`TauCeti.SymplecticForm.mextDeriv_radialPrimitive`). For a connection form `α`,
  `powerConnection α k` reads in the frame `[frame k x, 1]` of `PowerBundle P k` as
  `d + i k (frame k x)^* α` (`SymplecticGeometry.powerConnection_apply_frame`), so its connection
  form read in the chart is `i` times this model;
* on `B`, `J` read in the chart differs from `stdComplexStructure ι` by at most
  `bound 1 * ‖z‖ / √k` at `z`, and its derivatives of order `r ≥ 1` are at most
  `bound r / √k`.

The constants `bound r` depend neither on `k` nor on `x`. -/
@[ext]
structure RescaledUnitaryCharts (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (ι : Type*) [Fintype ι]
    (k₀ : ℕ) (ρ₀ : ℝ) where
  /-- The chart centred at `x` for the power `k`. -/
  chart : ℕ → M → PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞
  /-- The local section of `P` over the chart centred at `x` for the power `k`. -/
  frame : ℕ → M → ∀ y, P y
  /-- The bounds on `J` read in the charts. -/
  bound : ℕ → ℝ
  mem_source {k : ℕ} (hk : k₀ ≤ k) (x : M) : x ∈ (chart k x).source
  apply_self {k : ℕ} (hk : k₀ ≤ k) (x : M) : chart k x x = 0
  ball_subset_target {k : ℕ} (hk : k₀ ≤ k) (x : M) : ball 0 (ρ₀ * √k) ⊆ (chart k x).target
  eval₂_eq {k : ℕ} (hk : k₀ ≤ k) (x : M) : ∀ y ∈ (chart k x).source, ∀ v w : TangentSpace I y,
    2 * Real.pi * k * σ.eval₂ y v w =
      stdForm ι (mvfderiv I (chart k x) y v) (mvfderiv I (chart k x) y w)
  chartPushforward_zero {k : ℕ} (hk : k₀ ≤ k) (x : M) (w : StdSpace ι) :
    J.chartPushforward (chart k x).toOpenPartialHomeomorph 0 w = stdComplexStructure ι w
  contMDiffOn_frame {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    ContMDiffOn I (I.prod (𝓡 1)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, frame k x y⟩)
      ((chart k x).symm '' ball 0 (ρ₀ * √k))
  connectionForm_eq_model {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    ∀ z ∈ ball (0 : StdSpace ι) (ρ₀ * √k), ∀ v : StdSpace ι,
      k * mpullback 𝓘(ℝ, StdSpace ι) I (chart k x).symm (mpullback I (I.prod (𝓡 1))
          (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, frame k x y⟩) α.val) z ![v] =
        -(stdForm ι).radialPrimitive.val z ![v]
  jStruct_sub_le {k : ℕ} (hk : k₀ ≤ k) (x : M) : ∀ z ∈ ball (0 : StdSpace ι) (ρ₀ * √k),
    ‖J.chartPushforward (chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ ≤
      bound 1 * (√k)⁻¹ * ‖z‖
  iteratedFDeriv_jStruct_le {k : ℕ} (hk : k₀ ≤ k) {r : ℕ} (hr : r ≠ 0) (x : M) :
    ∀ z ∈ ball (0 : StdSpace ι) (ρ₀ * √k),
      ‖iteratedFDeriv ℝ r (J.chartPushforward (chart k x).toOpenPartialHomeomorph) z‖ ≤
        bound r * (√k)⁻¹

/-- The scale `√(2π k)` as a unit, for `k ≥ 1`. -/
private theorem exists_unit_eq_sqrt (k : ℕ) : ∃ u : ℝˣ, 1 ≤ k → (u : ℝ) = √(2 * Real.pi * k) := by
  by_cases hk : 1 ≤ k
  · refine ⟨Units.mk0 _ (Real.sqrt_ne_zero'.2 (by positivity)), fun _ ↦ rfl⟩
  · exact ⟨1, fun h ↦ absurd h hk⟩

/-- **Existence of rescaled unitary charts.** On a compact boundaryless manifold `M` of dimension
`2 * card ι`, with a two-form `σ`, a smooth almost complex structure `J` compatible with `σ`,
and a connection form `α` on a principal `Circle`-bundle `P` with curvature `-2π σ`, there are
rescaled unitary charts from the power `1` on, for some radius `ρ₀ > 0`.

They are the centred Darboux charts of
`SymplecticGeometry.exists_centeredDarbouxCharts_source_subset`, with sources inside base sets of
trivializations of `P`, rescaled by `√(2π k)`; the frames are local sections of `P` rotated so that
`α` reads as the model connection form
(`SymplecticGeometry.IsCircleConnectionForm.exists_mpullback_symm_mpullback_eq_stdConnectionForm`).
`σ` need not be assumed closed: it is `-(2π)⁻¹` times the curvature, which is closed.
-/
theorem exists_rescaledUnitaryCharts [FiniteDimensional ℝ E] [CompactSpace M]
    (hE : Module.finrank ℝ E = 2 * Fintype.card ι)
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} (hJ : σ.Compatible J)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ) :
    ∃ ρ₀ > 0, Nonempty (RescaledUnitaryCharts P σ J α ι 1 ρ₀) := by
  classical
  have hπ : 0 < 2 * Real.pi := by positivity
  -- `σ` is closed, as `-2π` times it is the curvature.
  have hσ : σ.IsClosed := hα.isClosed_of_curvature_eq_smul (neg_ne_zero.2 hπ.ne') hασ
  -- Centred Darboux charts whose sources lie in base sets of trivializations of `P`.
  obtain ⟨D, c, hc⟩ := exists_centeredDarbouxCharts_source_subset hE hσ hJ
    (U := fun p ↦ (trivializationAt Circle P p).baseSet) fun p ↦
      (trivializationAt Circle P p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt Circle P p)
  -- The frames over the balls of radius `D.radius` in the charts, rotated from the preferred
  -- local sections of `P`, which are smooth on the base sets.
  have hsec (x : M) : ContMDiffOn I (I.prod (𝓡 1)) ∞ (fun y ↦ ManifoldTotalSpace.homeomorph
      Circle P ⟨y, TauCeti.PrincipalBundle.localSection Circle P (c x) y⟩)
      ((D.chart x).symm '' ball 0 D.radius) := by
    have h := TauCeti.PrincipalBundle.contMDiffOn_preferredSection (G := Circle) (P := P)
      (n := ∞) (IB := I) (IG := 𝓡 1) (c x)
    rw [TauCeti.PrincipalBundle.preferredSection_def] at h
    simp only [TauCeti.PrincipalBundle.localSection_def]
    exact h.mono (Set.image_subset_iff.2 fun z hz ↦
        hc x ((D.chart x).map_target (D.ball_subset_target x hz)))
  have hframe (x : M) := hα.exists_mpullback_symm_mpullback_eq_stdConnectionForm hασ (D.chart x)
    (D.eval₂_eq x) ((convex_ball (0 : StdSpace ι) D.radius).starConvex
      (mem_ball_self D.radius_pos)) isOpen_ball (D.ball_subset_target x) (hsec x)
  choose τ hτ hτα using hframe
  choose u hu using exists_unit_eq_sqrt
  set ρ₀ := √(2 * Real.pi) * D.radius
  -- The ball of radius `ρ₀ * √k` is the ball of radius `|u k| * D.radius`.
  have hball {k : ℕ} (hk : 1 ≤ k) : ρ₀ * √k = |(u k : ℝ)| * D.radius := by
    rw [hu k hk, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hπ.le]
    ring
  have hinv {k : ℕ} (hk : 1 ≤ k) : |(u k : ℝ)|⁻¹ = (√(2 * Real.pi))⁻¹ * (√k)⁻¹ := by
    rw [hu k hk, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hπ.le, mul_inv]
  have hsq {k : ℕ} (hk : 1 ≤ k) : (u k : ℝ) ^ 2 = 2 * Real.pi * k := by
    rw [hu k hk, Real.sq_sqrt (by positivity)]
  have hone {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (u k : ℝ) := by
    rw [hu k hk, Real.one_le_sqrt]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.two_le_pi]
  -- A point of the rescaled ball comes from the ball of radius `D.radius`.
  have hmem {k : ℕ} (hk : 1 ≤ k) {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k)) :
      ((u k : ℝ))⁻¹ • z ∈ ball (0 : StdSpace ι) D.radius := by
    rw [hball hk] at hz
    exact (inv_smul_mem_ball_zero_iff (u k).ne_zero).2 (by rwa [Real.norm_eq_abs])
  refine ⟨ρ₀, by have := D.radius_pos; positivity, ⟨{
    chart k x := D.rescaledChart (u k) x
    frame _ x := τ x
    bound r := D.bound r * (√(2 * Real.pi))⁻¹
    mem_source _ x := D.mem_rescaledChart_source _ x
    apply_self _ x := D.rescaledChart_apply_self _ x
    ball_subset_target {k} hk x := by
      rw [hball hk]
      exact D.ball_subset_rescaledChart_target _ x
    eval₂_eq {k} hk x y hy v w := by
      rw [← D.eval₂_rescaledChart _ x y hy v w, hsq hk]
    chartPushforward_zero {k} _ x w := by
      rw [D.chartPushforward_rescaledChart _ x
        (D.ball_subset_rescaledChart_target _ x (mem_ball_self (by
          have := D.radius_pos
          have := abs_pos.2 (u k).ne_zero
          positivity))), smul_zero]
      exact D.chartPushforward_zero x w
    contMDiffOn_frame {k} hk x := (hτ x).mono <| by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hmem hk hz, (D.rescaledChart_symm_apply _ x z).symm⟩
    connectionForm_eq_model {k} hk x z hz v := by
      rw [D.mpullback_rescaledChart_symm_apply _ x _ (D.ball_subset_rescaledChart_target _ x
          (by rwa [← hball hk])), mpullback_apply_congr (hτα x _ (hmem hk hz)),
        stdConnectionForm_def, SetLike.val_smul, mpullback_smul,
        mpullback_const_smul_radialPrimitive, smul_smul, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, inv_pow, hsq hk]
      field_simp
    jStruct_sub_le {k} hk x z hz := by
      have h := D.norm_chartPushforward_rescaledChart_sub_le (u k) x (z := z) (by rwa [← hball hk])
      rwa [hinv hk, ← mul_assoc] at h
    iteratedFDeriv_jStruct_le {k} hk r hr x z hz := by
      have h := D.norm_iteratedFDeriv_chartPushforward_rescaledChart_le_of_one_le (u k) x hr
        (hone hk) (z := z) (by
          rw [← abs_of_pos (zero_lt_one.trans_le (hone hk)), ← hball hk]
          exact hz)
      rwa [← abs_of_pos (zero_lt_one.trans_le (hone hk)), hinv hk, ← mul_assoc] at h }⟩⟩

namespace RescaledUnitaryCharts

omit [I.Boundaryless] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- The inverse of the chart centred at `x` sends the centre `0` to `x`. -/
theorem chart_symm_zero {k : ℕ} (hk : k₀ ≤ k) (x : M) : (D.chart k x).symm 0 = x := by
  rw [← D.apply_self hk x]
  exact (D.chart k x).left_inv (D.mem_source hk x)

/-- The inverse of the partial equivalence underlying the chart centred at `x` sends `0` to `x`.
This is `chart_symm_zero` in the form to which `simp` rewrites `(D.chart k x).symm 0`, by
`PartialDiffeomorph.symm_toPartialEquiv`. -/
theorem chart_toPartialEquiv_symm_zero {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    (D.chart k x).toPartialEquiv.symm 0 = x := by
  rw [← PartialDiffeomorph.symm_toPartialEquiv]
  exact D.chart_symm_zero hk x

/-- For `k₀ ≤ k`, at the centre `0`, the structure `J` pushed forward by the chart centred at
`x` is `J₀`. -/
theorem chartPushforward_zero_eq {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    J.chartPushforward (D.chart k x).toOpenPartialHomeomorph 0 = stdComplexStructureCLM ι :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [D.chartPushforward_zero hk x w, stdComplexStructureCLM_apply]

/-- For `r ≤ ρ₀ * √k`, the ball of radius `r` about `0` lies in the target of the chart centred
at `x`. -/
theorem ball_subset_target_of_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr : r ≤ ρ₀ * √k) :
    ball 0 r ⊆ (D.chart k x).target :=
  (ball_subset_ball hr).trans (D.ball_subset_target hk x)

/-- For `r ≤ ρ₀ * √k`, the image of the ball of radius `r` under the inverse of the chart centred
at `x` is open. -/
theorem isOpen_image_symm_ball {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr : r ≤ ρ₀ * √k) :
    IsOpen ((D.chart k x).symm '' ball 0 r) :=
  (D.chart k x).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target isOpen_ball
    (D.ball_subset_target_of_le hk x hr)

/-- For `0 < r ≤ ρ₀ * √k`, the image of the ball of radius `r` under the inverse of the chart
centred at `x` is a neighbourhood of `x`. -/
theorem image_symm_ball_mem_nhds {k : ℕ} (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ ρ₀ * √k) : (D.chart k x).symm '' ball 0 r ∈ 𝓝 x :=
  (D.isOpen_image_symm_ball hk x hr).mem_nhds ⟨0, mem_ball_self hr₀, D.chart_symm_zero hk x⟩

/-- The centre `0` lies in the target of the chart centred at `x`. -/
theorem zero_mem_chart_target {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    (0 : StdSpace ι) ∈ (D.chart k x).target := by
  rw [← D.apply_self hk x]
  exact (D.chart k x).map_source (D.mem_source hk x)

/-- For `ρ₀ > 0` and `k ≠ 0`, the centre `0` lies in the ball of radius `ρ₀ * √k`. -/
theorem zero_mem_ball (hρ₀ : 0 < ρ₀) {k : ℕ} (hk0 : k ≠ 0) :
    (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) :=
  mem_ball_self (mul_pos hρ₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0))))

/-- If `ρ₁ ≤ ρ₀` and `‖z‖ < ρ₁ * √k`, `z` is in `ball 0 (ρᵢ * √k)` for `i = 0, 1` and the target. -/
theorem mem_ball_and_mem_chart_target_of_norm_lt {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (x : M) {z : StdSpace ι} (hz : ‖z‖ < ρ₁ * √k) :
    z ∈ ball 0 (ρ₁ * √k) ∧ z ∈ ball 0 (ρ₀ * √k) ∧ z ∈ (D.chart k x).target :=
  have h := mem_ball_zero_iff.2 hz; ⟨h, by grw [hρ₁] at h; exact ⟨h, D.ball_subset_target hk x h⟩⟩

/-- At the centre, the derivative of the inverse of the chart centred at `x` inverts the
derivative of the chart: it sends the image of a tangent vector `v` at `x` back to `v`. -/
theorem mfderiv_chart_symm_zero_apply_mvfderiv_apply {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm 0 (mvfderiv I (D.chart k x) x v) = v := by
  have h := (D.chart k x).mfderiv_symm_apply_mvfderiv_apply (by simp) (D.mem_source hk x) v
  rwa [D.apply_self hk x] at h

/-- The inverse of the chart centred at `x` sends a compact subset of the ball of radius
`ρ₀ * √k` to a compact subset of `M`. -/
theorem isCompact_chart_symm_image {k : ℕ} (hk : k₀ ≤ k) (x : M) {K : Set (StdSpace ι)}
    (hK : IsCompact K) (hKB : K ⊆ ball 0 (ρ₀ * √k)) : IsCompact ((D.chart k x).symm '' K) :=
  hK.image_of_continuousOn ((D.chart k x).toOpenPartialHomeomorph.continuousOn_symm.mono
    (hKB.trans (D.ball_subset_target hk x)))

/-- In a Hausdorff `M`, for `r < ρ₀ * √k`, the inverse of the chart centred at `x` sends the
closed ball of radius `r` to a closed subset of `M`. -/
theorem isClosed_chart_symm_image_closedBall [T2Space M] {k : ℕ} (hk : k₀ ≤ k) (x : M)
    {r : ℝ} (hr : r < ρ₀ * √k) :
    IsClosed ((D.chart k x).symm '' closedBall (0 : StdSpace ι) r) :=
  (D.isCompact_chart_symm_image hk x (isCompact_closedBall 0 r)
    (closedBall_subset_ball hr)).isClosed

/-- **Rescaled unitary charts are Darboux up to scale.** For rescaled unitary charts `D`, a power
`k ≥ max k₀ 1` and a radius `δ` with `√(2π k) δ < ρ₀ √k`, the map
`z ↦ (D.chart k x)⁻¹ (√(2π k) • z)` is a symplectic embedding of the closed ball of radius `δ`
into `(M, σ)`: since the chart pulls `ω₀` back to `2π k σ`, its composite with the dilation by
`(2π k)^(-1/2)` pulls `ω₀` back to `σ`. -/
theorem isSymplecticBallEmbedding_chart_symm_smul
    {n : ℕ} (D : RescaledUnitaryCharts P σ J α (Fin n) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk₁ : 1 ≤ k)
    (x : M) {δ : ℝ} (hδ : √(2 * Real.pi * k) * δ < ρ₀ * √k) :
    IsSymplecticBallEmbedding σ δ fun z ↦ (D.chart k x).symm (√(2 * Real.pi * k) • z) := by
  set c := √(2 * Real.pi * k)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * Real.pi * k := Real.sq_sqrt (by positivity)
  -- The chart followed by the dilation by `c⁻¹`, which pulls `ω₀` back to `σ`.
  set χ := (D.chart k x).transAffine 0 (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')⁻¹)
  have hsymm : ⇑χ.symm = fun z ↦ (D.chart k x).symm (c • z) := funext fun z ↦ by
    rw [PartialDiffeomorph.transAffine_symm_apply, ContinuousLinearEquiv.smulLeft_symm_apply,
      inv_inv, add_zero, Units.smul_def, Units.val_mk0]
  have hχ : ∀ y ∈ χ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = stdForm (Fin n) (mvfderiv I χ y v) (mvfderiv I χ y w) := by
    intro y hy v w
    rw [PartialDiffeomorph.transAffine_source] at hy
    rw [PartialDiffeomorph.mvfderiv_transAffine]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ← D.eval₂_eq hk x y hy v w]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← hc2]
    field_simp
  have hball : closedBall (0 : StdSpace (Fin n)) δ ⊆ χ.target := fun z hz ↦ by
    rw [PartialDiffeomorph.mem_transAffine_target_iff]
    refine D.ball_subset_target hk x (mem_ball_zero_iff.2 ?_)
    simp only [ContinuousLinearEquiv.smulLeft_symm_apply, inv_inv, Units.smul_def,
      Units.val_mk0, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hc.le).trans_lt hδ
  rw [← hsymm]
  exact χ.isSymplecticBallEmbedding_symm hχ hball

/-- At a point `y` whose image `z` under the chart `D.chart k x` lies in the ball of radius
`ρ₀ * √k`, the quadratic form `2π k σ(v, J v)` of a tangent vector `v` at `y` differs from
`‖u‖ ^ 2`, for `u` the image of `v` under the derivative of the chart, by at most
`D.bound 1 * ‖z‖ / √k` times `‖u‖ ^ 2`. -/
theorem abs_eval₂_apply_sub_norm_sq_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {y : M}
    (hy : y ∈ (D.chart k x).source) (hyB : D.chart k x y ∈ ball 0 (ρ₀ * √k))
    (v : TangentSpace I y) :
    |2 * Real.pi * k * σ.eval₂ y v (J y v) - ‖mvfderiv I (D.chart k x) y v‖ ^ 2| ≤
      D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ * ‖mvfderiv I (D.chart k x) y v‖ ^ 2 := by
  set A := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph (D.chart k x y) -
    stdComplexStructureCLM ι
  have hJv : mvfderiv I (D.chart k x) y (J y v) =
      stdComplexStructure ι (mvfderiv I (D.chart k x) y v) + A (mvfderiv I (D.chart k x) y v) := by
    rw [← J.chartPushforward_apply_mvfderiv (D.chart k x) hy v]
    simp only [A, sub_apply, stdComplexStructureCLM_apply, add_sub_cancel]
  rw [D.eval₂_eq hk x y hy, hJv]
  set u := mvfderiv I (D.chart k x) y v
  have hsplit : stdForm ι u (stdComplexStructure ι u + A u) = ‖u‖ ^ 2 + stdForm ι u (A u) := by
    simp only [map_add, stdForm_apply_stdComplexStructure, real_inner_self_eq_norm_sq]
  rw [hsplit, add_sub_cancel_left]
  calc |stdForm ι u (A u)| ≤ ‖u‖ * ‖A u‖ := abs_stdForm_apply_le u (A u)
    _ ≤ ‖u‖ * ((D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖) * ‖u‖) := by
        gcongr
        exact A.le_of_opNorm_le (D.jStruct_sub_le hk x _ hyB) u
    _ = D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ * ‖u‖ ^ 2 := by ring

/-- At a point `y` whose image `z` under the chart `D.chart k x` lies in the ball of radius
`ρ₀ * √k`, the square root of `σ(v, J v)` for a tangent vector `v` at `y` is at most
`(2π k)^(-1/2) (1 + C ‖z‖ / √k) ‖u‖`, for `u` the image of `v` under the derivative of the chart
and `C = max (D.bound 1) 0`. -/
theorem sqrt_eval₂_apply_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {y : M}
    (hy : y ∈ (D.chart k x).source) (hyB : D.chart k x y ∈ ball 0 (ρ₀ * √k))
    (v : TangentSpace I y) :
    √(σ.eval₂ y v (J y v)) ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      ((1 + max (D.bound 1) 0 * ‖D.chart k x y‖ / √k) * ‖mvfderiv I (D.chart k x) y v‖) := by
  set u := mvfderiv I (D.chart k x) y v
  set t := max (D.bound 1) 0 * ‖D.chart k x y‖ / √k
  set p := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  have hkpos : (0 : ℝ) < k := by
    have h0 : 0 < ρ₀ * √k := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hyB)
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), mul_zero] at h0
    exact lt_irrefl 0 h0
  have ht : 0 ≤ t := by positivity
  have hbt : D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ ≤ t := by
    simp only [t, div_eq_mul_inv, mul_right_comm _ (√(k : ℝ))⁻¹]
    gcongr
    exact le_max_left _ _
  have hsq : p ^ 2 * (2 * Real.pi * k) = 1 := by
    simp only [p]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2 * Real.pi * k),
      ← Real.rpow_add_one (by positivity : (2 * Real.pi * k : ℝ) ≠ 0)]
    norm_num
  have hle : 2 * Real.pi * k * σ.eval₂ y v (J y v) ≤ (1 + t) ^ 2 * ‖u‖ ^ 2 := by
    have := (abs_le.1 (D.abs_eval₂_apply_sub_norm_sq_le hk x hy hyB v)).2
    have : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
    have : D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ * ‖u‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg ‖u‖]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc σ.eval₂ y v (J y v) = p ^ 2 * (2 * Real.pi * k * σ.eval₂ y v (J y v)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ ≤ p ^ 2 * ((1 + t) ^ 2 * ‖u‖ ^ 2) := by gcongr
    _ = (p * ((1 + t) * ‖u‖)) ^ 2 := by ring

/-- On the ball of radius `ρ₀ * √k`, the structure `J_z` pushed forward by the chart centred at
`x` differs from the standard structure `J₀` by at most `C ‖z‖ / √k` in operator norm, for
`C = max (D.bound 1) 0`. -/
theorem norm_chartPushforward_sub_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) :
    ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ ≤
      max (D.bound 1) 0 * ‖z‖ / √k := by
  refine (D.jStruct_sub_le hk x z hz).trans ?_
  simp only [div_eq_mul_inv, mul_right_comm _ (√(k : ℝ))⁻¹]
  gcongr
  exact le_max_left _ _

/-- For `‖z‖ ≤ 1`, the distortion `max (D.bound 1) 0 * ‖z‖ / √k` of the chart at `z` is at most
`max (D.bound 1) 0 * k ^ (-1/2)`. -/
theorem max_bound_mul_norm_div_sqrt_le_of_norm_le_one {k : ℕ} {z : StdSpace ι} (hz : ‖z‖ ≤ 1) :
    max (D.bound 1) 0 * ‖z‖ / √k ≤ max (D.bound 1) 0 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [← Real.inv_sqrt_eq_rpow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (le_max_right _ _) hz)
    (Real.sqrt_nonneg _)

/-- At a point `z` of norm at most `1` of the ball of radius `ρ₀ * √k`, the structure `J_z` pushed
forward by the chart centred at `x` differs from the standard structure `J₀` by at most
`C * k ^ (-1/2)` in operator norm, for `C = max (D.bound 1) 0`. -/
theorem norm_chartPushforward_sub_le_of_norm_le_one {k : ℕ} (hk : k₀ ≤ k) (x : M)
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hz₁ : ‖z‖ ≤ 1) :
    ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ ≤
      max (D.bound 1) 0 * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  (D.norm_chartPushforward_sub_le hk x hz).trans
    (D.max_bound_mul_norm_div_sqrt_le_of_norm_le_one hz₁)

/-- For `‖z‖ ≤ 1` and `max (D.bound 1) 0 * k ^ (-1/2) < 1 / 2`, the distortion
`t = max (D.bound 1) 0 * ‖z‖ / √k` at `z` of the chart, which bounds `J_z - J₀` on the ball of
radius `ρ₀ * √k` (`SymplecticGeometry.RescaledUnitaryCharts.norm_chartPushforward_sub_le`),
satisfies `t < 1 / 2` and `√((1 + t) / (1 - t)) ≤ 2`. -/
theorem lt_half_and_sqrt_le_two_of_norm_le_one {k : ℕ} {z : StdSpace ι}
    (hz : ‖z‖ ≤ 1) (hk : max (D.bound 1) 0 * (k : ℝ) ^ (-1 / 2 : ℝ) < 1 / 2) :
    max (D.bound 1) 0 * ‖z‖ / √k < 1 / 2 ∧
      √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) ≤ 2 := by
  set t := max (D.bound 1) 0 * ‖z‖ / √k
  have : 0 ≤ t := by positivity
  have ht1 : t < 1 / 2 := (D.max_bound_mul_norm_div_sqrt_le_of_norm_le_one hz).trans_lt hk
  refine ⟨ht1, ?_⟩
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
  linarith

/-- For `ρ₀ > 0` and all `k` large enough, `k₀ ≤ k`, and every point `z` with `‖z‖ ≤ 2` lies in
the ball of radius `ρ₀ * √k`, where the structure pushed forward by the chart centred at any `x`
is within distance `1` of `J₀` in operator norm: the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff` (in
`Weinstein/Complement/Transversality/Basic.lean`). -/
theorem eventually_mem_ball_and_norm_chartPushforward_sub_lt_one (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, k₀ ≤ k ∧ ∀ (x : M) {z : StdSpace ι}, ‖z‖ ≤ 2 →
      z ∈ ball 0 (ρ₀ * √k) ∧ ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ < 1 := by
  set C := max (D.bound 1) 0
  have hC : 0 ≤ C := le_max_right _ _
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 2 hρ₀,
    Real.eventually_lt_sqrt (2 * C)] with k hk h1 h2
  refine ⟨hk, fun x z hz ↦ ?_⟩
  have hzb : z ∈ ball 0 (ρ₀ * √k) := by
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨hzb, (D.norm_chartPushforward_sub_le hk x hzb).trans_lt ?_⟩
  rw [div_lt_one (by linarith)]
  nlinarith [norm_nonneg z]

/-- On the ball of radius `ρ₀ * √k`, the derivative of the structure `J_z` pushed forward by the
chart centred at `x` has operator norm at most `D.bound 1 / √k`. -/
theorem norm_fderiv_chartPushforward_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) :
    ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) z‖ ≤
      D.bound 1 * (√k)⁻¹ := by
  rw [← norm_iteratedFDeriv_one]
  exact D.iteratedFDeriv_jStruct_le hk one_ne_zero x z hz

/-- For `ρ₀ > 0` and `k ≠ 0`, the derivative at the centre `0` of the structure `J` pushed
forward by the chart centred at `x` has operator norm at most `D.bound 1 * k ^ (-1/2)`. -/
theorem norm_fderiv_chartPushforward_zero_le (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0)
    (x : M) :
    ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0‖ ≤
      D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [← Real.inv_sqrt_eq_rpow]
  exact D.norm_fderiv_chartPushforward_le hk x (zero_mem_ball hρ₀ hk0)

/-- For `ρ₀ > 0` and `k ≠ 0`, the derivative at the centre `0` of the structure `J` pushed
forward by the chart centred at `x` has operator norm at most `max (D.bound 1) 0`, a bound
independent of `k` and `x`. -/
theorem norm_fderiv_chartPushforward_zero_le_max_bound (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (x : M) :
    ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0‖ ≤
      max (D.bound 1) 0 :=
  (D.norm_fderiv_chartPushforward_le hk x (zero_mem_ball hρ₀ hk0)).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
      (mul_le_of_le_one_right (le_max_right _ _) (Real.inv_sqrt_natCast_le_one k))

/-- On a boundaryless manifold, the structure `J` pushed forward by the chart centred at `x` is
differentiable at the centre `0`. -/
theorem differentiableAt_chartPushforward_zero [I.Boundaryless] {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    DifferentiableAt ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0 :=
  (J.contDiffAt_chartPushforward (D.chart k x) (D.zero_mem_chart_target hk x)).differentiableAt
    (by simp)

/-- **The derivative of the inverse chart.** For `z` in the ball of radius `ρ₀ * √k` and `Φ` the
derivative at `z` of the inverse of the chart centred at `x`, the square root of `σ(Φ u, J Φ u)`
at `(D.chart k x).symm z` is at most `(2π k)^(-1/2) (1 + C ‖z‖ / √k) ‖u‖`, for
`C = max (D.bound 1) 0`. -/
theorem sqrt_eval₂_mfderiv_chart_symm_apply_le {k : ℕ} (hk : k₀ ≤ k) (x : M) {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (u : StdSpace ι) :
    √(σ.eval₂ ((D.chart k x).symm z) (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u)
        (J ((D.chart k x).symm z) (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u))) ≤
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ((1 + max (D.bound 1) 0 * ‖z‖ / √k) * ‖u‖) := by
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz
  have hy : D.chart k x ((D.chart k x).symm z) = z := (D.chart k x).right_inv hzt
  have hu := (D.chart k x).mvfderiv_apply_mfderiv_symm_apply (by simp) hzt u
  have h := D.sqrt_eval₂_apply_le hk x ((D.chart k x).map_target hzt) (by rw [hy]; exact hz)
    (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u)
  rwa [hu, hy] at h

/-- `D.IsComparisonRadius k x ρ₁` says that on the ball of radius `ρ₁ * √k` the quadratic form
`2π k σ(v, J v)` is comparable with the square of the norm in the chart `D.chart k x`: for every
`y` in the source of the chart whose image lies in that ball, and every tangent vector `v` at `y`,
with `u` the image of `v` under the derivative of the chart,
`‖u‖ ^ 2 / 2 ≤ 2π k σ(v, J v) ≤ 3 / 2 * ‖u‖ ^ 2`. -/
def IsComparisonRadius (k : ℕ) (x : M) (ρ₁ : ℝ) : Prop :=
  ∀ ⦃y : M⦄, y ∈ (D.chart k x).source → D.chart k x y ∈ ball 0 (ρ₁ * √k) →
    ∀ v : TangentSpace I y, 2 * Real.pi * k * σ.eval₂ y v (J y v) ∈
      Set.Icc (‖mvfderiv I (D.chart k x) y v‖ ^ 2 / 2) (3 / 2 * ‖mvfderiv I (D.chart k x) y v‖ ^ 2)

theorem isComparisonRadius_def {k : ℕ} {x : M} {ρ₁ : ℝ} :
    D.IsComparisonRadius k x ρ₁ ↔
      ∀ ⦃y : M⦄, y ∈ (D.chart k x).source → D.chart k x y ∈ ball 0 (ρ₁ * √k) →
        ∀ v : TangentSpace I y, 2 * Real.pi * k * σ.eval₂ y v (J y v) ∈
          Set.Icc (‖mvfderiv I (D.chart k x) y v‖ ^ 2 / 2)
            (3 / 2 * ‖mvfderiv I (D.chart k x) y v‖ ^ 2) :=
  Iff.rfl

variable {D} in
/-- On a comparison radius, `2π k σ(v, J v)` lies between `‖u‖ ^ 2 / 2` and `3 / 2 * ‖u‖ ^ 2`,
for `u` the image of `v` under the derivative of the chart. -/
theorem IsComparisonRadius.mem_Icc {k : ℕ} {x : M} {ρ₁ : ℝ} (h : D.IsComparisonRadius k x ρ₁)
    {y : M} (hy : y ∈ (D.chart k x).source) (hyB : D.chart k x y ∈ ball 0 (ρ₁ * √k))
    (v : TangentSpace I y) :
    2 * Real.pi * k * σ.eval₂ y v (J y v) ∈
      Set.Icc (‖mvfderiv I (D.chart k x) y v‖ ^ 2 / 2)
        (3 / 2 * ‖mvfderiv I (D.chart k x) y v‖ ^ 2) :=
  D.isComparisonRadius_def.1 h hy hyB v

variable {D} in
/-- A radius smaller than a comparison radius is a comparison radius. -/
theorem IsComparisonRadius.mono {k : ℕ} {x : M} {ρ₁ ρ₂ : ℝ} (h : D.IsComparisonRadius k x ρ₂)
    (hρ : ρ₁ ≤ ρ₂) : D.IsComparisonRadius k x ρ₁ :=
  D.isComparisonRadius_def.2 fun _ hy hyB v ↦
    h.mem_Icc hy (ball_subset_ball (by gcongr) hyB) v

/-- **The metric `g_J` read in the rescaled unitary charts.** For rescaled unitary charts with
radius `ρ₀ > 0`, there is a radius `ρ₁` with `0 < ρ₁ ≤ ρ₀` that is a comparison radius
(`IsComparisonRadius`) for every `k ≥ k₀` and every point `x`: for every `y` in the source of
`D.chart k x` whose image lies in the ball of radius `ρ₁ * √k`, and every tangent vector `v` at
`y`, with `u` the image of `v` under the derivative of the chart,
`‖u‖ ^ 2 / 2 ≤ 2π k σ(v, J v) ≤ 3 / 2 * ‖u‖ ^ 2`.
For `J` compatible with `σ`, `σ(v, J v)` is the square of the norm of `v` for the metric `g_J`. -/
theorem exists_forall_isComparisonRadius (hρ₀ : 0 < ρ₀) :
    ∃ ρ₁, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ x : M, D.IsComparisonRadius k x ρ₁ := by
  set b := |D.bound 1|
  refine ⟨min ρ₀ (1 / (2 * (b + 1))), lt_min hρ₀ (by positivity), min_le_left _ _,
    fun {k} hk x ↦ D.isComparisonRadius_def.2 fun y hy hyB v ↦ ?_⟩
  set ρ₁ := min ρ₀ (1 / (2 * (b + 1)))
  have hz : ‖D.chart k x y‖ < ρ₁ * √k := mem_ball_zero_iff.1 hyB
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (by positivity)
  have hk0 : 0 < √k := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hz) hρ₁.le
  have h := D.abs_eval₂_apply_sub_norm_sq_le hk x hy
    (ball_subset_ball (by gcongr; exact min_le_left _ _) hyB) v
  have ht : (√k)⁻¹ * ‖D.chart k x y‖ ≤ ρ₁ := by
    rw [inv_mul_le_iff₀ hk0]
    linarith
  have hsmall : D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ ≤ 1 / 2 := by
    have hb : b * ρ₁ ≤ 1 / 2 := by
      calc b * ρ₁ ≤ b * (1 / (2 * (b + 1))) := by gcongr; exact min_le_right _ _
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
    calc D.bound 1 * (√k)⁻¹ * ‖D.chart k x y‖ = D.bound 1 * ((√k)⁻¹ * ‖D.chart k x y‖) := by
          ring
      _ ≤ b * ((√k)⁻¹ * ‖D.chart k x y‖) := by gcongr; exact le_abs_self _
      _ ≤ b * ρ₁ := by gcongr
      _ ≤ 1 / 2 := hb
  have hu := sq_nonneg ‖mvfderiv I (D.chart k x) y v‖
  have h' := h.trans (mul_le_mul_of_nonneg_right hsmall hu)
  exact Set.mem_Icc.2 ⟨by nlinarith [abs_le.1 h'], by nlinarith [abs_le.1 h']⟩

end RescaledUnitaryCharts

end RescaledUnitaryCharts

end SymplecticGeometry

end

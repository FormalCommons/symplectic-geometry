/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ChartLeviForm
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Tangent
import SymplecticGeometry.Topology.MetricSpace.Ball
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The stable disc of the Stein gradient of the surrounding

Let `ψ` be a smooth real function on a complex manifold `M` that, near an attached disc
`ι '' closedBall 0 1`, is a reparametrization `g ∘ Ψ ∘ Φ.symm` of the model handle function
`Ψ = modelHandle k m a b` read through a chart `Φ : ℂᵏ × ℂᵐ → M` holomorphic to order `N ≥ 2`
along the core, with `Φ ∘ ι₀ = ι ∘ L ∘ σ` for the model disc `ι₀ = modelDisc k m`, a linear
isometry `L` and a diffeomorphism `σ`. This is what
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` gives for the
J-convex surrounding. This file shows that at every point of the disc where `ψ` is strictly
plurisubharmonic, the Liouville field `dCLiouvilleField ψ`, the gradient of `ψ` for the metric
`ω_ψ(·, J ·)`, is tangent to the disc, and that the disc lies in the stable set of that field:
from each of its points a forward integral curve stays in the disc and tends to its centre.

At a core point `p₀ = ι₀ z`, put `T = DΦ(ℝᵏ × 0)` and `N = DΦ(iℝᵏ × ℂᵐ)`, the images of the two
complementary subspaces of `SymplecticGeometry.isCompl_range_modelDisc_ker_modelDiscProj`. Then
`T + N` is the whole tangent space, since `DΦ` is invertible. The differential of `ψ` vanishes
on `N`, since that of `Ψ` vanishes on `iℝᵏ × ℂᵐ` along the core
(`SymplecticGeometry.fderiv_modelHandle_modelDisc_apply_eq_zero`). By
`SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`,
`ω_ψ(u, J n) = 4 Re L_ψ(u, n)`, and at a core point the chart carries the Levi form exactly
(`SymplecticGeometry.manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range`), so that
`Re L_ψ(DΦ v, DΦ w) = Re L_{g ∘ Ψ}(v, w)`, which vanishes for `v ∈ ℝᵏ × 0` and `w ∈ iℝᵏ × ℂᵐ`
(`SymplecticGeometry.re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero`). The criterion
`SymplecticGeometry.dCLiouvilleField_mem_of_codisjoint` then puts the Liouville field in `T`.
Finally `T` lies in the tangent space of the disc at `Φ p₀`, by the chain rule applied to
`Φ ∘ ι₀ = ι ∘ L ∘ σ`.

For the stable disc, `ψ (ι (L (σ z))) = g (-(a ‖z‖²))` near the disc, by
`SymplecticGeometry.modelHandle_modelDisc`. For `a > 0` and `g' > 0`, and `σ` keeping the closed
unit ball, the closed ball is then the part of a neighbourhood of it on which `ψ ∘ ι ≥ g (-a)`,
and the only critical point of `ψ ∘ ι` on it is `0`. Where `ψ` is strictly plurisubharmonic, the
Liouville field is smooth, `ψ` increases along it, and its zeros are critical points of `ψ`
(`SymplecticGeometry.contMDiffAt_dCLiouvilleField`,
`SymplecticGeometry.mvfderiv_dCLiouvilleField_pos`,
`SymplecticGeometry.mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero`). With the tangency, this is what
`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv` needs.

## Main results

* `SymplecticGeometry.mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero`: at a core point
  `Φ (ι₀ z)`, the differential of `ψ` vanishes on `DΦ(iℝᵏ × ℂᵐ)`.
* `SymplecticGeometry.dCLiouvilleField_mem_map_mfderiv_range_modelDisc`: at a core point
  `Φ (ι₀ z)`, the Liouville field lies in `DΦ(ℝᵏ × 0)`.
* `SymplecticGeometry.dCLiouvilleField_mem_range_mfderiv_of_eventuallyEq_comp_symm`: the
  tangency at a single point `ι x`, under hypotheses at that point only, which the data of
  `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` meet on a
  neighbourhood of the closed disc.
* `SymplecticGeometry.exists_isMIntegralCurveOn_dCLiouvilleField_tendsto_of_eqOn_comp_symm`:
  from each point of the closed disc, a forward integral curve of the Liouville field stays in
  the disc and tends to `ι 0`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Step 5 of the proof of Theorem 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k m : ℕ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- **The differential of a function read through the chart along a disc kills the complementary
directions at the core.** Let `Φ : ℂᵏ × ℂᵐ → M` be a smooth partial diffeomorphism holomorphic to
some order along the core `ι₀ (ℝᵏ)`, for the model disc `ι₀ = modelDisc k m`. Let `ψ : M → ℝ` be
equal near `Φ (ι₀ z)` to `g ∘ modelHandle k m a b ∘ Φ.symm`, for `g : ℝ → ℝ` differentiable at
the value of the model handle function at `ι₀ z`. Then the differential of `ψ` at `Φ (ι₀ z)`
vanishes on the image of `iℝᵏ × ℂᵐ`, the kernel of `modelDiscProj k m`, under the differential
of `Φ` at `ι₀ z`. -/
theorem mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) {z : EuclideanSpace ℝ (Fin k)} {ψ : M → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} (hg : DifferentiableAt ℝ g (modelHandle k m a b (modelDisc k m z)))
    (hψg : ψ =ᶠ[𝓝 (Φ (modelDisc k m z))] g ∘ modelHandle k m a b ∘ Φ.symm) :
    ∀ n ∈ (LinearMap.ker (modelDiscProj k m).toLinearMap).map
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
          (modelDisc k m z)).toLinearMap,
      mvfderiv 𝓘(ℝ, E) ψ (Φ (modelDisc k m z)) n = 0 := by
  set p₀ := modelDisc k m z
  have hsrc : p₀ ∈ Φ.source := hΦ.range_modelDisc_subset_source ⟨z, rfl⟩
  have hΨd : DifferentiableAt ℝ (modelHandle k m a b) p₀ :=
    (contDiff_modelHandle (n := 1) a b).differentiable one_ne_zero p₀
  rintro _ ⟨n, hn, rfl⟩
  rw [hψg.mvfderiv_eq, ← Function.comp_assoc, mvfderiv_comp_apply_of_eq (Φ p₀)
    (hg.comp p₀ hΨd).mdifferentiableAt (Φ.symm.mdifferentiableAt (by simp)
      (Φ.map_source hsrc)) (Φ.left_inv hsrc), ContinuousLinearMap.coe_coe,
    Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_eq_fderiv]
  -- `n` is a tangent vector at `p₀`; restate the claim for vectors of the model space.
  have h₀ (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (hv : v ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
      fderiv ℝ (g ∘ modelHandle k m a b) p₀ v = 0 := by
    rw [fderiv_comp p₀ hg hΨd, ContinuousLinearMap.comp_apply,
      fderiv_modelHandle_modelDisc_apply_eq_zero a b z hv, map_zero]
  exact h₀ n hn

/-- **The Liouville field of a function read through the chart along a disc, at a point of the
core.** Let `Φ : ℂᵏ × ℂᵐ → M` be a smooth partial diffeomorphism holomorphic to order `N ≥ 2` along
the core `ι₀ (ℝᵏ)`, for the model disc `ι₀ = modelDisc k m`. Let `ψ` be a smooth real function on
`M`, strictly plurisubharmonic at `Φ (ι₀ z)` and equal near that point to
`g ∘ modelHandle k m a b ∘ Φ.symm`, for `g : ℝ → ℝ` that is `C²` at the value of the model handle
function at `ι₀ z`. Then the Liouville field of `ψ` at `Φ (ι₀ z)` lies in the image of `ℝᵏ × 0`
under the differential of `Φ` at `ι₀ z`. -/
theorem dCLiouvilleField_mem_map_mfderiv_range_modelDisc {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {z : EuclideanSpace ℝ (Fin k)}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Φ (modelDisc k m z)))
    {g : ℝ → ℝ} {a b : ℝ} (hg : ContDiffAt ℝ 2 g (modelHandle k m a b (modelDisc k m z)))
    (hψg : ψ =ᶠ[𝓝 (Φ (modelDisc k m z))] g ∘ modelHandle k m a b ∘ Φ.symm) :
    dCLiouvilleField ψ (Φ (modelDisc k m z)) ∈
      (LinearMap.range (modelDisc k m).toLinearMap).map
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
          (modelDisc k m z)).toLinearMap := by
  set p₀ := modelDisc k m z
  have hp₀ : p₀ ∈ range (modelDisc k m) := ⟨z, rfl⟩
  have hgΨ : ContDiffAt ℝ 2 (g ∘ modelHandle k m a b) p₀ :=
    hg.comp p₀ (contDiff_modelHandle a b).contDiffAt
  -- `T + N` is the whole tangent space, for `T` and `N` the images under `DΦ` of `ℝᵏ × 0` and of
  -- `iℝᵏ × ℂᵐ`, as `DΦ` is invertible.
  have hTN := Submodule.codisjoint_map
    (Φ.isInvertible_mfderiv (by simp) (hΦ.range_modelDisc_subset_source hp₀)).surjective
    isCompl_range_modelDisc_ker_modelDiscProj.codisjoint
  refine dCLiouvilleField_mem_of_codisjoint hψ hTN
    (mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero hΦ (hg.differentiableAt two_ne_zero) hψg) ?_
  -- `ω_ψ(u, J n) = 4 Re L_ψ(u, n)`, and at a core point the chart carries the Levi form.
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ _ ⟨n, hn, rfl⟩
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
    manifoldLeviForm_congr_of_eventuallyEq hψg, ← Function.comp_assoc,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  refine (congrArg (fun c : ℂ ↦ 4 * c.re)
    (manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range Φ hΦ hN hp₀ hgΨ
      (modelDisc k m w) n)).trans ?_
  rw [re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero a b w z hg hn, mul_zero]

/-- **The Stein gradient of the surrounding is tangent to the disc.** Let `Φ : ℂᵏ × ℂᵐ → M` be a
smooth partial diffeomorphism holomorphic to order `N ≥ 2` along the core, and `ι : F → M` a map
with `Φ (ι₀ y) = ι (L (σ y))` for all `y`, for the model disc `ι₀ = modelDisc k m`, a linear
isometry equivalence `L : ℝᵏ ≃ F` and a diffeomorphism `σ` of `ℝᵏ`. Let `x : F` be a point at
which `ι` is differentiable, and `ψ` a smooth real function on `M`, strictly plurisubharmonic at
`ι x` and equal near `ι x` to `g ∘ modelHandle k m a b ∘ Φ.symm`, for a `C²` function
`g : ℝ → ℝ`. Then the Liouville field of `ψ` at `ι x` lies in the range of the differential of `ι`
at `x`.

The data of `IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`, with `N = 8`, `a = 1`,
`b = 64` and `g = k₁`, meet these hypotheses at every `x` with `ι x ∈ O` and `ψ (ι x) ≤ 0`, so on
an open set of points `x` that contains `closedBall 0 1`. -/
theorem dCLiouvilleField_mem_range_mfderiv_of_eventuallyEq_comp_symm {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {ι : F → M}
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hval : ∀ y, Φ (modelDisc k m y) = ι (L (σ y))) {x : F}
    (hι : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (ι x)) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {a b : ℝ} (hψg : ψ =ᶠ[𝓝 (ι x)] g ∘ modelHandle k m a b ∘ Φ.symm) :
    dCLiouvilleField ψ (ι x) ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap := by
  obtain ⟨z, rfl⟩ : ∃ z, L (σ z) = x := ⟨σ.symm (L.symm x), by simp⟩
  have hq := hval z
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := dCLiouvilleField_mem_map_mfderiv_range_modelDisc hΦ hN
    (hq ▸ hψ) hg.contDiffAt (hq ▸ hψg)
  -- The chain rule for `Φ ∘ ι₀ = ι ∘ (L ∘ σ)`.
  have h₁ := mfderiv_comp_apply (f := ⇑(modelDisc k m)) (x := z)
    (Φ.mdifferentiableAt (by simp) (hΦ.range_modelDisc_subset_source ⟨z, rfl⟩))
    (modelDisc k m).differentiableAt.mdifferentiableAt w
  have h₂ := mfderiv_comp_apply (f := ⇑L ∘ ⇑σ) (x := z) hι
    (L.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt.comp z
      (σ.mdifferentiable (by simp) z)) w
  rw [show Φ ∘ modelDisc k m = ι ∘ (L ∘ σ) from funext hval, h₂,
    ContinuousLinearMap.mfderiv_eq] at h₁
  rw [← hq]
  exact ⟨_, h₁.trans hw⟩


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A step of the proof of `exists_isMIntegralCurveOn_dCLiouvilleField_tendsto_of_eqOn_comp_symm`:
if `ψ (ι (L (σ z))) = g (-(a ‖z‖²))` wherever `ι (L (σ z))` lies in an open set `O`, with
`a > 0` and `g' > 0`, then the only `z` with `ι (L (σ z)) ∈ O` at which `dψ` vanishes is `0`. -/
private theorem eq_zero_of_mvfderiv_eq_zero_of_eq_radial {ι : F → M}
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∀ t, 0 < deriv g t) {a : ℝ} (ha : 0 < a) {O : Set M} (hO : IsOpen O)
    (hrad : ∀ z, ι (L (σ z)) ∈ O → ψ (ι (L (σ z))) = g (-(a * ‖z‖ ^ 2)))
    {z : EuclideanSpace ℝ (Fin k)} (hz : ι (L (σ z)) ∈ O)
    (hdψ : mvfderiv 𝓘(ℝ, E) ψ (ι (L (σ z))) = 0) : z = 0 := by
  have hψd := hψ.mdifferentiableAt (x := ι (L (σ z))) (by simp)
  have hιd := hι.mdifferentiableAt (x := L (σ z)) (by simp)
  -- `ψ ∘ ι ∘ L ∘ σ` has derivative `0` at `z`.
  have hψι : HasFDerivAt (ψ ∘ ι) (0 : F →L[ℝ] ℝ) (L (σ z)) := by
    have h0 : fderiv ℝ (ψ ∘ ι) (L (σ z)) = 0 := by
      ext v
      have h1 := DFunLike.congr_fun (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := ψ ∘ ι)
        (x := L (σ z))) v
      rw [mvfderiv_comp _ hψd hιd, hdψ] at h1
      -- `NormedSpace.fromTangentSpace` is the identity of `F`.
      exact h1.symm
    exact h0 ▸ (mdifferentiableAt_iff_differentiableAt.1 (hψd.comp _ hιd)).hasFDerivAt
  have hLσ : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin k) ↦ L (σ w)) z :=
    L.toContinuousLinearEquiv.differentiableAt.comp z
      (mdifferentiableAt_iff_differentiableAt.1 (σ.mdifferentiable (by simp) z))
  have hH := hψι.comp z hLσ.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hH
  -- So the radial function has derivative `0` at `z`, while its derivative at `z` sends `z` to
  -- `-2 a g' ‖z‖²`.
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin k) ↦ ι (L (σ w)) :=
    hι.continuous.comp (L.continuous.comp σ.continuous)
  have hHR : (fun w ↦ ψ (ι (L (σ w)))) =ᶠ[𝓝 z] fun w ↦ g (-(a * ‖w‖ ^ 2)) :=
    Filter.mem_of_superset ((hO.preimage hcont).mem_nhds hz) fun w hw ↦ hrad w hw
  have hR := (hg.differentiable (by simp) (-(a * ‖z‖ ^ 2))).hasDerivAt.comp_hasFDerivAt z
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul a).neg)
  have huniq := congrArg (· z) ((hH.congr_of_eventuallyEq hHR.symm).unique hR)
  simp only [zero_apply, smul_apply, _root_.neg_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at huniq
  have hz2 : ‖z‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 huniq.symm with h | h
    · exact absurd h (hg' _).ne'
    · nlinarith
  simpa using hz2

/-- **The disc lies in the stable set of the Stein gradient of the surrounding.** Let
`Φ : ℂᵏ × ℂᵐ → M` be a smooth partial diffeomorphism holomorphic to order `N ≥ 2` along the core,
`ι : F → M` a smooth embedding of a finite-dimensional real space, `L : ℝᵏ ≃ F` a linear isometry
equivalence and `σ` a diffeomorphism of `ℝᵏ` that fixes `0` and the unit sphere and keeps points
in the open unit ball and out of it, with `Φ (ι₀ y) = ι (L (σ y))` for the model disc
`ι₀ = modelDisc k m`. Let `ψ` be a smooth real function on `M`, strictly plurisubharmonic on
`{ψ < 0}`, which contains `ι '' closedBall 0 1`, and equal on an open set
`O ⊇ ι '' closedBall 0 1` to `g ∘ modelHandle k m a b ∘ Φ.symm`, for `a > 0` and a `C²` function
`g` with `g' > 0`. Then from each point `ι x` of the disc, `x ∈ closedBall 0 1`, a forward integral
curve of the Liouville field `dCLiouvilleField ψ` stays in the disc and tends to `ι 0`.

The data of `IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` meet these hypotheses,
with `N = 8`, `a = 1`, `b = 64` and `g = k₁`. -/
theorem exists_isMIntegralCurveOn_dCLiouvilleField_tendsto_of_eqOn_comp_symm
    [FiniteDimensional ℝ F] {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hσ0 : σ 0 = 0) (hσball : ∀ x, ‖σ x‖ < 1 ↔ ‖x‖ < 1) (hσs : ∀ x, ‖x‖ = 1 → σ x = x)
    (hval : ∀ y, Φ (modelDisc k m y) = ι (L (σ y))) {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ p, ψ p < 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ p)
    (hψι : ι '' closedBall 0 1 ⊆ {p | ψ p < 0}) {O : Set M} (hO : IsOpen O)
    (hιO : ι '' closedBall 0 1 ⊆ O) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg' : ∀ t, 0 < deriv g t) {a b : ℝ} (ha : 0 < a)
    (hψg : EqOn ψ (g ∘ modelHandle k m a b ∘ Φ.symm) O) {x : F} (hx : x ∈ closedBall 0 1) :
    ∃ γ : ℝ → M, γ 0 = ι x ∧ IsMIntegralCurveOn γ (dCLiouvilleField ψ) (Ici 0) ∧
      MapsTo γ (Ici 0) (ι '' closedBall 0 1) ∧ Tendsto γ atTop (𝓝 (ι 0)) := by
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hιc : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι := hι.isImmersion.contMDiff
  -- `ψ ∘ ι ∘ L ∘ σ` is the radial function `z ↦ g (-(a ‖z‖²))` where `ι ∘ L ∘ σ` meets `O`.
  have hrad (z : EuclideanSpace ℝ (Fin k)) (hz : ι (L (σ z)) ∈ O) :
      ψ (ι (L (σ z))) = g (-(a * ‖z‖ ^ 2)) := by
    have hl : Φ.symm (Φ (modelDisc k m z)) = modelDisc k m z :=
      Φ.left_inv (hΦ.range_modelDisc_subset_source ⟨z, rfl⟩)
    rw [hψg hz, ← hval, Function.comp_apply, Function.comp_apply, hl, modelHandle_modelDisc]
  have hσcb : σ '' closedBall 0 1 = closedBall 0 1 :=
    σ.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using hσball)
      fun x hx ↦ hσs x (by simpa using hx)
  have hσle (z : EuclideanSpace ℝ (Fin k)) : ‖σ z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
    have := σ.injective.mem_set_image (s := closedBall 0 1) (a := z)
    simp only [Diffeomorph.coe_toEquiv, hσcb] at this
    simpa using this
  set U : Set F := ι ⁻¹' (O ∩ {p | ψ p < 0})
  have hU : IsOpen U :=
    (hO.inter (isOpen_lt ψ.contMDiff.continuous continuous_const)).preimage hιc.continuous
  have hBU : closedBall (0 : F) 1 ⊆ U := fun y hy ↦
    ⟨hιO (mem_image_of_mem ι hy), hψι (mem_image_of_mem ι hy)⟩
  have hKU : closedBall (0 : F) 1 = U ∩ {y | g (-a) ≤ ψ (ι y)} := by
    ext y
    obtain ⟨z, rfl⟩ : ∃ z, L (σ z) = y := ⟨σ.symm (L.symm y), by simp⟩
    refine ⟨fun hy ↦ ⟨hBU hy, ?_⟩, fun ⟨hyU, hy⟩ ↦ ?_⟩
    · rw [mem_ofPred_eq, hrad z (hBU hy).1, hgm.le_iff_le]
      have : ‖z‖ ≤ 1 := (hσle z).1 (by simpa using hy)
      have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith
    · rw [mem_ofPred_eq, hrad z hyU.1, hgm.le_iff_le] at hy
      have : ‖z‖ ^ 2 ≤ 1 := by nlinarith
      have : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
      simpa using (hσle z).2 this
  have hψd (p : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) ψ p :=
    ψ.contMDiff.mdifferentiableAt (by simp)
  refine exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv hU
    (fun y _ ↦ (hιc.of_le (by simp)).contMDiffAt)
    (fun y _ ↦ isDiffImmersionAt_iff.1 (hι.isImmersion.isDiffImmersionAt (by simp) y))
    (fun y hy ↦ (contMDiffAt_dCLiouvilleField (hψ _ hy.2)).of_le (by simp))
    (fun y hy ↦ dCLiouvilleField_mem_range_mfderiv_of_eventuallyEq_comp_symm hΦ hN hval
      (hιc.mdifferentiableAt (by simp)) (hψ _ hy.2) hg
      (hψg.eventuallyEq_of_mem (hO.mem_nhds hy.1)))
    (isCompact_closedBall 0 1) hKU (fun y _ ↦ hψd _)
    (fun y hy h ↦ mvfderiv_dCLiouvilleField_pos (hψ _ hy.2) h) (fun y hy h ↦ ?_) hx
  -- A zero of the Liouville field on the disc is a critical point of `ψ`, and the only one of
  -- `ψ ∘ ι ∘ L ∘ σ`, the radial function `z ↦ g (-(a ‖z‖²))`, is `0`.
  obtain ⟨z, rfl⟩ : ∃ z, L (σ z) = y := ⟨σ.symm (L.symm y), by simp⟩
  rw [eq_zero_of_mvfderiv_eq_zero_of_eq_radial hιc ψ.contMDiff (hg.of_le (by norm_num)) hg' ha hO
    hrad (hBU hy).1 (mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero (hψ _ (hBU hy).2) h), hσ0,
    map_zero]

end SymplecticGeometry

end

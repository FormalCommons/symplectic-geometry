/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ChartLeviForm
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ComplexFrame
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel

import SymplecticGeometry.Algebra.Order.Ring.Basic
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Interpolation
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Analysis.Calculus.BumpFunction.UnitSlope
import SymplecticGeometry.Analysis.Calculus.FDeriv.Radial
import SymplecticGeometry.Analysis.Normed.Module.Ball.Shell
import SymplecticGeometry.Topology.MetricSpace.Ball
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.Sphere.Restriction
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Frames adapted to the attaching sphere of a disc

Let `M` be a complex manifold modelled on `E`, `φ : M → ℝ` smooth and `ι : ℝᵏ → M` a smooth
immersion with totally real tangent images, attached J-orthogonally to `{φ ≤ 0}`
(`SymplecticGeometry.IsJOrthogonallyAttached`). With `dim_ℂ E = k + m`,
`SymplecticGeometry.exists_complexFrame_mfderiv` gives complex-linear isomorphisms
`A x : ℂᵏ × ℂᵐ → T_(ι x) M`, smooth in tangent coordinates, that extend `dι x` along the model
disc. This file corrects them so that, along the boundary sphere, the second factor `ℂᵐ` lies
in the kernel of `dφ`. This is the comparison of first-order data along the sphere in Step 3 of
the proof of Cieliebak–Eliashberg's Theorem 8.5.

The frame this file starts from is that of
`SymplecticGeometry.exists_complexFrame_mfderiv_apply_zero_mem`, which moreover sends
`0 × ℂᵐ` at the centre into a given complex subspace `C` of `E` complementary to the complex
span of `dι 0 (ℝᵏ)`.

Write `x₀ = (modelDisc k m x).1` for the point `x` seen in `ℂᵏ`, and `λ x`, `μ x` for the
complex-linear extensions (`StrongDual.extendRCLike`) of `z ↦ dφ (A x (z, 0))` and
`w ↦ dφ (A x (0, w))`. On the sphere the real part of `λ x x₀` is `dφ (dι x x)`, which is
negative by `IsJOrthogonallyAttached.mvfderiv_mfderiv_self_neg`, so `λ x x₀ ≠ 0` on an open set
`S` containing the sphere. With a smooth function `χ` equal to `1` near the sphere and with
topological support in `S` (Tau Ceti's `IsCompact.exists_contDiff_cutoff_eventuallyEq_one`), the
new frame is `A x ∘ U x`, where `U x (z, w) = (z - μ x w • (χ x • (λ x x₀)⁻¹) • x₀, w)`. The map
`U x` is complex linear and unipotent, so the new frame is still invertible and complex linear;
`U x` fixes `ℂᵏ × 0`, so the new frame still extends `dι x`; and `U x` depends smoothly on `x`.

The coefficients `λ x` and `μ x` depend smoothly on `x` because `x ↦ dφ (ι x) ∘ A x` does
(`SymplecticGeometry.contMDiffAt_mvfderiv_comp_of_inTangentCoordinates`) and
`StrongDual.extendRCLikeL` is a continuous real-linear equivalence; the coefficient
`χ x • (λ x x₀)⁻¹` is smooth by Tau Ceti's `ContDiffOn.contDiff_smul_of_tsupport_subset`. Unlike
a cutoff in `‖x‖`, the function `χ` needs neither an annulus around the sphere nor care at the
origin. Since `x₀ = 0` at `x = 0`, the map `U 0` is the identity on `0 × ℂᵐ`, so the
corrected frame still sends `0 × ℂᵐ` into `C` at the centre.

The file also builds the radial factor of a reparametrization `x ↦ τ x • x` of the disc that
makes the radial derivative of `φ ∘ ι` equal to `-2` along the sphere, as in Step 2 of the proof
of Theorem 8.5 and in Corollary 8.1 of Cieliebak–Eliashberg. Let `F` be a real inner product
space of finite dimension and `g : F → ℝ` smooth with `a y = dg y y < 0` on the unit sphere.
Then `SymplecticGeometry.exists_contDiff_fderiv_apply_self_eq_on_sphere` gives
`τ y = 1 + h (‖y‖ - 1) * b y` with `b = -2 / a - 1`, smooth where `a < 0`, and a profile `h`
from `SymplecticGeometry.exists_contDiff_deriv_zero_eq_one_abs_le`: `h 0 = 0` and `h' 0 = 1`
make `dτ x x = b x` on the sphere, and `h` is supported in a thin shell around the sphere where
`a < 0`, with height and slope error small against the bounds of `b` and `db y y` on that shell,
so that `τ` and `τ + dτ y y` stay positive. Away from `0` the norm is smooth because `F` has an
inner product; Tau Ceti's `ContDiffOn.contDiff_smul_of_tsupport_subset` makes `τ` smooth on all
of `F`.

For `g = φ ∘ ι`, with `ι` attached J-orthogonally to `{φ ≤ 0}`, this `τ` gives the
reparametrization itself: `SymplecticGeometry.radialSmulDiffeomorph` makes `σ x = τ x • x` a
smooth diffeomorphism that keeps the open unit ball, and on the sphere `σ x = x` and
`dσ x x = (1 + dτ x x) • x`, so that the radial derivative of `φ ∘ ι ∘ σ` there is
`(1 + dτ x x) * dg x x = -2`. By
`SymplecticGeometry.IsJOrthogonallyAttached.comp_of_mfderiv_apply_self_eq_smul`, the disc
`ι ∘ σ` is again attached J-orthogonally.

Next, the file compares `φ` with the model level `modelLevel k m` read through a partial
diffeomorphism `Φ` with `Φ (modelDisc k m x) = ι x` and `dΦ = A x` there, at a point `x` of the
sphere where the radial derivative of `φ ∘ ι` is `-2` and `dφ` vanishes on `A x (0 × ℂᵐ)`. Both
values are `0`. For the differentials, write a vector of `ℂᵏ × ℂᵐ` as `(u, 0) + i (u', 0) + (0, w)`
with `u`, `u'` real. Through `A x`, `dφ` sends it to `dφ (dι x u) = -2 ⟪x, u⟫`: radially this is
the normalization, and tangentially `dφ ∘ dι x` vanishes because `φ ∘ ι` is `0` on the sphere,
so that `x` is a critical point of its restriction there (Tau Ceti's
`TauCeti.fderiv_apply_eq_mul_inner_of_mem_criticalPoints_comp_coe_sphere`). The other two
terms vanish by J-orthogonality and by the choice of `A x`, and the differential of the model
level at `modelDisc k m x` (`fderiv_modelLevel_apply`) takes the same values. Since `A x` is
`dΦ`, which is onto, the two differentials at `ι x` agree. This is the comparison of 1-jets in
Step 3 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.

Finally, it carries the model handle function `Ψ = modelHandle k m a b`, for `0 < b` and
`a < b`, to `M` through a chart `Φ` along a disc that is holomorphic to order `N ≥ 2` along the
core, as in Step 4 of the proof of Theorem 8.5. On a bounded set containing the handles, its
Levi form has a margin of the form that
`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm` takes with
`N₀ = 0` (`SymplecticGeometry.exists_pos_mul_max_norm_le_re_leviForm_modelHandle`), and a
constant `c₀` changes neither the derivatives nor the Levi form. So `(c₀ + Ψ) ∘ Φ⁻¹` is strictly
plurisubharmonic on the image of a thin handle, and so on an open neighbourhood of the image of
the unit sphere. The model level `φ₀ = modelLevel k m` is the case `c₀ = 1`, `a = 1`, `b = 2`
(`SymplecticGeometry.modelLevel_eq`).

These pieces assemble into the normal form of `φ` near the attaching sphere,
`SymplecticGeometry.IsJOrthogonallyAttached.exists_normalForm`. After the radial
reparametrization `σ`, take the adapted frame along `ι ∘ σ` and a chart `Φ` with that
differential (`SymplecticGeometry.exists_modelChart`). Since `τ = 1` near `0`, the discs `ι`
and `ι ∘ σ` have the same tangent image at `0`, so a complement `C` given for `ι` serves for
the frame, and `dΦ 0` sends `0 × ℂᵐ` into `C`. None of `σ`, the frame and `Φ` depends on the
open set `U ⊇ ι '' sphere 0 1` in which the change of `φ` is made, so the statement gives
them first, bundled in `SymplecticGeometry.NormalFormChart` (which extends
`SymplecticGeometry.RadialModelChart` by the frame), and the rest for every such `U`,
bundled in `SymplecticGeometry.NormalFormLevel`, the case of
`SymplecticGeometry.ModelLevelInterpolation` for `ι ∘ σ` and `Φ`. On the sphere, `φ` and
`ψ = modelLevel k m ∘ Φ⁻¹` have the same 1-jet; by the chain rule through `Φ`
(`PartialDiffeomorph.fderiv_comp`), `φ ∘ Φ` then has the derivative of the model level at the
points of the core over the sphere, which the statement gives with `Φ`. Both are strictly
plurisubharmonic there: `ψ` by the previous paragraph, `φ` because the sphere lies in
`{φ = 0}`. The sphere, embedded by `ι ∘ σ`, is a compact totally real submanifold
(`isSmoothEmbedding_coe_sphere`, `TauCeti.IsTotallyReal.range_mfderiv_comp`), so the
interpolation along it, in the form
`IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate_norm_fderiv_comp_sub_le`
for the chart `Φ` (the route of Proposition 3.26 of Cieliebak–Eliashberg), gives `θ` equal to `ψ`
near the sphere and to `φ` away from it. For a given `η > 0`, the differential of `θ ∘ Φ` is
then at every point of `Φ.source` a convex combination of those of `φ ∘ Φ` and of
`modelLevel k m` (`ψ ∘ Φ` is `modelLevel k m` on `Φ.source`), up to `η ‖d(φ ∘ Φ)‖`; on the
sphere `φ` has no critical point, since its radial derivative there is `-2`. The disc `ι ∘ σ`
stays attached J-orthogonally to `{θ ≤ 0}`: near the sphere `θ` is the model level read through
`Φ` (`SymplecticGeometry.isJOrthogonallyAttached_modelLevel_comp_symm`), and on the open disc
`θ` lies above the smaller of `φ` and `ψ`, both positive there. For `k = 0` the sphere is empty
and `θ = φ`. This is Steps 2–4 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_complexFrame_mfderiv_ker`: along a disc
  attached J-orthogonally to `{φ ≤ 0}` there is a frame with the properties of
  `exists_complexFrame_mfderiv_apply_zero_mem` whose second factor moreover lies
  in the kernel of `dφ` along the sphere.
* `SymplecticGeometry.exists_contDiff_fderiv_apply_self_eq_on_sphere`: a smooth positive radial
  factor `τ`, equal to `1` near `0`, on the unit sphere and far out, with `τ + dτ y y > 0` and a
  prescribed radial derivative `dτ x x = -2 / dg x x - 1` on the sphere.
* `SymplecticGeometry.IsJOrthogonallyAttached.exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two`
  gives a radial diffeomorphism `σ x = τ x • x`, keeping the open unit ball, after which
  the radial derivative of `φ` along the attached disc `ι ∘ σ` is `-2` on the sphere.
* `SymplecticGeometry.IsJOrthogonallyAttached.apply_eq_modelLevel_symm_apply` and
  `SymplecticGeometry.IsJOrthogonallyAttached.mvfderiv_eq_mvfderiv_modelLevel_comp_symm`: on the
  sphere, `φ` and `modelLevel k m ∘ Φ.symm` have the same value and the same differential.
* `exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm`:
  for `0 < b` and `a < b`, `(c₀ + modelHandle k m a b) ∘ Φ.symm` is strictly plurisubharmonic
  on `Φ` of every thin enough handle, and
  `exists_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm` is its case
  `modelLevel k m ∘ Φ.symm`.
* `exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm`
  and `exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm`:
  the same on an open set of `Φ.target` containing `Φ (ι₀ (sphere 0 1))`.
* `SymplecticGeometry.RadialModelChart`: a radial reparametrization `σ` of a disc and a chart
  `Φ` along `ι ∘ σ`, with `RadialModelChart.image_reparam_closedBall`: `σ` maps the closed
  unit ball onto itself, and `RadialModelChart.image_closedBall_subset_image_chart`: `Φ` maps
  every set containing the closed unit ball of the core onto a set containing the closed disc.
* `SymplecticGeometry.NormalFormChart` and `SymplecticGeometry.NormalFormLevel`: the data of
  the normal form chosen before the open set `U` in which `φ` is changed, and that chosen for
  `U`.
* `SymplecticGeometry.ModelLevelInterpolation`: the model level read through a chart `Φ`,
  interpolated into `φ` near the sphere of a disc, as the interpolation step gives it for any
  disc and chart; `NormalFormLevel` is its case for the disc and chart of a `NormalFormChart`.
* `SymplecticGeometry.IsJOrthogonallyAttached.exists_normalForm`: after a radial
  reparametrization of the disc and in a chart along it, `φ` is changed near the attaching
  sphere into a function `θ` that is the model level near the sphere, stays strictly
  plurisubharmonic, has no new critical points, keeps the disc attached J-orthogonally, and
  whose differential read through the chart stays close to a convex combination of those of
  `φ` and the model level.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Corollary 8.1, Proposition 3.26, §4.7 (the model handle function), and Steps 2, 3 and 4 of
  the proof of Theorem 8.5.
-/

public section

noncomputable section

open Manifold Set Filter Metric
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

section Frame

open ContinuousLinearMap Module TauCeti TauCeti.SmoothAlmostComplexStructure

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable [FiniteDimensional ℂ E]

namespace IsJOrthogonallyAttached

/-- **Complex frames adapted to the attaching sphere.** Let `M` be a complex manifold modelled on
`E`, with `dim_ℂ E = k + m`, `φ : M → ℝ` smooth and `ι : ℝᵏ → M` a smooth immersion with totally
real tangent images, attached J-orthogonally to `{φ ≤ 0}`. There are real-linear maps
`A x : ℂᵏ × ℂᵐ → T_(ι x) M`, smooth in tangent coordinates along the model disc
`modelDisc k m`, each invertible and complex linear, such that `A x` composed with the
differential of `modelDisc k m` at `x` is the differential of `ι` at `x`, such that for `x`
on the unit sphere, `dφ` vanishes on the image `A x (0 × ℂᵐ)` of the second factor, and such
that `A 0 (0 × ℂᵐ)` lies in a given complex subspace `C` of `E` complementary to the complex
span of the tangent image of `ι` at `0`. -/
theorem exists_complexFrame_mfderiv_ker {φ : M → ℝ} {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hdim : finrank ℂ E = k + m) {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ
      (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0) : Set E)) C)
    (h : IsJOrthogonallyAttached E φ ι) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    ∃ A : ∀ x, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ x₀, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
          𝓘(ℝ, E) (modelDisc k m) ι A x₀) x₀) ∧
      (∀ x, (A x).IsInvertible) ∧
      (∀ x v, A x (Complex.I • v) = ofComplexManifold E M (ι x) (A x v)) ∧
      (∀ x, (A x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x) ∧
      (∀ x, ‖x‖ = 1 → ∀ w, mvfderiv 𝓘(ℝ, E) φ (ι x) (A x (0, w)) = 0) ∧
      ∀ w, A 0 (0, w) ∈ C := by
  -- Outline: start from the frame `A` of `exists_complexFrame_mfderiv_apply_zero_mem`; read
  -- `dφ` through it as a smooth family `D` of real forms, and take their complex-linear
  -- extensions `lam`, `μ` on the two factors; on an open set `S` around the sphere
  -- `lam x x₀ ≠ 0`, and a cutoff `χ` supported in `S` gives a smooth coefficient `c`; the frame
  -- is `A x ∘ (id - N x)` for the nilpotent, complex-linear correction
  -- `N x (z, w) = (μ x w • c x • x₀, 0)`, which vanishes at the centre `x = 0`.
  obtain ⟨A, hAs, hAinv, hAI, hAd, hAC⟩ :=
    exists_complexFrame_mfderiv_apply_zero_mem hι hιR hdim hC
  -- The differential of `φ` read through the frame, a smooth family of maps `ℂᵏ × ℂᵐ → ℝ`.
  let D (x : EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] ℝ :=
    (mvfderiv 𝓘(ℝ, E) φ (ι x)).comp (A x)
  have hD : ContDiff ℝ ∞ D := contMDiff_iff_contDiff.1 fun x₀ ↦
    contMDiffAt_mvfderiv_comp_of_inTangentCoordinates 𝓘(ℝ, E) (hφ _) (hι.contMDiff x₀) (hAs x₀)
      le_rfl
  -- The point `x` seen in `ℂᵏ`.
  let p (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℂ (Fin k) := (modelDisc k m x).1
  have hp : ContDiff ℝ ∞ p := (ContinuousLinearMap.fst ℝ _ _ ∘L modelDisc k m).contDiff
  -- The complex-linear extensions of `dφ ∘ A x` on each factor, smooth in `x` because
  -- `StrongDual.extendRCLikeL` is a continuous real-linear equivalence.
  let lam (x : EuclideanSpace ℝ (Fin k)) : StrongDual ℂ (EuclideanSpace ℂ (Fin k)) :=
    StrongDual.extendRCLikeL ((D x).comp (inl ℝ _ _))
  let μ (x : EuclideanSpace ℝ (Fin k)) : StrongDual ℂ (EuclideanSpace ℂ (Fin m)) :=
    StrongDual.extendRCLikeL ((D x).comp (inr ℝ _ _))
  have hlam : ContDiff ℝ ∞ fun x ↦ (lam x).restrictScalars ℝ :=
    ((restrictScalarsL ℂ _ ℂ ℝ ℝ).comp
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin k))).toContinuousLinearMap
      ).contDiff.comp (hD.clm_comp contDiff_const)
  have hμ : ContDiff ℝ ∞ fun x ↦ (μ x).restrictScalars ℝ :=
    ((restrictScalarsL ℂ _ ℂ ℝ ℝ).comp
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin m))).toContinuousLinearMap
      ).contDiff.comp (hD.clm_comp contDiff_const)
  have hz (x : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℂ (Fin k)) :
      D x (z, 0) = (lam x z).re := by
    rw [show lam x = _ from StrongDual.extendRCLikeL_apply _]
    exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ((D x).comp (inl ℝ _ _)) _).symm
  have hw (x : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℂ (Fin m)) :
      D x (0, w) = (μ x w).re := by
    rw [show μ x = _ from StrongDual.extendRCLikeL_apply _]
    exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ((D x).comp (inr ℝ _ _)) _).symm
  -- The number `λ x x₀`, smooth in `x`, with negative real part on the sphere.
  let a (x : EuclideanSpace ℝ (Fin k)) : ℂ := lam x (p x)
  have ha : ContDiff ℝ ∞ a := hlam.clm_apply hp
  have ha_re (x : EuclideanSpace ℝ (Fin k)) : (a x).re =
      mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x x) := by
    rw [← hz, ← hAd x, mfderiv_modelDisc]
    exact congrArg (fun v ↦ mvfderiv 𝓘(ℝ, E) φ (ι x) (A x v))
      (Prod.ext rfl (modelDisc_apply_snd x).symm)
  -- The open set where `λ x x₀` does not vanish contains the sphere.
  let S : Set (EuclideanSpace ℝ (Fin k)) := {x | (a x).re < 0}
  have hS : IsOpen S := isOpen_lt (Complex.continuous_re.comp ha.continuous) continuous_const
  have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ S := fun x hx ↦ by
    have hx : ‖x‖ = 1 := by simpa using hx
    -- Membership in `S` is the inequality that defines it.
    change (a x).re < 0
    rw [ha_re]
    exact h.mvfderiv_mfderiv_self_neg x hx
  -- The coefficient `χ x • (λ x x₀)⁻¹`, smooth since `χ` is supported in `S`.
  obtain ⟨χ, hχs, -, hχ1, -, hχS⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_contDiff_cutoff_eventuallyEq_one
      hS hsphere
  let c (x : EuclideanSpace ℝ (Fin k)) : ℂ := χ x • (a x)⁻¹
  have hc : ContDiff ℝ ∞ c :=
    (ha.contDiffOn.inv fun x hx h0 ↦ by simp [S, h0] at hx).contDiff_smul_of_tsupport_subset hS
      hχs.contDiffOn hχS
  have hc1 (x : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖ = 1) : c x * a x = 1 := by
    have hxS : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by simpa using hx
    have hax : a x ≠ 0 := fun h0 ↦ by
      have := hsphere hxS
      simp [S, h0] at this
    simp only [c]
    rw [(hχ1 x hxS).self_of_nhds, one_smul, inv_mul_cancel₀ hax]
  -- The correction `N x (z, w) = (μ x w • c x • x₀, 0)`, nilpotent and complex linear.
  let N (x : EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
        EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    (ContinuousLinearMap.inl ℝ _ _).comp
      ((((μ x).smulRight (c x • p x)).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  have hN (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin m)) : N x v = (μ x v.2 • c x • p x, 0) := rfl
  have hNs : ContDiff ℝ ∞ N := contDiff_clm_apply_iff.2 fun v ↦
    ((hμ.clm_apply contDiff_const).smul (hc.smul hp)).prodMk contDiff_const
  have hNN (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin m)) : N x (N x v) = 0 := by
    simp [hN]
  have hNI (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin m)) : N x (Complex.I • v) = Complex.I • N x v := by
    rw [hN, hN, Prod.smul_snd, map_smul, smul_eq_mul, mul_smul, Prod.smul_mk, smul_zero]
  -- The corrected frame `A x ∘ (id - N x)`.
  let U (x : EuclideanSpace ℝ (Fin k)) := ContinuousLinearMap.id ℝ
    (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) - N x
  have hU (x : EuclideanSpace ℝ (Fin k)) : (U x).IsInvertible := isInvertible_iff_isUnit.2
    (IsNilpotent.isUnit_one_sub ⟨2, ContinuousLinearMap.ext fun v ↦ by simp [pow_two, hNN]⟩)
  refine ⟨fun x ↦ (A x).comp (U x), fun x₀ ↦ ?_, fun x ↦ (hAinv x).comp (hU x),
    fun x v ↦ ?_, fun x ↦ ?_, fun x hx w ↦ ?_, fun w ↦ ?_⟩
  · have hUs : ContDiff ℝ ∞ U := contDiff_const.sub hNs
    exact (hAs x₀).inTangentCoordinates_clm_comp 𝓘(ℝ, E) hUs.contMDiff.contMDiffAt
  · have hUI : U x (Complex.I • v) = Complex.I • U x v := by simp [U, hNI, smul_sub]
    simp only [ContinuousLinearMap.comp_apply, hUI]
    exact hAI x _
  · refine Eq.trans ?_ (hAd x)
    rw [mfderiv_modelDisc]
    refine ContinuousLinearMap.ext fun x' ↦ ?_
    have hUx : U x (modelDisc k m x') = modelDisc k m x' := by
      -- `x'` is a tangent vector, which is a point of `ℝᵏ` only up to unfolding.
      have h2 : (modelDisc k m x').2 = 0 :=
        modelDisc_apply_snd (m := m) (show EuclideanSpace ℝ (Fin k) from x')
      simp [U, hN, h2]
    exact congrArg (A x) hUx
  · have hD0 : mvfderiv 𝓘(ℝ, E) φ (ι x) ((A x).comp (U x) (0, w)) = D x (U x (0, w)) := rfl
    have hsplit : U x (0, w) = (0, w) - (μ x w • c x • p x, 0) := by
      simp [U, hN]
    rw [hD0, hsplit, map_sub, hz x, hw x w, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_assoc (μ x w), hc1 x hx, mul_one, sub_self]
  · -- At the centre `p 0 = 0`, so the correction vanishes and the frame is `A 0`.
    have hU0 : U 0 (0, w) = (0, w) := by
      simp [U, hN, p]
    rw [ContinuousLinearMap.comp_apply, hU0]
    exact hAC w

end IsJOrthogonallyAttached

end Frame

section RadialProfile

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A radial profile with prescribed radial derivative on the unit sphere.** Let `F` be a
finite-dimensional real inner product space and `g : F → ℝ` smooth with negative radial
derivative `dg x x < 0` on the unit sphere. There is a smooth positive `τ : F → ℝ`, equal to `1`
near `0`, on the unit sphere and outside a ball, such that `τ x + dτ x x > 0` everywhere and
`dτ x x = -2 / dg x x - 1` on the unit sphere.

With these properties `x ↦ τ x • x` has radial derivative `τ x + dτ x x > 0`, and on the sphere
`dg x (τ x • x + dτ x x • x) = -2`. -/
theorem exists_contDiff_fderiv_apply_self_eq_on_sphere {g : F → ℝ} (hg : ContDiff ℝ ∞ g)
    (hneg : ∀ x, ‖x‖ = 1 → fderiv ℝ g x x < 0) :
    ∃ τ : F → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, 0 < τ x) ∧ τ =ᶠ[𝓝 0] 1 ∧ (∀ x, ‖x‖ = 1 → τ x = 1) ∧
      (∃ R, ∀ x, R ≤ ‖x‖ → τ x = 1) ∧ (∀ x, 0 < τ x + fderiv ℝ τ x x) ∧
      ∀ x, ‖x‖ = 1 → fderiv ℝ τ x x = -2 / fderiv ℝ g x x - 1 := by
  -- Outline: `a y = dg y y` is negative on the open set `U`, where `b = -2 / a - 1` is smooth.
  -- A closed shell `K` around the sphere lies in `U`, with `1 + ‖y‖ * b y ≥ m > 0` on it and
  -- `b`, `db y y` bounded by `M`. Then `τ y = 1 + h (‖y‖ - 1) * b y` for a profile `h` of
  -- height and slope error `η` small compared with `m / M`, supported in the shell.
  set a : F → ℝ := fun y ↦ fderiv ℝ g y y
  have ha : ContDiff ℝ ∞ a := (hg.fderiv_right le_rfl).clm_apply contDiff_id
  set b : F → ℝ := fun y ↦ -2 / a y - 1
  set U : Set F := {y | a y < 0}
  have hU : IsOpen U := isOpen_lt ha.continuous continuous_const
  have hU0 : ∀ y ∈ U, y ≠ 0 := by
    rintro y hy rfl
    simp [U, a] at hy
  have hbU : ContDiffOn ℝ ∞ b U := fun y hy ↦
    ((contDiffAt_const.div ha.contDiffAt hy.ne).sub contDiffAt_const).contDiffWithinAt
  set V : Set F := U ∩ (fun y ↦ 1 + ‖y‖ * b y) ⁻¹' Ioi 0
  have hq : ContinuousOn (fun y ↦ 1 + ‖y‖ * b y) U :=
    continuousOn_const.add (continuous_norm.continuousOn.mul hbU.continuousOn)
  have hV : IsOpen V := hq.isOpen_inter_preimage hU isOpen_Ioi
  have hSV : sphere (0 : F) 1 ⊆ V := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    have hax := hneg x hx
    have : 0 < -2 / a x := div_pos_of_neg_of_neg (by norm_num) hax
    refine ⟨hax, ?_⟩
    simp only [mem_preimage, mem_Ioi, hx, one_mul, b]
    linarith
  -- A closed shell `K` of width `w` around the sphere lies in `V`.
  obtain ⟨w, hw0, hw1, hKV⟩ := exists_abs_norm_sub_le_subset_of_sphere_subset one_pos hV hSV
  set K : Set F := {y | |‖y‖ - 1| ≤ w}
  have hKc : IsCompact K := isCompact_setOfPred_abs_norm_sub_le 1 w
  -- Bounds on the shell.
  obtain ⟨m, hm0, hm⟩ := hKc.exists_forall_le' (f := fun y ↦ 1 + ‖y‖ * b y)
    (hq.mono (hKV.trans inter_subset_left)) fun y hy ↦ (hKV hy).2
  have hDb : ContinuousOn (fun y ↦ fderiv ℝ b y y) U :=
    (hbU.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_id
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y ↦ |‖y‖ * b y| + |b y| + |fderiv ℝ b y y|)
    (((continuous_norm.continuousOn.mul hbU.continuousOn).abs.add hbU.continuousOn.abs).add
      hDb.abs |>.mono (hKV.trans inter_subset_left))
  set m' := min m 1
  set M' := max M 0
  have hm'0 : 0 < m' := lt_min hm0 one_pos
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set η := m' / (2 * (M' + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hηM : η * M' < m' := by
    rw [hη_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hbound : ∀ y ∈ K, |‖y‖ * b y| + |b y| + |fderiv ℝ b y y| ≤ M' := fun y hy ↦ by
    have := hM y hy
    rw [Real.norm_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)
  -- The profile and the function `τ`.
  obtain ⟨h, hh, hh0, hhd0, hhw, hhb, hhd⟩ :=
    exists_contDiff_deriv_zero_eq_one_abs_le (w := w / 2) (by positivity) hη
  set ψ : F → ℝ := fun y ↦ h (‖y‖ - 1)
  have hψout : ∀ y, w / 2 < |‖y‖ - 1| → ψ y = 0 := fun y hy ↦ hhw _ hy.le
  have hψU : ContDiffOn ℝ ∞ ψ U := fun y hy ↦
    (hh.contDiffAt.comp y ((contDiffAt_norm ℝ (hU0 y hy)).sub contDiffAt_const)).contDiffWithinAt
  have htsU : tsupport ψ ⊆ U := by
    have hT : IsClosed {y : F | |‖y‖ - 1| ≤ w / 2} := isClosed_le (by fun_prop) continuous_const
    refine (closure_minimal (fun y hy ↦ ?_) hT).trans fun y hy ↦ ?_
    · by_contra hy'
      exact hy (hψout y (not_le.1 hy'))
    · -- Membership in `K` and in the smaller shell are the inequalities that define them.
      have hy' : |‖y‖ - 1| ≤ w / 2 := hy
      exact (hKV (show |‖y‖ - 1| ≤ w from hy'.trans (by linarith))).1
  set τ : F → ℝ := fun y ↦ 1 + h (‖y‖ - 1) * b y
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add (by simpa only [smul_eq_mul] using
      hbU.contDiff_smul_of_tsupport_subset hU hψU htsU)
  have hτout : ∀ y, w / 2 < |‖y‖ - 1| → τ =ᶠ[𝓝 y] fun _ ↦ 1 := fun y hy ↦ by
    filter_upwards [(isOpen_lt (f := fun _ : F ↦ w / 2) (g := fun z : F ↦ |‖z‖ - 1|)
      continuous_const (by fun_prop)).mem_nhds hy] with z hz
    simp [τ, hhw _ (le_of_lt hz)]
  have hτd : ∀ y ∈ U, fderiv ℝ τ y y =
      deriv h (‖y‖ - 1) * ‖y‖ * b y + h (‖y‖ - 1) * fderiv ℝ b y y := fun y hy ↦ by
    have hy0 := hU0 y hy
    have hβ : DifferentiableAt ℝ (fun r ↦ h (r - 1)) ‖y‖ :=
      (hh.differentiable (by simp) _).comp _ (differentiableAt_id.sub_const 1)
    have hb : DifferentiableAt ℝ b y :=
      (hbU.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have H : HasFDerivAt τ (ψ y • fderiv ℝ b y + b y • fderiv ℝ ψ y) y :=
      ((((TauCeti.differentiableAt_comp_norm_iff hy0).2 hβ).hasFDerivAt.mul
        hb.hasFDerivAt).const_add 1)
    rw [H.fderiv, add_apply, smul_apply, smul_apply, fderiv_comp_norm_apply_self hy0 hβ,
      deriv_comp_sub_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨τ, hτ, fun x ↦ ?_, hτout 0 (by simp; linarith), fun x hx ↦ by simp [τ, hx, hh0],
    ⟨2, fun x hx ↦ by
      have := hhw (‖x‖ - 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
      simp [τ, this]⟩,
    fun x ↦ ?_, fun x hx ↦ ?_⟩
  · -- positivity of `τ`
    by_cases hx : |‖x‖ - 1| ≤ w / 2
    · have hB := hbound x (hx.trans (by linarith))
      have hbx : |b x| ≤ M' := by
        linarith [abs_nonneg (‖x‖ * b x), abs_nonneg (fderiv ℝ b x x)]
      exact one_add_mul_pos_of_abs_le (hhb _) hbx (hηM.trans_le (min_le_right m 1))
    · simp [τ, hhw _ (by linarith : w / 2 ≤ |‖x‖ - 1|)]
  · -- positivity of `τ + dτ (x) x`
    by_cases hx : |‖x‖ - 1| ≤ w / 2
    · have hxK : x ∈ K := hx.trans (by linarith)
      rw [hτd x (hKV hxK).1]
      have := one_add_mul_add_mul_add_mul_pos_of_abs_le (min_le_right m 1)
        ((min_le_left m 1).trans (hm x hxK)) (hhb (‖x‖ - 1)) (hhd (‖x‖ - 1)) (hbound x hxK) hηM
      simp only [τ]
      linarith
    · rw [(hτout x (not_le.1 hx)).fderiv_eq]
      simp [τ, hhw _ (by linarith : w / 2 ≤ |‖x‖ - 1|)]
  · -- the radial derivative on the sphere
    have hxU : x ∈ U := (hSV (mem_sphere_zero_iff_norm.2 hx)).1
    rw [hτd x hxU]
    simp [hx, hh0, hhd0, b, a]

end RadialProfile

section RadialReparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {φ : M → ℝ} {ι : F → M}

namespace IsJOrthogonallyAttached

/-- **Radial reparametrization of an attached disc.** Let `F` be a finite-dimensional real inner
product space, `φ : M → ℝ` and `ι : F → M` smooth, and `ι` attached J-orthogonally to
`{φ ≤ 0}`. There are a smooth positive `τ : F → ℝ`, equal to `1` near `0` and on the unit sphere,
with `0 < τ x + dτ x x` everywhere (the radial derivative of `x ↦ τ x • x`), and a smooth
diffeomorphism `σ` of `F` with `σ x = τ x • x`, mapping the open unit ball onto itself, such
that on the unit sphere the derivative of `φ` along the radial direction of `ι ∘ σ` is `-2`.
The disc `ι ∘ σ` is again attached J-orthogonally to `{φ ≤ 0}`. -/
theorem exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two
    (h : IsJOrthogonallyAttached E φ ι) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) :
    ∃ (τ : F → ℝ) (σ : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F), ContDiff ℝ ∞ τ ∧ (∀ x, 0 < τ x) ∧
      τ =ᶠ[𝓝 0] 1 ∧ (∀ x, ‖x‖ = 1 → τ x = 1) ∧ (∀ x, 0 < τ x + fderiv ℝ τ x x) ∧
      (∀ x, σ x = τ x • x) ∧ (∀ x, ‖σ x‖ < 1 ↔ ‖x‖ < 1) ∧
      (∀ x, ‖x‖ = 1 →
        mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (ι ∘ σ) x x) = -2) ∧
      IsJOrthogonallyAttached E φ (ι ∘ σ) := by
  -- The radial derivative of `φ ∘ ι` on the sphere is `dφ (dι x x) < 0`.
  have hg : ContDiff ℝ ∞ (φ ∘ ι) := contMDiff_iff_contDiff.1 (hφ.comp hι)
  obtain ⟨τ, hτ, hτpos, hτ0, hτ1, ⟨R, hR⟩, hd, hτd⟩ :=
    exists_contDiff_fderiv_apply_self_eq_on_sphere hg fun _ ↦ h.fderiv_comp_apply_self_neg
  have hτ' : Differentiable ℝ τ := hτ.differentiable (by simp)
  set σ := radialSmulDiffeomorph (by simp) hτ hd hR
  have hσ (x : F) : σ x = τ x • x := radialSmulDiffeomorph_apply _ _ _ _ x
  have hball (x : F) : ‖σ x‖ < 1 ↔ ‖x‖ < 1 := hσ x ▸ norm_smul_self_lt_iff hτ' hd hτ1 x
  -- On the sphere, `σ` fixes `x` and its differential sends `x` to `(τ x + dτ x x) • x`.
  have hσx (x : F) (hx : ‖x‖ = 1) : σ x = x := by rw [hσ, hτ1 x hx, one_smul]
  have hdσ (x : F) (hx : ‖x‖ = 1) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) σ x x =
      (τ x + fderiv ℝ τ x x) • σ x := by
    rw [mfderiv_radialSmulDiffeomorph_apply, hσx x hx, add_smul]
  have hattached : IsJOrthogonallyAttached E φ (ι ∘ σ) :=
    h.comp_of_mfderiv_apply_self_eq_smul (fun x hx ↦ (hball x).2 hx)
      (fun x hx ↦ by rw [hσx x hx, hx]) fun x hx ↦ ⟨_, hd x, hdσ x hx⟩
  refine ⟨τ, σ, hτ, hτpos, hτ0, hτ1, hd, hσ, hball, fun x hx ↦ ?_, hattached⟩
  have hax := h.fderiv_comp_apply_self_neg hx
  have key : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (ι ∘ σ) x x =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (σ x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) σ x x) :=
    mfderiv_comp_apply x (h.mdifferentiableAt (by rw [hσx x hx, hx]))
      (σ.contMDiff.mdifferentiable (by simp) x) x
  -- `hdσ` gives a multiple of `x` with the scalar action of `F`, not of the tangent space.
  have e : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x ((τ x + fderiv ℝ τ x x) • x : F) =
      (τ x + fderiv ℝ τ x x) • mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x x :=
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).map_smul _ x
  rw [key, hdσ x hx, hσx x hx, e, map_smul, smul_eq_mul, ← h.fderiv_comp_apply_self hx,
    hτ1 x hx, hτd x hx]
  field_simp [hax.ne]
  ring

end IsJOrthogonallyAttached

end RadialReparametrization

section ModelJet

open scoped InnerProductSpace

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
  {φ : M → ℝ} {ι : EuclideanSpace ℝ (Fin k) → M}

namespace IsJOrthogonallyAttached

/-- **The values of `φ` and of the model level agree on the attaching sphere.** Let `ι` be
attached J-orthogonally to `{φ ≤ 0}` and `Φ` a partial diffeomorphism from `ℂᵏ × ℂᵐ` to `M`
with `Φ (modelDisc k m x) = ι x` for a point `x` of the unit sphere. Then
`φ (ι x) = modelLevel k m (Φ.symm (ι x))`: both are `0`. -/
theorem apply_eq_modelLevel_symm_apply (h : IsJOrthogonallyAttached E φ ι)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E)
      (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M n)
    {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) (hsrc : modelDisc k m x ∈ Φ.source)
    (hval : Φ (modelDisc k m x) = ι x) :
    φ (ι x) = modelLevel k m (Φ.symm (ι x)) := by
  rw [show Φ.symm (ι x) = modelDisc k m x from hval ▸ Φ.left_inv hsrc, modelLevel_modelDisc, hx,
    h.eq_zero x hx]
  norm_num

/-- **The differentials of `φ` and of the model level agree on the attaching sphere.** Let `ι` be
attached J-orthogonally to `{φ ≤ 0}`, and let `x` be a point of the unit sphere at which the
radial derivative `dφ (dι x x)` is `-2`. Let `A : ℂᵏ × ℂᵐ → T_(ι x) M` be a real-linear map
that commutes with multiplication by `i`, extends `dι x` along the model disc and maps the second
factor `ℂᵐ` into the kernel of `dφ`, and let `Φ` be a partial diffeomorphism from `ℂᵏ × ℂᵐ` to
`M`, defined at `modelDisc k m x`, with `Φ (modelDisc k m x) = ι x` and differential `A` there.
Then `dφ` at `ι x` is the differential of `modelLevel k m ∘ Φ.symm` at `ι x`. -/
theorem mvfderiv_eq_mvfderiv_modelLevel_comp_symm (h : IsJOrthogonallyAttached E φ ι)
    {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1)
    (hrad : mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x x) = -2)
    {A : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hAI : ∀ v, A (Complex.I • v) = Complex.I • (show E from A v))
    (hAd : A.comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)
    (hA0 : ∀ w, mvfderiv 𝓘(ℝ, E) φ (ι x) (A (0, w)) = 0)
    (hn : n ≠ 0)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E)
      (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M n)
    (hsrc : modelDisc k m x ∈ Φ.source) (hval : Φ (modelDisc k m x) = ι x)
    (hd : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
      (modelDisc k m x) = A) :
    mvfderiv 𝓘(ℝ, E) φ (ι x) = mvfderiv 𝓘(ℝ, E) (modelLevel k m ∘ Φ.symm) (ι x) := by
  set p := modelDisc k m x
  have hsymm : Φ.symm (ι x) = p := hval ▸ Φ.left_inv hsrc
  -- Along `dι x`, `dφ` is the derivative of `g = φ ∘ ι`, which vanishes on the sphere.
  set g : EuclideanSpace ℝ (Fin k) → ℝ := φ ∘ ι
  have hdg (u : EuclideanSpace ℝ (Fin k)) : mvfderiv 𝓘(ℝ, E) φ (ι x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x u) = fderiv ℝ g x u :=
    (h.fderiv_comp_apply hx u).symm
  -- The restriction of `g` to the sphere is constant, so `dg x u = dg x x * ⟪x, u⟫ = -2 ⟪x, u⟫`.
  have hreal (u : EuclideanSpace ℝ (Fin k)) : fderiv ℝ g x u = -2 * ⟪x, u⟫_ℝ := by
    have hgd : DifferentiableAt ℝ g x :=
      ((h.mdifferentiableAt_apply hx).comp x (h.mdifferentiableAt hx)).differentiableAt
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun hk ↦ by subst hk; simp [Subsingleton.elim x 0] at hx
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (l + 1))) = l + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 := by simp [hx]
    have hcrit : (⟨x, hxs⟩ : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) ∈
        TauCeti.criticalPoints (𝓡 l)
          (g ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 → _)) := by
      have hc : g ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 → _) = fun _ ↦ 0 :=
        funext fun y ↦ h.eq_zero y (by simp)
      rw [hc, TauCeti.criticalPoints_const]
      trivial
    rw [TauCeti.fderiv_apply_eq_mul_inner_of_mem_criticalPoints_comp_coe_sphere (p := ⟨x, hxs⟩)
      hgd hcrit u, h.fderiv_comp_apply_self hx, hrad]
  -- On every vector, `dφ ∘ A` is the differential of the model level at `p`.
  have hA (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      mvfderiv 𝓘(ℝ, E) φ (ι x) (A v) = fderiv ℝ (modelLevel k m) p v := by
    set a := modelDiscProj k m v
    set b := modelImProj k m v
    have hv : v = modelDisc k m a + Complex.I • modelDisc k m b + (0, v.2) :=
      (modelDisc_modelDiscProj_add_I_smul_modelDisc_modelImProj_add v).symm
    have hAm (u : EuclideanSpace ℝ (Fin k)) :
        A (modelDisc k m u) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x u := by
      rw [← hAd, mfderiv_modelDisc]
      exact (ContinuousLinearMap.comp_apply _ _ _).symm
    have h1 : mvfderiv 𝓘(ℝ, E) φ (ι x) (A (modelDisc k m a)) = -2 * ⟪x, a⟫_ℝ :=
      (congrArg _ (hAm a)).trans ((hdg a).trans (hreal a))
    have h2 : mvfderiv 𝓘(ℝ, E) φ (ι x) (A (Complex.I • modelDisc k m b)) = 0 :=
      (congrArg _ ((hAI _).trans (congrArg _ (hAm b)))).trans (h.mvfderiv_I_smul_mfderiv x hx b)
    conv_lhs => rw [hv, map_add A, map_add A, map_add (mvfderiv 𝓘(ℝ, E) φ (ι x)),
      map_add (mvfderiv 𝓘(ℝ, E) φ (ι x)), h1, h2, hA0]
    rw [fderiv_modelLevel_apply]
    simp [p, a, PiLp.inner_apply, mul_comm, Finset.mul_sum]
  -- The same holds for the model level read through `Φ`, since `dΦ⁻¹ (ι x)` undoes `A`.
  have hιt : ι x ∈ Φ.target := hval ▸ Φ.map_source hsrc
  have hB (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      mvfderiv 𝓘(ℝ, E) (modelLevel k m ∘ Φ.symm) (ι x) (A v) =
        fderiv ℝ (modelLevel k m) p v := by
    have hv := Φ.mfderiv_symm_apply_mfderiv_apply hn hsrc v
    rw [hd, hval] at hv
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (hsymm ▸ (contDiff_modelLevel (n := 1)).differentiable one_ne_zero p)
      (Φ.symm.mdifferentiableAt hn hιt), mvfderiv_apply_eq_mfderiv_apply, hsymm]
    exact congrArg _ hv
  -- Every tangent vector at `ι x` is `A v` for `v = dΦ⁻¹ (ι x) w`.
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw := Φ.mfderiv_apply_mfderiv_symm_apply hn hιt w
  rw [hsymm, hd] at hw
  exact (congrArg _ hw).symm.trans ((hA _).trans ((hB _).symm.trans (congrArg _ hw)))

end IsJOrthogonallyAttached

end ModelJet

section ModelLevel

open TauCeti

variable {k m : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 2 M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {N : ℕ}

/-- **The model handle function through the chart along a disc.** Let `Φ` be a smooth partial
diffeomorphism from `ℂᵏ × ℂᵐ` to `M` that is holomorphic to order `N ≥ 2` along the core, as
`SymplecticGeometry.exists_modelChart` gives it, and let `0 < b` and `a < b`. Then there is
`γ₀ ∈ (0, 1]` such that, for `0 < γ < γ₀`, the handle `{p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in
the source of `Φ`, and `(c₀ + Ψ) ∘ Φ⁻¹` is strictly plurisubharmonic at `Φ p` for every
constant `c₀` and every `p` in the handle, where `Ψ = modelHandle k m a b` and
`(s, t) = shape p`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ c₀ : ℝ, ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        IsManifoldStrictlyPlurisubharmonicAt E
          ((fun q ↦ c₀ + modelHandle k m a b q) ∘ Φ.symm) (Φ p) := by
  -- The handles of width at most `1` are bounded, so the model handle function has a margin on
  -- them; adding `c₀` changes neither its derivatives nor its Levi form.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_setOfPred_shape_le (k := k) (m := m) (1 ^ 2) ((1 + 1) ^ 2)).isBounded
  obtain ⟨c, hc, hmargin⟩ :=
    exists_pos_mul_max_norm_le_re_leviForm_modelHandle (k := k) (m := m) hb hab R
  obtain ⟨γ₀, hγ₀, h⟩ :=
    isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm Φ hΦ hc (N₀ := 0) hN
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ⟨(h γ hγ).1, fun c₀ p ht hs ↦ ?_⟩⟩
  have hd : fderiv ℝ (fun q ↦ c₀ + modelHandle k m a b q) = fderiv ℝ (modelHandle k m a b) :=
    funext fun _ ↦ fderiv_const_add c₀
  refine (h γ hγ).2 _ (contDiff_const.add (contDiff_modelHandle a b)) (fun q ht' hs' ↦ ?_) p ht hs
  have hq := hR q (setOfPred_shape_le_subset_setOfPred_shape_le hγ.1.le
    (hγ.2.le.trans hγ₀.2) ⟨ht', hs'⟩)
  refine ⟨(isStrictlyPlurisubharmonicAt_const_add_iff _ _ _).2
    (isStrictlyPlurisubharmonicAt_modelHandle hb hab q), fun v ↦ ?_⟩
  simpa [hd] using hmargin q hq v

/-- **The model level through the chart along a disc.** Let `Φ` be a smooth partial
diffeomorphism from `ℂᵏ × ℂᵐ` to `M` that is holomorphic to order `N ≥ 2` along the core, as
`SymplecticGeometry.exists_modelChart` gives it. Then there is `γ₀ ∈ (0, 1]` such that, for
`0 < γ < γ₀`, the handle `{p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in the source of `Φ`, and
`φ₀ ∘ Φ⁻¹` is strictly plurisubharmonic at `Φ p` for every `p` in the handle, where
`φ₀ = modelLevel k m` and `(s, t) = shape p`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        IsManifoldStrictlyPlurisubharmonicAt E (modelLevel k m ∘ Φ.symm) (Φ p) := by
  obtain ⟨γ₀, hγ₀, h⟩ :=
    exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm Φ hΦ hN
      two_pos one_lt_two
  rw [modelLevel_eq]
  exact ⟨γ₀, hγ₀, fun γ hγ ↦ ⟨(h γ hγ).1, (h γ hγ).2 1⟩⟩

/-- **An open neighbourhood of the attaching sphere on which the model handle function is
strictly plurisubharmonic.** For `Φ` as in
`exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm`, and
`0 < b`, `a < b`, there is an open set `V ⊆ Φ.target` of `M` that contains the image under
`Φ ∘ ι₀` of the unit sphere, at every point of which `(c₀ + modelHandle k m a b) ∘ Φ⁻¹` is
strictly plurisubharmonic for every constant `c₀`. -/
theorem
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    ∃ V : Set M, IsOpen V ∧ V ⊆ Φ.target ∧ Φ '' (modelDisc k m '' sphere 0 1) ⊆ V ∧
      ∀ c₀ : ℝ, ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E
        ((fun q ↦ c₀ + modelHandle k m a b q) ∘ Φ.symm) x := by
  obtain ⟨γ₀, hγ₀, h⟩ :=
    exists_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm Φ hΦ hN
      hb hab
  have hγ : γ₀ / 2 ∈ Ioo 0 γ₀ := ⟨half_pos hγ₀.1, half_lt_self hγ₀.1⟩
  obtain ⟨hsub, hpsh⟩ := h _ hγ
  set U := {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
    (shape p).2 < (γ₀ / 2) ^ 2 ∧ (shape p).1 < (1 + γ₀ / 2) ^ 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_shape.snd continuous_const).inter
      (isOpen_lt continuous_shape.fst continuous_const)
  have hUs : U ⊆ Φ.source := fun p hp ↦ hsub ⟨hp.1.le, hp.2.le⟩
  refine ⟨Φ '' U, Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hUs,
    ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Φ.map_source (hUs hp)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨modelDisc k m x, ⟨?_, ?_⟩, rfl⟩
    · simp [hγ.1]
    · simp only [shape_modelDisc, mem_sphere_zero_iff_norm.1 hx]
      nlinarith [hγ.1]
  · rintro c₀ _ ⟨p, hp, rfl⟩
    exact hpsh c₀ p hp.1.le hp.2.le

/-- **An open neighbourhood of the attaching sphere on which the model level is strictly
plurisubharmonic.** For `Φ` as in
`exists_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm`, there is an open
set `V ⊆ Φ.target` of `M` that contains the image under `Φ ∘ ι₀` of the unit sphere, at every
point of which `modelLevel k m ∘ Φ⁻¹` is strictly plurisubharmonic. -/
theorem exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) :
    ∃ V : Set M, IsOpen V ∧ V ⊆ Φ.target ∧ Φ '' (modelDisc k m '' sphere 0 1) ⊆ V ∧
      ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E (modelLevel k m ∘ Φ.symm) x := by
  obtain ⟨V, hV, hVt, hsph, h⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm
      Φ hΦ hN two_pos one_lt_two
  rw [modelLevel_eq]
  exact ⟨V, hV, hVt, hsph, h 1⟩

end ModelLevel

section NormalFormData

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E) in
/-- **A radially reparametrized disc with a model chart along it.** For `φ : M → ℝ`, a disc
`ι : ℝᵏ → M`, a complex subspace `C` of `E` and an order `N`, this bundles
* a radial reparametrization `reparam x = radialFactor x • x` of the disc, with `radialFactor`
  smooth and positive, equal to `1` near `0` and on the unit sphere; it keeps the open unit
  ball, and `ι ∘ reparam` is attached J-orthogonally to `{φ ≤ 0}`;
* a chart `chart` with `chart (modelDisc k m x) = ι (reparam x)`, holomorphic to order `N` along
  the core, whose differential at `0` sends `0 × ℂᵐ` into `C`, and such that `φ ∘ chart` has the
  derivative of `modelLevel k m` at the points `modelDisc k m x` with `‖x‖ = 1`.

`NormalFormChart` extends it, and the chart of
`IsJOrthogonallyAttached.exists_modelSurround_implant` is its case `N = 8`. -/
@[ext]
structure RadialModelChart (m : ℕ) (φ : M → ℝ) (ι : EuclideanSpace ℝ (Fin k) → M)
    (C : Submodule ℂ E) (N : ℕ) where
  /-- The radial factor `τ` of the reparametrization `x ↦ τ x • x`. -/
  radialFactor : EuclideanSpace ℝ (Fin k) → ℝ
  contDiff_radialFactor : ContDiff ℝ ∞ radialFactor
  radialFactor_pos (x) : 0 < radialFactor x
  radialFactor_eventuallyEq_one : radialFactor =ᶠ[𝓝 0] 1
  radialFactor_eq_one (x) : ‖x‖ = 1 → radialFactor x = 1
  /-- The radial reparametrization `σ` of the disc. -/
  reparam : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)
  reparam_apply (x) : reparam x = radialFactor x • x
  norm_reparam_lt_one_iff (x) : ‖reparam x‖ < 1 ↔ ‖x‖ < 1
  isJOrthogonallyAttached : IsJOrthogonallyAttached E φ (ι ∘ reparam)
  /-- The chart `Φ` along `ι ∘ σ`. -/
  chart : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞
  chart_modelDisc (x) : chart (modelDisc k m x) = (ι ∘ reparam) x
  isHolomorphicToOrderAlongCore_chart : IsHolomorphicToOrderAlongCore N chart
  mfderiv_chart_zero_zero_prod_mem (w) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) chart 0 (0, w) ∈ C
  fderiv_comp_chart_modelDisc (x) : ‖x‖ = 1 →
    fderiv ℝ (φ ∘ chart) (modelDisc k m x) = fderiv ℝ (modelLevel k m) (modelDisc k m x)

namespace RadialModelChart

variable {m : ℕ} {φ : M → ℝ} {ι : EuclideanSpace ℝ (Fin k) → M} {C : Submodule ℂ E} {N : ℕ}
  (D : RadialModelChart E m φ ι C N)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The radial reparametrization fixes every point of the unit sphere. -/
theorem reparam_eq_self {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) : D.reparam x = x := by
  rw [D.reparam_apply, D.radialFactor_eq_one x hx, one_smul]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The radial reparametrization fixes the centre of the disc. -/
@[simp]
theorem reparam_zero : D.reparam 0 = 0 := by
  rw [D.reparam_apply, smul_zero]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The chart sends the origin to the centre of the disc. -/
@[simp]
theorem chart_zero : D.chart 0 = ι 0 := by
  simpa using D.chart_modelDisc 0

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The radial reparametrization maps the closed unit ball onto itself. -/
theorem image_reparam_closedBall : D.reparam '' closedBall 0 1 = closedBall 0 1 :=
  D.reparam.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using D.norm_reparam_lt_one_iff)
    fun _ hx ↦ D.reparam_eq_self (by simpa using hx)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The inverse of the radial reparametrization keeps the closed unit ball and its complement. -/
theorem norm_reparam_symm_le_one_iff (x : EuclideanSpace ℝ (Fin k)) :
    ‖D.reparam.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have h : D.reparam (D.reparam.symm x) ∈ D.reparam '' closedBall 0 1 ↔
      D.reparam.symm x ∈ closedBall 0 1 :=
    D.reparam.injective.mem_set_image
  rw [D.image_reparam_closedBall, D.reparam.apply_symm_apply] at h
  simpa only [mem_closedBall_zero_iff] using h.symm

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The chart maps a set containing the points `modelDisc k m z` of the core with `‖z‖ ≤ 1` onto
a set containing the closed disc `ι '' closedBall 0 1`. -/
theorem image_closedBall_subset_image_chart
    {S : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))}
    (hS : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, modelDisc k m z ∈ S) :
    ι '' closedBall 0 1 ⊆ D.chart '' S := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨modelDisc k m (D.reparam.symm x), hS _ ?_, ?_⟩
  · simpa only [mem_closedBall_zero_iff, D.norm_reparam_symm_le_one_iff] using hx
  · rw [D.chart_modelDisc, Function.comp_apply, D.reparam.apply_symm_apply]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- `RadialModelChart.image_closedBall_subset_image_chart` for a disc `ι ∘ L` read through a
linear isometry equivalence `L : ℝᵏ ≃ F`: the chart maps a set containing the points
`modelDisc k m z` of the core with `‖z‖ ≤ 1` onto a set containing `ι '' closedBall 0 1`. -/
theorem image_closedBall_subset_image_chart_of_comp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ι : F → M} {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    (D : RadialModelChart E m φ (ι ∘ L) C N)
    {S : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))}
    (hS : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, modelDisc k m z ∈ S) :
    ι '' closedBall 0 1 ⊆ D.chart '' S := by
  have h := D.image_closedBall_subset_image_chart hS
  rwa [image_comp, L.image_closedBall, map_zero] at h

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The disc `ι ∘ σ` has the same boundary sphere as `ι`. -/
theorem image_sphere_comp_reparam : (ι ∘ D.reparam) '' sphere 0 1 = ι '' sphere 0 1 :=
  image_congr fun _ hx ↦ congrArg ι (D.reparam_eq_self (by simpa using hx))

end RadialModelChart

variable (E) in
/-- **The chart of the normal form near the attaching sphere.** For `φ : M → ℝ` and a disc
`ι : ℝᵏ → M`, a complex subspace `C` of `E`, an open set `O` of `M` and an order `N`, this
bundles the data of `IsJOrthogonallyAttached.exists_normalForm` that does not depend on the open
set in which `φ` is changed: a `RadialModelChart E m φ ι C N`, that is a radial
reparametrization `reparam x = radialFactor x • x` of the disc and a chart `chart` along
`ι ∘ reparam`, such that moreover
* `0 < radialFactor x + d(radialFactor) x x`, and the radial derivative of `φ` along
  `ι ∘ reparam` is `-2` on the sphere;
* there is a frame `frame x : ℂᵏ × ℂᵐ → T_(ι (reparam x)) M` along `ι ∘ reparam`, smooth in
  tangent coordinates, invertible and complex linear, extending `d(ι ∘ reparam)` along the model
  disc, and whose second factor lies in the kernel of `dφ` on the sphere;
* the chart has target in `O` and differential `frame x` at `modelDisc k m x`. -/
@[ext]
structure NormalFormChart (m : ℕ) (φ : M → ℝ) (ι : EuclideanSpace ℝ (Fin k) → M)
    (C : Submodule ℂ E) (O : Set M) (N : ℕ) extends RadialModelChart E m φ ι C N where
  radialFactor_add_fderiv_apply_self_pos (x) : 0 < radialFactor x + fderiv ℝ radialFactor x x
  mvfderiv_mfderiv_apply_self_eq_neg_two (x) : ‖x‖ = 1 → mvfderiv 𝓘(ℝ, E) φ ((ι ∘ reparam) x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ reparam) x x) = -2
  /-- The adapted frame `A` along `ι ∘ σ`. -/
  frame (x) : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
    TangentSpace 𝓘(ℝ, E) ((ι ∘ reparam) x)
  contMDiffAt_inTangentCoordinates_frame (x₀) : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) ∞
    (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (modelDisc k m) (ι ∘ reparam) frame x₀) x₀
  isInvertible_frame (x) : (frame x).IsInvertible
  frame_I_smul (x v) : frame x (Complex.I • v) = ofComplexManifold E M ((ι ∘ reparam) x) (frame x v)
  frame_comp_mfderiv_modelDisc (x) : (frame x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ reparam) x
  mvfderiv_frame_zero_prod_eq_zero (x) : ‖x‖ = 1 →
    ∀ w, mvfderiv 𝓘(ℝ, E) φ ((ι ∘ reparam) x) (frame x (0, w)) = 0
  chart_target_subset : chart.target ⊆ O
  mfderiv_chart_modelDisc (x) : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    𝓘(ℝ, E) chart (modelDisc k m x) = frame x

variable (E) in
/-- **The model level interpolated into a function in an open set.** For `φ : M → ℝ`, a disc
`ι : ℝᵏ → M`, a chart `Φ` from `ℂᵏ × ℂᵐ` to `M`, an open set `U` and `η`, this bundles open sets
`V ⊆ W ⊆ U ∩ Φ.target` with `ι '' sphere 0 1 ⊆ V`, and a smooth `θ : M → ℝ` equal to
`modelLevel k m ∘ Φ.symm` on `V`, to `φ` near every point outside `W`, between the two on `W`,
strictly plurisubharmonic on `W ∪ {θ ≤ 0}`, without critical points in `W`, such that `ι` is
attached J-orthogonally to `{θ ≤ 0}`, and such that at every `p ∈ Φ.source` the derivative of
`θ ∘ Φ` is within `η * ‖fderiv ℝ (φ ∘ Φ) p‖` of a convex combination of those of `φ ∘ Φ` and
`modelLevel k m`. -/
@[ext]
structure ModelLevelInterpolation {m : ℕ} (φ : M → ℝ) (ι : EuclideanSpace ℝ (Fin k) → M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞) (U : Set M)
    (η : ℝ) where
  /-- The open set `V` near the sphere on which `θ` is the model level. -/
  inner : Set M
  /-- The open set `W` outside which `θ` is `φ`. -/
  outer : Set M
  isOpen_inner : IsOpen inner
  isOpen_outer : IsOpen outer
  image_sphere_subset_inner : ι '' sphere 0 1 ⊆ inner
  inner_subset_outer : inner ⊆ outer
  outer_subset : outer ⊆ U ∩ Φ.target
  /-- The interpolated function `θ`. -/
  level : M → ℝ
  contMDiff_level : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ level
  eqOn_level : EqOn level (modelLevel k m ∘ Φ.symm) inner
  level_eventuallyEq (x) : x ∉ outer → level =ᶠ[𝓝 x] φ
  min_le_level (x) : x ∈ outer → min (φ x) (modelLevel k m (Φ.symm x)) ≤ level x
  level_le_max (x) : x ∈ outer → level x ≤ max (φ x) (modelLevel k m (Φ.symm x))
  isManifoldStrictlyPlurisubharmonicAt_level (x) : x ∈ outer ∪ {x | level x ≤ 0} →
    IsManifoldStrictlyPlurisubharmonicAt E level x
  mvfderiv_level_ne_zero (x) : x ∈ outer → mvfderiv 𝓘(ℝ, E) level x ≠ 0
  isJOrthogonallyAttached_level : IsJOrthogonallyAttached E level ι
  exists_norm_fderiv_level_comp_chart_sub_le (p) : p ∈ Φ.source → ∃ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (level ∘ Φ) p - ((1 - t) • fderiv ℝ (φ ∘ Φ) p +
      t • fderiv ℝ (modelLevel k m) p)‖ ≤ η * ‖fderiv ℝ (φ ∘ Φ) p‖

/-- **The interpolated level of the normal form in an open set.** Given the chart `D` of the
normal form, an open set `U` and `η`, the data of `IsJOrthogonallyAttached.exists_normalForm`
chosen for `U`: a `ModelLevelInterpolation` for the disc `ι ∘ D.reparam` and the chart
`D.chart`. -/
abbrev NormalFormLevel {m : ℕ} {φ : M → ℝ} {ι : EuclideanSpace ℝ (Fin k) → M}
    {C : Submodule ℂ E} {O : Set M} {N : ℕ} (D : NormalFormChart E m φ ι C O N) (U : Set M)
    (η : ℝ) :=
  ModelLevelInterpolation E φ (ι ∘ D.reparam) D.chart U η

end NormalFormData

section NormalForm

open Module TauCeti TauCeti.SmoothAlmostComplexStructure

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] {φ : M → ℝ} {N : ℕ}

namespace IsJOrthogonallyAttached

/-- The interpolation step of `exists_normalForm`: for a disc whose radial derivative of `φ` is
`-2` on the sphere, and a chart `Φ` along it with an adapted frame, `φ` is joined to
`modelLevel k m ∘ Φ.symm` near the sphere, and the differential of the result read through `Φ`
is a convex combination of those of `φ ∘ Φ` and `modelLevel k m` up to `η ‖d(φ ∘ Φ)‖`. -/
private theorem exists_interpolate_modelLevel {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (h : IsJOrthogonallyAttached E φ ι)
    (hrad : ∀ x, ‖x‖ = 1 →
      mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x x) = -2)
    {A : ∀ x, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) (ι x)}
    (hAI : ∀ x v, A x (Complex.I • v) = Complex.I • (show E from A x v))
    (hAd : ∀ x, (A x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)
    (hA0 : ∀ x, ‖x‖ = 1 → ∀ w, mvfderiv 𝓘(ℝ, E) φ (ι x) (A x (0, w)) = 0)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hval : ∀ x, Φ (modelDisc k m x) = ι x)
    (hd : ∀ x, mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
      (modelDisc k m x) = A x)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N)
    {U : Set M} (hU : IsOpen U) (hιU : ι '' sphere 0 1 ⊆ U) {η : ℝ} (hη : 0 < η) :
    Nonempty (ModelLevelInterpolation E φ ι Φ U η) := by
  -- For `k = 0` the sphere is empty, and `θ = φ`.
  obtain _ | j := k
  · have hs : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by simp [Subsingleton.elim x 0] at hx
    refine ⟨{ inner := ∅
              outer := ∅
              isOpen_inner := isOpen_empty
              isOpen_outer := isOpen_empty
              image_sphere_subset_inner := by simp [hs]
              inner_subset_outer := subset_rfl
              outer_subset := empty_subset _
              level := φ
              contMDiff_level := hφ
              eqOn_level := eqOn_empty _ _
              level_eventuallyEq _ _ := EventuallyEq.rfl
              min_le_level _ hx := hx.elim
              level_le_max _ hx := hx.elim
              isManifoldStrictlyPlurisubharmonicAt_level := ?_
              mvfderiv_level_ne_zero _ hx := hx.elim
              isJOrthogonallyAttached_level := h
              exists_norm_fderiv_level_comp_chart_sub_le p _ :=
                ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩ }⟩
    · rintro x (hx | hx)
      exacts [hx.elim, hφs x hx]
    · simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, norm_zero]
      positivity
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsrc := hΦ.range_modelDisc_subset_source
  set ψ := modelLevel (j + 1) m ∘ Φ.symm
  -- The model level through `Φ` is strictly plurisubharmonic on an open `V₁ ⊇ ι '' sphere 0 1`.
  obtain ⟨V₁, hV₁, hV₁t, hsV₁, hψs⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm Φ hΦ hN
  have hsph : Φ '' (modelDisc (j + 1) m '' sphere 0 1) = ι '' sphere 0 1 := by
    rw [image_image]
    exact image_congr fun x _ ↦ hval x
  -- The sphere, embedded by `ι`, as a totally real submanifold.
  set ιs : sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 → M := ι ∘ (↑)
  have hιs : IsSmoothEmbedding (𝓡 j) 𝓘(ℝ, E) ∞ ιs :=
    hι.comp_of_boundaryless isSmoothEmbedding_coe_sphere (by simp)
  have hιsR (y) (_ : y ∈ univ) :
      IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ιs y)).toLinearMap
        (LinearMap.range (mfderiv (𝓡 j) 𝓘(ℝ, E) ιs y).toLinearMap) :=
    (hιR y).range_mfderiv_comp (hι.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
  have hK : ιs '' univ = ι '' sphere 0 1 := by
    rw [image_univ, range_comp, Subtype.range_coe]
  have hψsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ V₁ :=
    (contDiff_modelLevel.contMDiff.comp_contMDiffOn Φ.symm.contMDiffOn).mono hV₁t
  -- `φ` is strictly plurisubharmonic on the sphere, which lies in `{φ = 0}`.
  have hφsph (x) (hx : x ∈ ι '' sphere 0 1) : φ x = 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.eq_zero y (by simpa using hy)
  -- The 1-jets of `φ` and `ψ` agree on the sphere.
  have hjet : ∀ᶠ y in 𝓝ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)),
      φ (ιs y) = ψ (ιs y) ∧ mvfderiv 𝓘(ℝ, E) φ (ιs y) = mvfderiv 𝓘(ℝ, E) ψ (ιs y) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hy : ‖(y : EuclideanSpace ℝ (Fin (j + 1)))‖ = 1 := by simp
    exact ⟨h.apply_eq_modelLevel_symm_apply Φ hy (hsrc (mem_range_self _)) (hval _),
      h.mvfderiv_eq_mvfderiv_modelLevel_comp_symm hy (hrad _ hy) (hAI _) (hAd _) (hA0 _ hy)
        (by simp) Φ (hsrc (mem_range_self _)) (hval _) (hd _)⟩
  -- `φ` has no critical point on the sphere, where its radial derivative is `-2`.
  have hcrit (x) (hx : x ∈ ιs '' univ) : mvfderiv 𝓘(ℝ, E) φ x ≠ 0 := by
    rw [hK] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    intro h0
    have := h.mvfderiv_mfderiv_self_neg y (by simpa using hy)
    have h0' : mvfderiv 𝓘(ℝ, E) φ (ι y) = 0 := h0
    rw [h0'] at this
    simp at this
  obtain ⟨V, W, hV, hW, hKV, hVW, hWUO, θ, hθ, hθψ, hθφ, hθs, hθb, hθc, hθη⟩ :=
    hιs.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate_norm_fderiv_comp_sub_le
      isCompact_univ hιsR hV₁ (by rw [hK, ← hsph]; exact hsV₁) hφ.contMDiffOn hψsm
      (fun x hx ↦ hφs x (hφsph x (by rwa [hK] at hx)).le)
      (fun x hx ↦ hψs x (hsV₁ (by rwa [hsph, ← hK]))) hjet hU (by rwa [hK]) hcrit Φ (by simp)
      (by rw [hK, ← hsph]; exact hsV₁.trans hV₁t) hη
  rw [hK] at hKV
  -- `θ` is the model level near the sphere, so the attachment of the model carries over.
  have hmodel := isJOrthogonallyAttached_modelLevel_comp_symm (by simp) Φ
    (fun _ ⟨x, _, hx⟩ ↦ hx ▸ hsrc (mem_range_self x)) fun x _ v ↦ by rw [hd x]; exact hAI x v
  rw [show Φ ∘ modelDisc (j + 1) m = ι from funext hval] at hmodel
  refine ⟨{ inner := V
            outer := W
            isOpen_inner := hV
            isOpen_outer := hW
            image_sphere_subset_inner := hKV
            inner_subset_outer := hVW
            outer_subset _ hx := ⟨(hWUO hx).1.1, (hWUO hx).2⟩
            level := θ
            contMDiff_level := fun x ↦ ?_
            eqOn_level := hθψ
            level_eventuallyEq := hθφ
            min_le_level x _ := (hθb x).1
            level_le_max x _ := (hθb x).2
            isManifoldStrictlyPlurisubharmonicAt_level := ?_
            mvfderiv_level_ne_zero := hθc
            isJOrthogonallyAttached_level := ?_
            exists_norm_fderiv_level_comp_chart_sub_le p hp := ?_ }⟩
  · by_cases hx : x ∈ V₁
    · exact hθ.contMDiffAt (hV₁.mem_nhds hx)
    · exact (hφ x).congr_of_eventuallyEq (hθφ x fun hxW ↦ hx (hWUO hxW).1.2)
  · rintro x (hx | hx)
    · exact hθs x hx
    by_cases hxW : x ∈ W
    · exact hθs x hxW
    exact (hφs x ((hθφ x hxW).eq_of_nhds ▸ hx)).congr_of_eventuallyEq (hθφ x hxW)
  · exact hmodel.congr_of_eventuallyEq
      (fun x hx ↦ eventuallyEq_of_mem (hV.mem_nhds (hKV ⟨x, by simpa using hx, rfl⟩)) hθψ)
      fun x hx ↦ (lt_min (h.pos x hx) (hmodel.pos x hx)).trans_le (hθb _).1
  · -- On the open set `Φ.source`, `ψ ∘ Φ` is the model level.
    rw [(Φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp (f := modelLevel (j + 1) m)
      hp).fderiv_eq]
    exact hθη p hp

/-- **The normal form of `φ` near the attaching sphere.** Let `M` be a Hausdorff complex manifold
modelled on `E`, with `dim_ℂ E = k + m`, and `φ : M → ℝ` smooth and strictly plurisubharmonic on
`{φ ≤ 0}`. Let `ι : ℝᵏ → M` be a smooth embedding with totally real tangent images, attached
J-orthogonally to `{φ ≤ 0}`. Let `C` be a complex subspace of `E` complementary to the complex
span of the tangent image of `ι` at `0`, let `O ⊇ range ι` be open, and let `2 ≤ N` and
`0 < η`. Then there is `D : NormalFormChart E m φ ι C O N`, made of:
* a radial reparametrization `σ x = τ x • x` of the disc, as in
  `exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two`, with `0 < τ x + dτ x x` everywhere,
  after which the radial derivative of `φ` along `ι ∘ σ` is `-2` on the sphere and `ι ∘ σ` is
  still attached J-orthogonally;
* a frame `A` along `ι ∘ σ` as in `exists_complexFrame_mfderiv_ker`;
* a chart `Φ` along `ι ∘ σ` with differential `A` along the core, holomorphic to order `N`
  along the core and with target in `O`, as `exists_modelChart` gives it, whose differential at
  `0` sends `0 × ℂᵐ` into `C`, and such that `φ ∘ Φ` and `modelLevel k m` have the same
  derivative at every point `modelDisc k m x` with `‖x‖ = 1`;

and then, for every open `U ⊇ ι '' sphere 0 1`, a `NormalFormLevel D U η`, made of:
* open sets `V ⊆ W ⊆ U ∩ Φ.target` with `ι '' sphere 0 1 ⊆ V`, and a smooth `θ : M → ℝ` equal to
  the model level `modelLevel k m ∘ Φ.symm` on `V`, to `φ` near every point outside `W`, lying
  between the two on `W`, strictly plurisubharmonic on `W ∪ {θ ≤ 0}`, without critical points
  in `W`, and such that `ι ∘ σ` is attached J-orthogonally to `{θ ≤ 0}`;
* at every `p ∈ Φ.source`, some `t ∈ [0, 1]` such that `fderiv ℝ (θ ∘ Φ) p` differs from
  `(1 - t) • fderiv ℝ (φ ∘ Φ) p + t • fderiv ℝ (modelLevel k m) p` by at most
  `η * ‖fderiv ℝ (φ ∘ Φ) p‖`. -/
theorem exists_normalForm (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hdim : finrank ℂ E = k + m) (h : IsJOrthogonallyAttached E φ ι) {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ
      (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0) : Set E)) C)
    {O : Set M} (hO : IsOpen O) (hιO : range ι ⊆ O) (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ D : NormalFormChart E m φ ι C O N,
      ∀ U : Set M, IsOpen U → ι '' sphere 0 1 ⊆ U → Nonempty (NormalFormLevel D U η) := by
  -- The radial reparametrization, and the disc `ι' = ι ∘ σ`. None of `σ`, the frame and the
  -- chart depends on `U`, which only enters the interpolation.
  obtain ⟨τ, σ, hτ, hτpos, hτ0, hτ1, hτd, hσ, hball, hrad, h'⟩ :=
    h.exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two hφ hι.contMDiff
  have hσs (x : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖ = 1) : σ x = x := by
    rw [hσ, hτ1 x hx, one_smul]
  have hι' : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ (ι ∘ σ) :=
    isSmoothEmbedding_comp_diffeomorph σ hι
  have hιR' (x) : IsTotallyReal ((ofComplexManifold E M).toEndomorphism ((ι ∘ σ) x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ σ) x).toLinearMap) :=
    (hιR (σ x)).range_mfderiv_comp (hι.contMDiff.mdifferentiableAt (by simp))
      (σ.contMDiff.mdifferentiableAt (by simp))
  replace hrad (x) (hx : ‖x‖ = 1) : mvfderiv 𝓘(ℝ, E) φ ((ι ∘ σ) x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ σ) x x) = -2 := by
    rw [Function.comp_apply, hσs x hx]
    exact hrad x hx
  have hsph : (ι ∘ σ) '' sphere 0 1 = ι '' sphere 0 1 :=
    image_congr fun x hx ↦ congrArg ι (hσs x (by simpa using hx))
  -- The adapted frame and the chart along `ι'`.
  -- Since `τ = 1` near `0`, `ι ∘ σ` agrees with `ι` near `0`, so `C` is a complement for `ι ∘ σ`.
  have hC' : IsCompl (Submodule.span ℂ
      (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ σ) 0) : Set E)) C := by
    have hισ : ι ∘ σ =ᶠ[𝓝 0] ι := by
      filter_upwards [hτ0] with x hx
      rw [Function.comp_apply, hσ, hx, Pi.one_apply, one_smul]
    rwa [hισ.mfderiv_eq]
  obtain ⟨A, hA, hAinv, hAI, hAd, hA0, hAC⟩ :=
    h'.exists_complexFrame_mfderiv_ker hι'.isImmersion hιR' hdim hC' hφ
  have hAI' (x) (v) : A x (Complex.I • v) = Complex.I • (show E from A x v) :=
    (hAI x v).trans (ofComplexManifold_apply _ _)
  obtain ⟨Φ, htgt, hval, hd, hΦ⟩ :=
    exists_modelChart hι'.contMDiff hι'.isEmbedding.isInducing hA hAinv hAd hAI' hO
      ((range_comp_subset_range _ _).trans hιO) N
  have hΦC (w) : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ 0
      (0, w) ∈ C := by
    rw [← map_zero (modelDisc k m), hd]
    exact hAC w
  -- On the sphere of the core, `dφ` is the differential of `modelLevel k m ∘ Φ.symm`, and
  -- `(modelLevel k m ∘ Φ.symm) ∘ Φ` is the model level near the core.
  have hφΦ (x : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖ = 1) :
      fderiv ℝ (φ ∘ Φ) (modelDisc k m x) = fderiv ℝ (modelLevel k m) (modelDisc k m x) := by
    have hp := hΦ.range_modelDisc_subset_source (mem_range_self x)
    have heq := h'.mvfderiv_eq_mvfderiv_modelLevel_comp_symm hx (hrad x hx) (hAI' x) (hAd x)
      (hA0 x hx) (by simp) Φ hp (hval x) (hd x)
    have hlev : fderiv ℝ (modelLevel k m) (modelDisc k m x) =
        fderiv ℝ ((modelLevel k m ∘ Φ.symm) ∘ Φ) (modelDisc k m x) :=
      (Φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp hp).fderiv_eq
    rw [hlev]
    rw [← hval x] at heq
    exact Φ.fderiv_comp_eq_of_mvfderiv_eq (by simp) hp heq
  refine ⟨{ radialFactor := τ
            contDiff_radialFactor := hτ
            radialFactor_pos := hτpos
            radialFactor_eventuallyEq_one := hτ0
            radialFactor_eq_one := hτ1
            radialFactor_add_fderiv_apply_self_pos := hτd
            reparam := σ
            reparam_apply := hσ
            norm_reparam_lt_one_iff := hball
            mvfderiv_mfderiv_apply_self_eq_neg_two := hrad
            isJOrthogonallyAttached := h'
            frame := A
            contMDiffAt_inTangentCoordinates_frame := hA
            isInvertible_frame := hAinv
            frame_I_smul := hAI
            frame_comp_mfderiv_modelDisc := hAd
            mvfderiv_frame_zero_prod_eq_zero := hA0
            chart := Φ
            chart_target_subset := htgt
            chart_modelDisc := hval
            mfderiv_chart_modelDisc := hd
            isHolomorphicToOrderAlongCore_chart := hΦ
            mfderiv_chart_zero_zero_prod_mem := hΦC
            fderiv_comp_chart_modelDisc := hφΦ }, fun U hU hιU ↦ ?_⟩
  exact exists_interpolate_modelLevel hι' hιR' hφ hφs h' hrad hAI' hAd hA0 Φ hval hd hΦ hN hU
    (hsph ▸ hιU) hη

end IsJOrthogonallyAttached

end NormalForm

end SymplecticGeometry

end

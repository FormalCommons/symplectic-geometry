/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne
public import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.Sharp
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Hom
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import SymplecticGeometry.Geometry.Manifold.Riemannian.DivergenceTheorem
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Complexification
import SymplecticGeometry.Topology.VectorBundle.Hom
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial

/-!
# The weighted formal adjoint of `∂̄` on `(0,1)`-forms

On a complex manifold `M` with a Riemannian metric `g`, the formal adjoint of `∂̄` on smooth
`(0,1)`-forms comes from writing the Hermitian pairing `⟪∂̄u, f⟫` as a derivative of `u` along a
complex vector field, and then using the formal adjoints of vector fields for the Riemannian
volume.

This file proves the pointwise identity behind that step, on a manifold with an almost complex
structure `J` and a Riemannian metric; for a complex manifold, `J` is
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`. For a `1`-form `f` at `x`, let `X`
and `Y` be the tangent vectors metrically dual to the real and imaginary parts of `f`. Since
`∂̄u(v) = (du(v) + i du(J v)) / 2`, the degree-one formula
`SymplecticGeometry.complexAlternatingFormInner_one_eq_conj` gives

`⟪∂̄u x, f⟫ = conj (du(A) + i du(B))`, with `A = (X + J Y) / 2` and `B = (J X - Y) / 2`.

The metric need not be `J`-invariant, so `(1,0)`- and `(0,1)`-forms need not be orthogonal; the
identity does not use it.

For a smooth complex `1`-form `f`, the same construction at every point gives smooth real vector
fields `A = J.dbarAdjointFieldRe f` and `B = J.dbarAdjointFieldIm f`, built from the sharps of the
real and imaginary parts of `f` (`TauCeti.SmoothForm.sharp`) and the vector field `J X`, the
image of `X` under `ContMDiffSection.applyLinearMap` for `J`. For a smooth weight `ψ`,
integrating `du(A) e^{-ψ}` and `du(B) e^{-ψ}` by parts along these compactly supported fields
(`TauCeti.Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field`), with
`d(e^{-ψ}) = -e^{-ψ} dψ`, moves all derivatives onto the weight and the fields, which gives the
weighted formal adjoint

`ϑ_ψ f = (dψ(A) - div A) + i (div B - dψ(B))`

(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint`), with
`∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV` for every smooth `u` when `f` has compact
support. The identity holds for every compactly supported `1`-form, of type `(0,1)` or not.

The formula defines `ϑ_ψ f` as a function for any weight `ψ : M → ℝ`
(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun`). It is additive in `f`, and also
complex-homogeneous: replacing `f` by `i • f` replaces its real and imaginary parts by
`-Im f` and `Re f`, so the fields become `B` and `-A`
(`TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldRe_I_smul`,
`TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldIm_I_smul`), and the formula gives
`ϑ_ψ (i • f) = i • ϑ_ψ f`. Hence `ϑ_ψ` is complex-linear in `f`
(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFunₗ`).
It is smooth on every open set `Ω` on which `ψ` is smooth, since Tau Ceti's
`ContMDiffOn.contMDiffOn_mvfderiv_apply` makes `dψ(A)` and `dψ(B)` smooth there; for a smooth
weight it is smooth, and bundled as such it is
`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint`. It vanishes off the support of
`f` and depends only on `ψ` near that support. Hence it is smooth on all of `M` whenever `ψ` is
smooth on an open set containing the support of `f` (Mathlib's `contMDiff_of_tsupport`).
When `ψ` and `u` are smooth only on an open set `Ω` containing the compact support of `f`,
replacing them by global smooth functions that agree with them near the support of `f` (the
library's `IsCompact.exists_contMDiff_hasCompactSupport_eventuallyEq`, a product with a
cut-off) changes neither side, and the identity follows on `Ω` from the global one.

Since the fields `A` and `B` are real-linear in `f` pointwise, multiplying `f` by a real function
`h` multiplies them by `h`, and the product rule `div (h X) = h div X + dh(X)` for the divergence
(`TauCeti.Manifold.divergence_smul_function`) gives the Leibniz rule
`ϑ_ψ (h f) = h ϑ_ψ f - ⟪∂̄h, f⟫`, the last term being `dh(A) - i dh(B)`. By Cauchy–Schwarz for
the Hermitian Gram product, the error term is at most `|∂̄h| |f|` pointwise. As the metric need
not be `J`-invariant, `|∂̄h|` is not bounded by a fixed multiple of `|dh|` in general, so the
bound is stated with `|∂̄h|`. Changing the weight `ψ` to `ψ - s` adds `-(ds(A) - i ds(B))` to
`ϑ_ψ f`; with `∂̄ e^s = e^s ∂̄s` the Leibniz rule turns this into the weight shift
`ϑ_{ψ - s} f = e^{-s} ϑ_ψ (e^s f)` (Hörmander, §4.1 and §5.2).

For a real function `h`, the real and imaginary parts of `∂̄h` are `dh / 2` and `dh ∘ J / 2`
(`reCLM_comp_dbarFunction_ofReal`, `imCLM_comp_dbarFunction_ofReal`), and in degree one the
squared Gram norm of `∂̄h` is the sum of their squared operator norms
(`SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_ofSubsingleton_sq`). So
`|∂̄h| ≤ (1 + ‖J‖) / 2 · ‖dh‖` pointwise, `‖J‖` being the operator norm of `J` for the metric. As
`J` is continuous, `‖J‖` is bounded on a compact set (the library's
`IsCompact.exists_bound_of_continuousOn_bundle`), which bounds `|∂̄h|` there by a fixed
multiple of `‖dh‖`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldRe`,
  `TauCeti.SmoothAlmostComplexStructure.dbarAdjointFieldIm`: the fields `A` and `B` of `f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun`: the weighted formal adjoint
  `ϑ_ψ f` as a function, for any weight `ψ : M → ℝ`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFunₗ`: the same, as a complex-linear map
  in `f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint`: the same, bundled as a smooth
  function, for a smooth weight.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_smul`: `ϑ_ψ (c • f) = c • ϑ_ψ f` for
  every complex scalar `c`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_dbarFunction`: the
  identity for the `1`-form of Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction` of
  any function `u : M → ℂ`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_delBar`: the same for `∂̄` of
  a smooth `0`-form, Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.delBar`, which is the `∂̄`
  of `Geometry/Manifold/Complex/Dbar/Weak.lean`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjoint_apply`: the value of `ϑ_ψ f` in terms
  of `A`, `B`, their divergences and `dψ`.
* `TauCeti.SmoothAlmostComplexStructure.tsupport_dbarFormalAdjoint_subset`: `ϑ_ψ f` vanishes off
  the support of `f`.
* `TauCeti.SmoothAlmostComplexStructure.integral_complexAlternatingFormInner_delBar_mul_exp`: the
  weighted formal adjoint identity.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffOn_dbarFormalAdjointFun`: `ϑ_ψ f` is smooth on
  each open set on which `ψ` is smooth.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_dbarFormalAdjointFun`: `ϑ_ψ f` is smooth when
  `ψ` is smooth on an open set containing the support of `f`.
* `setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp`, in the namespace
  `TauCeti.SmoothAlmostComplexStructure`: the identity on an open set `Ω`, for a weight `ψ` and a
  function `u` smooth only on `Ω`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_dbarFunction_eq_conj`:
  `⟪∂̄u, f⟫ = conj (du(A) + i du(B))` pointwise, for the fields `A` and `B` of `f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_of_val_eq_smul`: the Leibniz rule
  `ϑ_ψ (h f) = h ϑ_ψ f - ⟪∂̄h, f⟫` for `h` differentiable on an open set containing the support
  of `f`.
* `TauCeti.SmoothAlmostComplexStructure.norm_dbarFormalAdjointFun_sub_mul_le`: its error term is
  at most `|∂̄h| |f|`.
* `TauCeti.SmoothAlmostComplexStructure.complexAlternatingFormInner_dbarFunction_ofReal`:
  `⟪∂̄h, f⟫ = dh(A) - i dh(B)` pointwise, for a real function `h`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_sub_weight_apply`: changing the
  weight `ψ` to `ψ - s` subtracts `ds(A) - i ds(B)` from `ϑ_ψ f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_sub_of_val_eq_exp_smul`: the weight
  shift `ϑ_{ψ - s} f = e^{-s} ϑ_ψ (e^s f)`.
* `TauCeti.SmoothAlmostComplexStructure.norm_toWithHermitianGram_dbarFunction_ofReal_le`:
  `|∂̄h| ≤ (1 + ‖J‖) / 2 · ‖dh‖` pointwise, for a real function `h`.
* `exists_norm_toWithHermitianGram_dbarFunction_ofReal_le_of_isCompact`, in the namespace
  `TauCeti.SmoothAlmostComplexStructure`: on a compact set, `|∂̄h| ≤ K ‖dh‖` with `K`
  independent of `h`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory SymplecticGeometry TauCeti
open TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- On a manifold with an almost complex structure `J` and a Riemannian metric, the Hermitian
pairing of `∂̄u` at `x` with a `1`-form `f` at `x` is `conj (du(A) + i du(B))`, for the tangent
vectors `A = (X + J Y) / 2` and `B = (J X - Y) / 2`, where `X` and `Y` are metrically dual to the
real and imaginary parts of `f`. -/
theorem complexAlternatingFormInner_dbarFunction (u : M → ℂ) (x : M)
    (f : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    let X := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction u x)) f =
      conj (mvfderiv I u x ((2⁻¹ : ℝ) • (X + J x Y)) +
        Complex.I * mvfderiv I u x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro X Y
  rw [complexAlternatingFormInner_one_eq_conj]
  congr 1
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
    dbarFunction_apply, map_smul, map_add, map_sub, real_smul, ofReal_inv, ofReal_ofNat]
  linear_combination (-2⁻¹ * mvfderiv I u x (J x Y)) * I_sq

/-- On a manifold with an almost complex structure `J` and a Riemannian metric, the Hermitian
pairing of `∂̄α` at `x`, for a smooth `0`-form `α` with function `u`, with a `1`-form `f` at `x`
is `conj (du(A) + i du(B))`, for the tangent vectors `A = (X + J Y) / 2` and
`B = (J X - Y) / 2`, where `X` and `Y` are metrically dual to the real and imaginary parts of
`f`. -/
theorem complexAlternatingFormInner_delBar (α : SmoothForm I M ℂ 0) (x : M)
    (f : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    let X := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (reCLM.compContinuousAlternatingMap f))
    let Y := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ContinuousAlternatingMap.toDual (imCLM.compContinuousAlternatingMap f))
    complexAlternatingFormInner (TangentSpace I x) 1 ((J.delBar α).val x) f =
      conj (mvfderiv I (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (X + J x Y)) +
        Complex.I * mvfderiv I (fun y ↦ α.val y 0) x ((2⁻¹ : ℝ) • (J x X - Y))) := by
  intro X Y
  rw [← complexAlternatingFormInner_dbarFunction, ofSubsingleton_dbarFunction_eq_delBar]

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- For a complex `1`-form `f`, the real vector field `A = (X + J Y) / 2`, where `X` and `Y` are
metrically dual to the real and imaginary parts of `f`. The pairing `⟪∂̄u, f⟫` is the conjugate
of `du(A) + i du(B)`, with `B = J.dbarAdjointFieldIm f`. -/
def dbarAdjointFieldRe (f : SmoothForm I M ℂ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (2⁻¹ : ℝ) • ((SmoothForm.mapCoeff reCLM f).sharp +
    J.toEndomorphism.applyLinearMap (SmoothForm.mapCoeff imCLM f).sharp)

/-- For a complex `1`-form `f`, the real vector field `B = (J X - Y) / 2`, where `X` and `Y` are
metrically dual to the real and imaginary parts of `f`. -/
def dbarAdjointFieldIm (f : SmoothForm I M ℂ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (2⁻¹ : ℝ) • (J.toEndomorphism.applyLinearMap (SmoothForm.mapCoeff reCLM f).sharp -
    (SmoothForm.mapCoeff imCLM f).sharp)

/-- The value of `A` at `x` is `(X x + J (Y x)) / 2`. -/
theorem dbarAdjointFieldRe_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldRe f x = (2⁻¹ : ℝ) • ((SmoothForm.mapCoeff reCLM f).sharp x +
      J x ((SmoothForm.mapCoeff imCLM f).sharp x)) := by
  simp only [dbarAdjointFieldRe, ContMDiffSection.coe_smul, ContMDiffSection.coe_add,
    Pi.smul_apply, Pi.add_apply, ContMDiffSection.applyLinearMap_apply]

/-- The value of `B` at `x` is `(J (X x) - Y x) / 2`. -/
theorem dbarAdjointFieldIm_apply (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarAdjointFieldIm f x = (2⁻¹ : ℝ) • (J x ((SmoothForm.mapCoeff reCLM f).sharp x) -
      (SmoothForm.mapCoeff imCLM f).sharp x) := by
  simp only [dbarAdjointFieldIm, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub,
    Pi.smul_apply, Pi.sub_apply, ContMDiffSection.applyLinearMap_apply]

/-- `A` vanishes where `f` does. -/
theorem dbarAdjointFieldRe_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldRe f x = 0 := by
  rw [dbarAdjointFieldRe_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

/-- `B` vanishes where `f` does. -/
theorem dbarAdjointFieldIm_eq_zero {f : SmoothForm I M ℂ 1} {x : M} (hx : f.val x = 0) :
    J.dbarAdjointFieldIm f x = 0 := by
  rw [dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    hx]
  simp

/-- The support of `A` lies in the support of `f`. -/
theorem tsupport_dbarAdjointFieldRe_subset (f : SmoothForm I M ℂ 1) :
    tsupport (α := E) (J.dbarAdjointFieldRe f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_mono fun _ hx ↦ fun h ↦ hx (J.dbarAdjointFieldRe_eq_zero h)

/-- The support of `B` lies in the support of `f`. -/
theorem tsupport_dbarAdjointFieldIm_subset (f : SmoothForm I M ℂ 1) :
    tsupport (α := E) (J.dbarAdjointFieldIm f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_mono fun _ hx ↦ fun h ↦ hx (J.dbarAdjointFieldIm_eq_zero h)

/-- `A` is additive in `f`. -/
theorem dbarAdjointFieldRe_add (f g : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldRe (f + g) = J.dbarAdjointFieldRe f + J.dbarAdjointFieldRe g := by
  simp only [dbarAdjointFieldRe, map_add, SmoothForm.sharp_add]
  rw [← smul_add, add_add_add_comm]

/-- `B` is additive in `f`. -/
theorem dbarAdjointFieldIm_add (f g : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldIm (f + g) = J.dbarAdjointFieldIm f + J.dbarAdjointFieldIm g := by
  simp only [dbarAdjointFieldIm, map_add, SmoothForm.sharp_add]
  rw [← smul_add, add_sub_add_comm]

/-- `A` is real-homogeneous in `f`. -/
theorem dbarAdjointFieldRe_smul (c : ℝ) (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldRe (c • f) = c • J.dbarAdjointFieldRe f := by
  simp only [dbarAdjointFieldRe, map_smul, SmoothForm.sharp_smul]
  rw [← smul_add, smul_comm]

/-- `B` is real-homogeneous in `f`. -/
theorem dbarAdjointFieldIm_smul (c : ℝ) (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldIm (c • f) = c • J.dbarAdjointFieldIm f := by
  simp only [dbarAdjointFieldIm, map_smul, SmoothForm.sharp_smul]
  rw [← smul_sub, smul_comm]

/-- For a complex scalar `c`, the field `A` of `c • f` is `c.re • A + c.im • B`, with `A` and `B`
the fields of `f`. -/
theorem dbarAdjointFieldRe_complex_smul (c : ℂ) (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldRe (c • f) =
      c.re • J.dbarAdjointFieldRe f + c.im • J.dbarAdjointFieldIm f := by
  simp only [dbarAdjointFieldRe, dbarAdjointFieldIm, SmoothForm.mapCoeff_reCLM_smul,
    SmoothForm.mapCoeff_imCLM_smul, SmoothForm.sharp_sub, SmoothForm.sharp_add,
    SmoothForm.sharp_smul, map_add, map_smul]
  module

/-- For a complex scalar `c`, the field `B` of `c • f` is `c.re • B - c.im • A`, with `A` and `B`
the fields of `f`. -/
theorem dbarAdjointFieldIm_complex_smul (c : ℂ) (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldIm (c • f) =
      c.re • J.dbarAdjointFieldIm f - c.im • J.dbarAdjointFieldRe f := by
  simp only [dbarAdjointFieldRe, dbarAdjointFieldIm, SmoothForm.mapCoeff_reCLM_smul,
    SmoothForm.mapCoeff_imCLM_smul, SmoothForm.sharp_sub, SmoothForm.sharp_add,
    SmoothForm.sharp_smul, map_sub, map_smul]
  module

/-- Multiplying `f` by `i` turns its field `A` into its field `B`. -/
theorem dbarAdjointFieldRe_I_smul (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldRe (Complex.I • f) = J.dbarAdjointFieldIm f := by
  simp [dbarAdjointFieldRe_complex_smul]

/-- Multiplying `f` by `i` turns its field `B` into minus its field `A`. -/
theorem dbarAdjointFieldIm_I_smul (f : SmoothForm I M ℂ 1) :
    J.dbarAdjointFieldIm (Complex.I • f) = -J.dbarAdjointFieldRe f := by
  simp [dbarAdjointFieldIm_complex_smul]

/-- The weighted formal adjoint `ϑ_ψ f` of `∂̄` as a function, for any weight `ψ : M → ℝ`: with
`A = J.dbarAdjointFieldRe f` and `B = J.dbarAdjointFieldIm f`, its value at `x` is
`(dψ(A) - div A) + i (div B - dψ(B))` at `x`, where `dψ` is `mvfderiv I ψ`. For a smooth weight
it is the smooth function `J.dbarFormalAdjoint ψ f`
(`TauCeti.SmoothAlmostComplexStructure.coe_dbarFormalAdjoint`). -/
def dbarFormalAdjointFun (ψ : M → ℝ) (f : SmoothForm I M ℂ 1) (x : M) : ℂ :=
  (mvfderiv I ψ x (J.dbarAdjointFieldRe f x) : ℂ) - divergence I (J.dbarAdjointFieldRe f) x +
    Complex.I * ((divergence I (J.dbarAdjointFieldIm f) x : ℂ) -
      mvfderiv I ψ x (J.dbarAdjointFieldIm f x))

theorem dbarFormalAdjointFun_def (ψ : M → ℝ) (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarFormalAdjointFun ψ f x =
      (mvfderiv I ψ x (J.dbarAdjointFieldRe f x) : ℂ) - divergence I (J.dbarAdjointFieldRe f) x +
        Complex.I * ((divergence I (J.dbarAdjointFieldIm f) x : ℂ) -
          mvfderiv I ψ x (J.dbarAdjointFieldIm f x)) :=
  (rfl)

/-- If the weight `ψ` is smooth on an open set `Ω`, then so is `ϑ_ψ f`, for every smooth
complex `1`-form `f`. -/
theorem contMDiffOn_dbarFormalAdjointFun {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ Ω) (f : SmoothForm I M ℂ 1) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (J.dbarFormalAdjointFun ψ f) Ω := by
  have h {g : M → ℝ} (hg : ContMDiffOn I 𝓘(ℝ) ∞ g Ω) :
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (g y : ℂ)) Ω :=
    ofRealCLM.contMDiff.comp_contMDiffOn hg
  have hd (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I ψ y (X y)) Ω :=
    hψ.contMDiffOn_mvfderiv_apply hΩ X.contMDiff.contMDiffOn (by simp)
  have hdiv (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
    h X.contMDiff_divergence.contMDiffOn
  set A := J.dbarAdjointFieldRe f
  set B := J.dbarAdjointFieldIm f
  refine (((h (hd A)).sub (hdiv A)).add ((contMDiffOn_const (c := Complex.I)).mul
    ((hdiv B).sub (h (hd B))))).congr fun y _ ↦ ?_
  simp only [dbarFormalAdjointFun_def, Pi.add_apply, Pi.mul_apply, A, B]

/-- `ϑ_ψ f` is additive in `f`, for any weight `ψ`. -/
theorem dbarFormalAdjointFun_add (ψ : M → ℝ) (f g : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjointFun ψ (f + g) =
      J.dbarFormalAdjointFun ψ f + J.dbarFormalAdjointFun ψ g := by
  ext x
  simp only [Pi.add_apply, dbarFormalAdjointFun_def, ← smoothDivergence_apply,
    dbarAdjointFieldRe_add, dbarAdjointFieldIm_add, map_add]
  simp only [Pi.add_apply, ContMDiffSection.coe_add, ContMDiffMap.coe_add, map_add]
  push_cast
  ring

/-- `ϑ_ψ f` is complex-homogeneous in `f`, for any weight `ψ`. -/
theorem dbarFormalAdjointFun_smul (ψ : M → ℝ) (c : ℂ) (f : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjointFun ψ (c • f) = c • J.dbarFormalAdjointFun ψ f := by
  ext x
  simp only [Pi.smul_apply, dbarFormalAdjointFun_def, ← smoothDivergence_apply,
    dbarAdjointFieldRe_complex_smul, dbarAdjointFieldIm_complex_smul, map_add, map_sub,
    map_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContMDiffSection.coe_add,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, map_add, map_sub, map_smul, smul_eq_mul]
  simp only [smoothDivergence_apply]
  push_cast
  conv_rhs => rw [← Complex.re_add_im c]
  linear_combination -(c.im : ℂ) * ((divergence I (J.dbarAdjointFieldIm f) x : ℂ) -
    mvfderiv I ψ x (J.dbarAdjointFieldIm f x)) * Complex.I_sq

/-- `ϑ_ψ 0 = 0`, for any weight `ψ`. -/
@[simp]
theorem dbarFormalAdjointFun_zero (ψ : M → ℝ) : J.dbarFormalAdjointFun ψ 0 = 0 := by
  simpa using J.dbarFormalAdjointFun_smul ψ 0 0

/-- The weighted formal adjoint `f ↦ ϑ_ψ f` of `∂̄`, for any weight `ψ : M → ℝ`, as a
complex-linear map from smooth complex `1`-forms to functions `M → ℂ`. -/
def dbarFormalAdjointFunₗ (ψ : M → ℝ) : SmoothForm I M ℂ 1 →ₗ[ℂ] (M → ℂ) where
  toFun := J.dbarFormalAdjointFun ψ
  map_add' := J.dbarFormalAdjointFun_add ψ
  map_smul' := J.dbarFormalAdjointFun_smul ψ

@[simp]
theorem dbarFormalAdjointFunₗ_apply (ψ : M → ℝ) (f : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjointFunₗ ψ f = J.dbarFormalAdjointFun ψ f :=
  (rfl)

/-- The weighted formal adjoint `ϑ_ψ f` of `∂̄`, for a smooth weight `ψ` and a complex `1`-form
`f`: the function `J.dbarFormalAdjointFun ψ f`, which is smooth. With `A = J.dbarAdjointFieldRe f`
and `B = J.dbarAdjointFieldIm f`, it is `(dψ(A) - div A) + i (div B - dψ(B))`. For `f` with
compact support it satisfies `∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV`
(`TauCeti.SmoothAlmostComplexStructure.integral_complexAlternatingFormInner_delBar_mul_exp`). -/
def dbarFormalAdjoint (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨J.dbarFormalAdjointFun ψ f,
    contMDiffOn_univ.1 (J.contMDiffOn_dbarFormalAdjointFun isOpen_univ ψ.contMDiff.contMDiffOn f)⟩

/-- For a smooth weight `ψ`, the smooth function `J.dbarFormalAdjoint ψ f` is the function
`J.dbarFormalAdjointFun ψ f`. -/
theorem coe_dbarFormalAdjoint (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) :
    ⇑(J.dbarFormalAdjoint ψ f) = J.dbarFormalAdjointFun ψ f :=
  ContMDiffMap.coeFn_mk _ _

/-- The value of `ϑ_ψ f` at `x` is `(dψ(A) - div A) + i (div B - dψ(B))` at `x`. -/
theorem dbarFormalAdjoint_apply (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) (x : M) :
    J.dbarFormalAdjoint ψ f x =
      (mvfderiv I ψ x (J.dbarAdjointFieldRe f x) : ℂ) - divergence I (J.dbarAdjointFieldRe f) x +
        Complex.I * ((divergence I (J.dbarAdjointFieldIm f) x : ℂ) -
          mvfderiv I ψ x (J.dbarAdjointFieldIm f x)) := by
  rw [coe_dbarFormalAdjoint, dbarFormalAdjointFun_def]

/-- `ϑ_ψ f` is additive in `f`. -/
theorem dbarFormalAdjoint_add (ψ : C^∞⟮I, M; ℝ⟯) (f g : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjoint ψ (f + g) = J.dbarFormalAdjoint ψ f + J.dbarFormalAdjoint ψ g :=
  DFunLike.coe_injective <| by
    rw [ContMDiffMap.coe_add, coe_dbarFormalAdjoint, coe_dbarFormalAdjoint, coe_dbarFormalAdjoint,
      dbarFormalAdjointFun_add]

/-- `ϑ_ψ f` is real-homogeneous in `f`. -/
theorem dbarFormalAdjoint_smul (ψ : C^∞⟮I, M; ℝ⟯) (c : ℝ) (f : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjoint ψ (c • f) = c • J.dbarFormalAdjoint ψ f :=
  DFunLike.coe_injective <| by
    rw [ContMDiffMap.coe_smul, coe_dbarFormalAdjoint, coe_dbarFormalAdjoint,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c f,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c (J.dbarFormalAdjointFun ψ f)]
    exact J.dbarFormalAdjointFun_smul ψ c f

/-- `ϑ_ψ f` vanishes at each point outside the support of `f`, for any weight `ψ`. -/
theorem dbarFormalAdjointFun_eq_zero (ψ : M → ℝ) {f : SmoothForm I M ℂ 1} {x : M}
    (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
    J.dbarFormalAdjointFun ψ f x = 0 := by
  have hA := fun hA ↦ hx (J.tsupport_dbarAdjointFieldRe_subset f hA)
  have hB := fun hB ↦ hx (J.tsupport_dbarAdjointFieldIm_subset f hB)
  have hA0 : (J.dbarAdjointFieldRe f x : TangentSpace I x) = 0 :=
    image_eq_zero_of_notMem_tsupport hA
  have hB0 : (J.dbarAdjointFieldIm f x : TangentSpace I x) = 0 :=
    image_eq_zero_of_notMem_tsupport hB
  rw [dbarFormalAdjointFun_def, hA0, hB0, map_zero,
    Manifold.divergence_eq_zero_of_notMem_tsupport I hA,
    Manifold.divergence_eq_zero_of_notMem_tsupport I hB]
  simp

/-- The support of `ϑ_ψ f` lies in the support of `f`, for any weight `ψ`. -/
theorem tsupport_dbarFormalAdjointFun_subset (ψ : M → ℝ) (f : SmoothForm I M ℂ 1) :
    tsupport (J.dbarFormalAdjointFun ψ f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (J.dbarFormalAdjointFun_eq_zero ψ h))
    (isClosed_tsupport _)

/-- `ϑ_ψ f` vanishes off the support of `f`. -/
theorem tsupport_dbarFormalAdjoint_subset (ψ : C^∞⟮I, M; ℝ⟯) (f : SmoothForm I M ℂ 1) :
    tsupport (J.dbarFormalAdjoint ψ f) ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
  rw [coe_dbarFormalAdjoint]
  exact J.tsupport_dbarFormalAdjointFun_subset ψ f

/-- `ϑ_ψ f` depends only on the values of `ψ` near the support of `f`. -/
theorem dbarFormalAdjointFun_congr {ψ₁ ψ₂ : M → ℝ} {f : SmoothForm I M ℂ 1}
    (h : ψ₁ =ᶠ[nhdsSet (tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)] ψ₂) :
    J.dbarFormalAdjointFun ψ₁ f = J.dbarFormalAdjointFun ψ₂ f := by
  ext x
  by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  · rw [dbarFormalAdjointFun_def, dbarFormalAdjointFun_def,
      (h.filter_mono (nhds_le_nhdsSet hx)).mvfderiv_eq (I := I)]
  · rw [J.dbarFormalAdjointFun_eq_zero _ hx, J.dbarFormalAdjointFun_eq_zero _ hx]

/-- If the weight `ψ` is smooth on an open set `Ω` containing the support of `f`, then `ϑ_ψ f` is
smooth on all of `M`. -/
theorem contMDiff_dbarFormalAdjointFun {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm I M ℂ 1}
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (J.dbarFormalAdjointFun ψ f) :=
  contMDiff_of_tsupport fun _ hx ↦ (J.contMDiffOn_dbarFormalAdjointFun hΩ hψ f).contMDiffAt
    (hΩ.mem_nhds (hfΩ (J.tsupport_dbarFormalAdjointFun_subset ψ f hx)))

/-- The Hermitian pairing of `∂̄u` with a smooth complex `1`-form `f` at `x` is
`conj (du(A) + i du(B))`, for the fields `A = J.dbarAdjointFieldRe f` and
`B = J.dbarAdjointFieldIm f`. -/
theorem complexAlternatingFormInner_dbarFunction_eq_conj (u : M → ℂ)
    (f : SmoothForm I M ℂ 1) (x : M) :
    complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction u x)) (f.val x) =
      conj (mvfderiv I u x (J.dbarAdjointFieldRe f x) +
        Complex.I * mvfderiv I u x (J.dbarAdjointFieldIm f x)) := by
  rw [complexAlternatingFormInner_dbarFunction, dbarAdjointFieldRe_apply,
    dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply]

/-- If `g = c f` at `x` for a real number `c`, then `A` of `g` is `c` times `A` of `f` at
`x`. -/
theorem dbarAdjointFieldRe_apply_of_val_eq_smul {c : ℝ} {f g : SmoothForm I M ℂ 1}
    {x : M} (hg : g.val x = c • f.val x) :
    J.dbarAdjointFieldRe g x = c • J.dbarAdjointFieldRe f x := by
  rw [dbarAdjointFieldRe_apply, dbarAdjointFieldRe_apply, SmoothForm.sharp_mapCoeff_apply,
    SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    SmoothForm.sharp_mapCoeff_apply, hg]
  simp [smul_comm c]

/-- If `g = c f` at `x` for a real number `c`, then `B` of `g` is `c` times `B` of `f` at
`x`. -/
theorem dbarAdjointFieldIm_apply_of_val_eq_smul {c : ℝ} {f g : SmoothForm I M ℂ 1}
    {x : M} (hg : g.val x = c • f.val x) :
    J.dbarAdjointFieldIm g x = c • J.dbarAdjointFieldIm f x := by
  rw [dbarAdjointFieldIm_apply, dbarAdjointFieldIm_apply, SmoothForm.sharp_mapCoeff_apply,
    SmoothForm.sharp_mapCoeff_apply, SmoothForm.sharp_mapCoeff_apply,
    SmoothForm.sharp_mapCoeff_apply, hg]
  simp [smul_comm c, smul_sub]

/-- For a real function `h`, the Hermitian pairing of `∂̄h` with a smooth complex `1`-form `f`
at `x` is `dh(A) - i dh(B)`, for the fields `A = J.dbarAdjointFieldRe f` and
`B = J.dbarAdjointFieldIm f`. -/
theorem complexAlternatingFormInner_dbarFunction_ofReal (h : M → ℝ) (x : M)
    (f : SmoothForm I M ℂ 1) :
    complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction (fun y ↦ (h y : ℂ)) x)) (f.val x) =
      (mvfderiv I h x (J.dbarAdjointFieldRe f x) : ℂ) -
        Complex.I * mvfderiv I h x (J.dbarAdjointFieldIm f x) := by
  rw [complexAlternatingFormInner_dbarFunction_eq_conj, mvfderiv_ofReal_comp_apply,
    mvfderiv_ofReal_comp_apply]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- **The Leibniz rule for the weighted formal adjoint of `∂̄`.** Let `Ω` be open, `h : M → ℝ`
differentiable on `Ω`, and `f`, `g` smooth complex `1`-forms with `g = h f`, the support of `f`
lying in `Ω`. Then for any weight `ψ`, `ϑ_ψ g = h ϑ_ψ f - ⟪∂̄h, f⟫` at every point, where `∂̄h` is
that of `h` read as a complex function and the pairing is the Hermitian one. -/
theorem dbarFormalAdjointFun_of_val_eq_smul (ψ : M → ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {h : M → ℝ} (hh : MDifferentiableOn I 𝓘(ℝ) h Ω) {f g : SmoothForm I M ℂ 1}
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    (hg : ∀ x, g.val x = h x • f.val x) (x : M) :
    J.dbarFormalAdjointFun ψ g x = h x * J.dbarFormalAdjointFun ψ f x -
      complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction (fun y ↦ (h y : ℂ)) x)) (f.val x) := by
  by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  · have hhx : MDifferentiableAt I 𝓘(ℝ) h x := hh.mdifferentiableAt (hΩ.mem_nhds (hfΩ hx))
    have hA : (⇑(J.dbarAdjointFieldRe g) : (y : M) → TangentSpace I y) =
        h • ⇑(J.dbarAdjointFieldRe f) :=
      funext fun y ↦ J.dbarAdjointFieldRe_apply_of_val_eq_smul (hg y)
    have hB : (⇑(J.dbarAdjointFieldIm g) : (y : M) → TangentSpace I y) =
        h • ⇑(J.dbarAdjointFieldIm f) :=
      funext fun y ↦ J.dbarAdjointFieldIm_apply_of_val_eq_smul (hg y)
    rw [J.complexAlternatingFormInner_dbarFunction_ofReal h x f, dbarFormalAdjointFun_def,
      dbarFormalAdjointFun_def, hA, hB,
      divergence_smul_function I h _ x hhx
        ((J.dbarAdjointFieldRe f).contMDiff.mdifferentiableAt (by simp)),
      divergence_smul_function I h _ x hhx
        ((J.dbarAdjointFieldIm f).contMDiff.mdifferentiableAt (by simp))]
    simp only [Pi.smul_apply', map_smul, smul_eq_mul]
    push_cast
    ring
  · have hf0 : f.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgf : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) g.val ⊆
        tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
      rw [show g.val = fun x ↦ h x • f.val x from funext hg]
      exact tsupport_smul_subset_right (X := M) (α := E [⋀^Fin 1]→L[ℝ] ℂ) (fun x ↦ h x) f.val
    rw [J.dbarFormalAdjointFun_eq_zero ψ fun h ↦ hx (hgf h), J.dbarFormalAdjointFun_eq_zero ψ hx,
      hf0, map_zero, mul_zero, sub_zero]

/-- Changing the weight `ψ` to `ψ - s`, for `ψ` and `s` differentiable at `x`, subtracts
`ds(A) - i ds(B)` from `ϑ_ψ f` at `x`, for the fields `A = J.dbarAdjointFieldRe f` and
`B = J.dbarAdjointFieldIm f`. -/
theorem dbarFormalAdjointFun_sub_weight_apply {ψ s : M → ℝ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ) ψ x) (hs : MDifferentiableAt I 𝓘(ℝ) s x)
    (f : SmoothForm I M ℂ 1) :
    J.dbarFormalAdjointFun (ψ - s) f x = J.dbarFormalAdjointFun ψ f x -
      ((mvfderiv I s x (J.dbarAdjointFieldRe f x) : ℂ) -
        Complex.I * mvfderiv I s x (J.dbarAdjointFieldIm f x)) := by
  rw [dbarFormalAdjointFun_def, dbarFormalAdjointFun_def, mvfderiv_sub hψ hs]
  simp only [sub_apply]
  push_cast
  ring

/-- **The weight shift for the weighted formal adjoint of `∂̄`.** Let `Ω` be open, `ψ` and
`s : M → ℝ` differentiable on `Ω`, and `f`, `g` smooth complex `1`-forms with `g = e^s f`, the
support of `f` lying in `Ω`. Then `ϑ_{ψ - s} f = e^{-s} ϑ_ψ g` at every point. -/
theorem dbarFormalAdjointFun_sub_of_val_eq_exp_smul {Ω : Set M} (hΩ : IsOpen Ω) {ψ s : M → ℝ}
    (hψ : MDifferentiableOn I 𝓘(ℝ) ψ Ω) (hs : MDifferentiableOn I 𝓘(ℝ) s Ω)
    {f g : SmoothForm I M ℂ 1} (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    (hg : ∀ x, g.val x = Real.exp (s x) • f.val x) (x : M) :
    J.dbarFormalAdjointFun (ψ - s) f x = Real.exp (-s x) * J.dbarFormalAdjointFun ψ g x := by
  have he : MDifferentiableOn I 𝓘(ℝ) (fun y ↦ Real.exp (s y)) Ω := fun y hy ↦
    Real.differentiable_exp.differentiableAt.comp_mdifferentiableWithinAt (hs y hy)
  rw [J.dbarFormalAdjointFun_of_val_eq_smul ψ hΩ he hfΩ hg x]
  by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  · have hsx : MDifferentiableAt I 𝓘(ℝ) s x := hs.mdifferentiableAt (hΩ.mem_nhds (hfΩ hx))
    have hψx : MDifferentiableAt I 𝓘(ℝ) ψ x := hψ.mdifferentiableAt (hΩ.mem_nhds (hfΩ hx))
    rw [J.dbarFormalAdjointFun_sub_weight_apply hψx hsx f,
      J.complexAlternatingFormInner_dbarFunction_ofReal _ x f, mvfderiv_exp hsx]
    have h1 : (Real.exp (-s x) : ℂ) * Real.exp (s x) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
    simp only [smul_apply, smul_eq_mul]
    push_cast at h1 ⊢
    linear_combination (-(J.dbarFormalAdjointFun ψ f x -
      ((mvfderiv I s x (J.dbarAdjointFieldRe f x) : ℂ) -
        Complex.I * mvfderiv I s x (J.dbarAdjointFieldIm f x)))) * h1
  · have hf0 : f.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [J.dbarFormalAdjointFun_eq_zero _ hx, J.dbarFormalAdjointFun_eq_zero _ hx, hf0, map_zero]
    simp

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- The error term of the Leibniz rule
`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_of_val_eq_smul` is bounded pointwise:
for `g = h f`, `|ϑ_ψ g - h ϑ_ψ f| ≤ |∂̄h| |f|`, with the Hermitian Gram norms of forms. -/
theorem norm_dbarFormalAdjointFun_sub_mul_le (ψ : M → ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {h : M → ℝ} (hh : MDifferentiableOn I 𝓘(ℝ) h Ω) {f g : SmoothForm I M ℂ 1}
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    (hg : ∀ x, g.val x = h x • f.val x) (x : M) :
    ‖J.dbarFormalAdjointFun ψ g x - h x * J.dbarFormalAdjointFun ψ f x‖ ≤
      ‖SymplecticGeometry.WithHermitianGram.toWithHermitianGram I M 1 x
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
            (J.dbarFunction (fun y ↦ (h y : ℂ)) x))‖ *
        ‖SymplecticGeometry.WithHermitianGram.toWithHermitianGram I M 1 x (f.val x)‖ := by
  rw [J.dbarFormalAdjointFun_of_val_eq_smul ψ hΩ hh hfΩ hg x, sub_sub_cancel_left, norm_neg]
  exact SymplecticGeometry.WithHermitianGram.norm_complexAlternatingFormInner_le x _ _

/-- For a real function `h`, the Hermitian Gram norm of `∂̄h` at `x` is at most
`(1 + ‖J x‖) / 2` times the norm of `dh` at `x`, where both `‖J x‖` and `‖dh‖` are operator
norms for the Riemannian metric. -/
theorem norm_toWithHermitianGram_dbarFunction_ofReal_le (h : M → ℝ) (x : M) :
    ‖SymplecticGeometry.WithHermitianGram.toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction (fun y ↦ (h y : ℂ)) x))‖ ≤
      (1 + ‖J.toEndomorphism x‖) / 2 * ‖mvfderiv I h x‖ := by
  set ℓ := J.dbarFunction (fun y ↦ (h y : ℂ)) x
  -- The real and imaginary parts of `∂̄h` are `dh / 2` and `dh ∘ J / 2`.
  have hre : ‖reCLM.comp ℓ‖ ≤ 2⁻¹ * ‖mvfderiv I h x‖ := by
    rw [J.reCLM_comp_dbarFunction_ofReal]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by norm_num)
  have him : ‖imCLM.comp ℓ‖ ≤ 2⁻¹ * (‖mvfderiv I h x‖ * ‖J.toEndomorphism x‖) := by
    rw [J.imCLM_comp_dbarFunction_ofReal]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by norm_num)]
    gcongr
    exact ContinuousLinearMap.opNorm_comp_le _ _
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
    SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_ofSubsingleton_sq]
  have h0 := norm_nonneg (reCLM.comp ℓ)
  have h1 := norm_nonneg (imCLM.comp ℓ)
  have h2 := norm_nonneg (mvfderiv I h x)
  have h3 := norm_nonneg (J.toEndomorphism x)
  nlinarith [mul_nonneg h2 h3, mul_le_mul hre hre h0 (by positivity),
    mul_le_mul him him h1 (by positivity)]

/-- On a compact set `L`, the Hermitian Gram norm of `∂̄h` is at most a fixed multiple `K` of the
norm of `dh` for the Riemannian metric, at every point of `L` and for every `h : M → ℝ`. The
constant does not depend on `h`. -/
theorem exists_norm_toWithHermitianGram_dbarFunction_ofReal_le_of_isCompact {L : Set M}
    (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ L, ∀ h : M → ℝ,
      ‖SymplecticGeometry.WithHermitianGram.toWithHermitianGram I M 1 x
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
            (J.dbarFunction (fun y ↦ (h y : ℂ)) x))‖ ≤ K * ‖mvfderiv I h x‖ := by
  obtain ⟨C, hCL⟩ := hL.exists_bound_of_continuousOn_bundle (b := id)
    J.toEndomorphism.contMDiff.continuous.continuousOn
  refine ⟨(1 + max C 0) / 2, by positivity, fun x hx h ↦ ?_⟩
  refine (J.norm_toWithHermitianGram_dbarFunction_ofReal_le h x).trans ?_
  gcongr
  exact (hCL x hx).trans (le_max_left C 0)

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The weighted formal adjoint of `∂̄`.** On a manifold without boundary with a smooth almost
complex structure `J` and a smooth Riemannian metric with volume `dV`, for a smooth weight `ψ`, a
compactly supported smooth complex `1`-form `f` and a smooth function `u : M → ℂ`,
`∫ ⟪∂̄u, f⟫ e^{-ψ} dV = ∫ conj u · ϑ_ψ f · e^{-ψ} dV`, where the pairing is the Hermitian one,
conjugate-linear in `∂̄u`. -/
theorem integral_complexAlternatingFormInner_delBar_mul_exp (ψ : C^∞⟮I, M; ℝ⟯)
    {f : SmoothForm I M ℂ 1} (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, complexAlternatingFormInner (TangentSpace I x) 1
        ((J.delBar (SmoothForm.ofFunction u)).val x) (f.val x) * Real.exp (-ψ x)
        ∂riemannianVolume I M =
      ∫ x, conj (u x) * J.dbarFormalAdjoint ψ f x * Real.exp (-ψ x) ∂riemannianVolume I M := by
  let A := J.dbarAdjointFieldRe f
  let B := J.dbarAdjointFieldIm f
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ Real.exp (-ψ x), Real.contDiff_exp.contMDiff.comp
    ψ.contMDiff.neg⟩
  have hw (x : M) (v : TangentSpace I x) :
      mvfderiv I w x v = -(w x * mvfderiv I ψ x v) := by
    have hψ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ -ψ y) x :=
      (ψ.contMDiff.mdifferentiableAt (by simp)).neg
    have hn : (fun y ↦ -ψ y) = -⇑ψ := rfl
    rw [ContMDiffMap.coeFn_mk, mvfderiv_exp hψ, _root_.smul_apply, smul_eq_mul, hn, mvfderiv_neg]
    exact mul_neg _ _
  have hA : HasCompactSupport (β := E) A :=
    hf.of_isClosed_subset (isClosed_tsupport _) (J.tsupport_dbarAdjointFieldRe_subset f)
  have hB : HasCompactSupport (β := E) B :=
    hf.of_isClosed_subset (isClosed_tsupport _) (J.tsupport_dbarAdjointFieldIm_subset f)
  -- The pointwise identity `⟪∂̄u, f⟫ = conj (du(A) + i du(B))`.
  have hpt (x : M) : complexAlternatingFormInner (TangentSpace I x) 1
      ((J.delBar (SmoothForm.ofFunction u)).val x) (f.val x) =
        conj (mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) := by
    rw [← ofSubsingleton_dbarFunction_eq_delBar]
    simp only [SmoothForm.ofFunction_apply_zero]
    exact J.complexAlternatingFormInner_dbarFunction_eq_conj u f x
  have hdA := integrable_mvfderiv_complex_mul_of_hasCompactSupport_field u w A hA
  have hdB := (integrable_mvfderiv_complex_mul_of_hasCompactSupport_field u w B hB).const_mul
    Complex.I
  have hrA : Integrable
      (fun x ↦ -(u x * ((mvfderiv I w x (A x) + divergence I A x * w x : ℝ) : ℂ)))
      (riemannianVolume I M) :=
    (integrable_complex_mul_mvfderiv_add_divergence_mul_of_hasCompactSupport_field u w A hA).neg
  have hrB : Integrable (fun x ↦ Complex.I *
      -(u x * ((mvfderiv I w x (B x) + divergence I B x * w x : ℝ) : ℂ))) (riemannianVolume I M) :=
    (integrable_complex_mul_mvfderiv_add_divergence_mul_of_hasCompactSupport_field u w B
      hB).neg.const_mul Complex.I
  -- Integrate by parts along `A` and along `B`.
  have key : ∫ x, (mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) * w x
      ∂riemannianVolume I M =
      ∫ x, u x * conj (J.dbarFormalAdjoint ψ f x) * w x ∂riemannianVolume I M := by
    have h1 := Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field u w A hA
    have h2 := Manifold.integral_mvfderiv_complex_mul_of_hasCompactSupport_field u w B hB
    calc _ = ∫ x, mvfderiv I u x (A x) * w x + Complex.I * (mvfderiv I u x (B x) * w x)
          ∂riemannianVolume I M := by congr 1 with x; ring
      _ = ∫ x, -(u x * ((mvfderiv I w x (A x) + divergence I A x * w x : ℝ) : ℂ)) +
          Complex.I * -(u x * ((mvfderiv I w x (B x) + divergence I B x * w x : ℝ) : ℂ))
          ∂riemannianVolume I M := by
        rw [integral_add hdA hdB, integral_const_mul, h1, h2, integral_add hrA hrB,
          integral_const_mul, integral_neg, integral_neg]
      _ = _ := by
        congr 1 with x
        rw [dbarFormalAdjoint_apply, hw, hw]
        simp only [map_add, map_sub, map_mul, conj_ofReal, conj_I]
        push_cast
        ring
  calc _ = ∫ x, conj ((mvfderiv I u x (A x) + Complex.I * mvfderiv I u x (B x)) * w x)
        ∂riemannianVolume I M := by
        congr 1 with x
        rw [hpt, map_mul, conj_ofReal]
        rfl
    _ = _ := by
      rw [integral_conj, key, ← integral_conj]
      congr 1 with x
      simp only [map_mul, conj_conj, conj_ofReal]
      rfl

/-- **The weighted formal adjoint of `∂̄` on an open set.** On a Hausdorff manifold without
boundary with a smooth almost complex structure `J` and a smooth Riemannian metric with volume
`dV`, let `Ω` be open, `ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form with compact
support in `Ω`. Then for every `u : M → ℂ` smooth on `Ω`,
`∫_Ω ⟪∂̄u, f⟫ e^{-ψ} dV = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dV`, where `∂̄u` is Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.dbarFunction` and the pairing is the Hermitian one,
conjugate-linear in `∂̄u`. -/
theorem setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp {Ω : Set M} (hΩ : IsOpen Ω)
    {ψ : M → ℝ} (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm I M ℂ 1}
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) {u : M → ℂ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ u Ω) :
    ∫ x in Ω, complexAlternatingFormInner (TangentSpace I x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (J.dbarFunction u x)) (f.val x) * Real.exp (-ψ x) ∂riemannianVolume I M =
      ∫ x in Ω, conj (u x) * J.dbarFormalAdjointFun ψ f x * Real.exp (-ψ x)
        ∂riemannianVolume I M := by
  obtain ⟨ψ', hψ', -, -, hψψ'⟩ :=
    hf.isCompact.exists_contMDiff_hasCompactSupport_eventuallyEq I hΩ hfΩ hψ
  obtain ⟨u', hu', -, -, huu'⟩ :=
    hf.isCompact.exists_contMDiff_hasCompactSupport_eventuallyEq I hΩ hfΩ hu
  let Ψ : C^∞⟮I, M; ℝ⟯ := ⟨ψ', hψ'⟩
  let U : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨u', hu'⟩
  have hΨ : ⇑Ψ = ψ' := ContMDiffMap.coeFn_mk ψ' hψ'
  have hU : ⇑U = u' := ContMDiffMap.coeFn_mk u' hu'
  have key := J.integral_complexAlternatingFormInner_delBar_mul_exp Ψ hf U
  rw [coe_dbarFormalAdjoint, hΨ, J.dbarFormalAdjointFun_congr hψψ', hU] at key
  have hf0 {x : M} (hx : x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : f.val x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hf0 fun h ↦ hx (hfΩ h), map_zero, zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [J.dbarFormalAdjointFun_eq_zero ψ fun h ↦ hx (hfΩ h), mul_zero, zero_mul]]
  convert key using 2 <;> ext x
  · by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
    · have hdu : J.dbarFunction u x = J.dbarFunction u' x :=
        (J.dbarFunction_congr_of_eventuallyEq (huu'.filter_mono (nhds_le_nhdsSet hx))).symm
      congr 3
      · rw [← ofSubsingleton_dbarFunction_eq_delBar, hdu]
        simp only [SmoothForm.ofFunction_apply_zero, hU]
      · rw [hψψ'.self_of_nhdsSet hx]
    · rw [hf0 hx, map_zero, map_zero, zero_mul, zero_mul]
  · by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
    · rw [huu'.self_of_nhdsSet hx, hψψ'.self_of_nhdsSet hx]
    · rw [J.dbarFormalAdjointFun_eq_zero ψ hx, mul_zero, zero_mul, mul_zero, zero_mul]

end TauCeti.SmoothAlmostComplexStructure

end

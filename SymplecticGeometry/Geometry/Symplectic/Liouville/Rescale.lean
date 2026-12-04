/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Rescaling the primitive of a Liouville field

Let `X` be a Liouville vector field of a closed two-form `σ`, so that `λ = ι_X σ` is a primitive
of `σ`, and let `h` be a smooth function. This file studies the two-form `d(h λ)`
(`SymplecticGeometry.rescaledForm σ X h`) and the vector field
`(h / (h + dh(X))) X` (`SymplecticGeometry.rescaledField X h`). By the Leibniz rule,
`d(h λ) = dh ∧ λ + h σ`, and since `λ(X) = σ(X, X) = 0`, contracting with `X` gives
`ι_X d(h λ) = (h + dh(X)) λ`. So where `h + dh(X)` does not vanish, the rescaled field is the
field dual to the primitive `h λ` of the rescaled form, and it is a Liouville field of that form.

## Main declarations

* `SymplecticGeometry.rescaledForm`: the two-form `d(h ι_X σ)`, with `rescaledForm_def` and the
  pointwise formula `rescaledForm_apply`.
* `SymplecticGeometry.rescaledField`: the field `x ↦ (h x / (h x + dh_x (X x))) • X x`, with
  `rescaledField_def` and `rescaledField_apply`, the smoothness of its factor
  `contMDiff_div_self_add_mvfderiv`, and its smoothness `contMDiff_rescaledField`.
* `SymplecticGeometry.interior_rescaledField_rescaledForm`: `ι_Y d(h λ) = h λ` for the rescaled
  field `Y`, when `h + dh(X)` vanishes nowhere.
* `SymplecticGeometry.isLiouvilleVectorField_rescaledField`: the rescaled field is a Liouville
  field of the rescaled form.
* `SymplecticGeometry.isNondegenerate_rescaledForm` and `isSymplectic_rescaledForm`: the rescaled
  form is nondegenerate when neither `h` nor `h + dh(X)` vanishes anywhere, and then it is
  symplectic if `σ` is.
* `SymplecticGeometry.rescaledForm_one`, `rescaledField_one`: rescaling by `1` changes nothing.
* `SymplecticGeometry.rescaledForm_add`, `rescaledForm_smul` and
  `rescaledForm_one_sub_smul_one_add_smul`: the rescaled form is linear in `h`, so that
  `t ↦ rescaledForm σ X ((1 - t) • 1 + t • h)` interpolates linearly between `σ` and
  `rescaledForm σ X h`.
* `SymplecticGeometry.rescaledField_exp_comp_apply`: rescaling by `exp ∘ f` gives the field
  `(1 + df(X))⁻¹ • X`.
* `SymplecticGeometry.isCompleteVectorField_rescaledField_exp_comp`: for a smooth proper `f` with
  `df(X) ≥ 0`, that field is complete, whether or not `X` is.

## Implementation notes

The field `X` and the function `h` are bundled smooth objects, so that `h • ι_X σ` is a smooth
one-form (Tau Ceti's `TauCeti.SmoothForm.funSMulₗ` and `TauCeti.SmoothTwoForm.interiorₗ`), and the
rescaled form is its exterior derivative `TauCeti.mextDerivₗ`. No Weinstein structure is needed:
only the Liouville condition enters. Nondegeneracy is proved pointwise on the kernel: if
`ι_v d(h λ) = 0`, evaluating on `X` gives `(h + dh(X)) λ(v) = 0`, so `λ(v) = 0`; then
`ι_v σ = -(dh(v) / h) λ`, so `v` is a multiple of `X` by nondegeneracy of `σ`, and evaluating `dh`
on it gives `dh(v) = 0`, hence `v = 0`. The Leibniz rule is Tau Ceti's
`TauCeti.mextDeriv_fun_smul_apply`.

Along the field rescaled by `exp ∘ f`, the function `f` changes at the rate
`df(X) / (1 + df(X)) ∈ [0, 1)`, so with `f` proper the field is complete by Tau Ceti's
`TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`; the argument is that of
`SymplecticGeometry.isCompleteVectorField_dCLiouvilleField_exp_comp`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.1 (i) and Remark 12.2 (a): rescaling the Liouville form of a Weinstein structure by a
  positive function. Here only `h + dh(X) ≠ 0` (and `h ≠ 0` for nondegeneracy) is assumed,
  which holds for a positive `h` with `dh(X) ≥ 0`.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16: reparametrizing by the exponential to make the field complete.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The rescaled form -/

/-- The **rescaled form** `d(h ι_X σ)` of a two-form `σ`, a vector field `X` and a function `h`.
When `X` is a Liouville field of a closed form `σ`, it is `dh ∧ ι_X σ + h σ`
(`SymplecticGeometry.rescaledForm_apply_of_isLiouvilleVectorField`). -/
def rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) : SmoothTwoForm I M :=
  mextDerivₗ I 1 (SmoothForm.funSMulₗ h (σ.interiorₗ X))

variable {σ : SmoothTwoForm I M} {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {h : C^∞⟮I, M; ℝ⟯}

/-- The rescaled form is, by definition, `d(h ι_X σ)`. -/
theorem rescaledForm_def (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X h = mextDerivₗ I 1 (SmoothForm.funSMulₗ h (σ.interiorₗ X)) :=
  (rfl)

/-- The rescaled form is the exterior derivative of the rough one-form `x ↦ h x • (ι_X σ)_x`. -/
theorem coe_rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) :
    (rescaledForm σ X h).val = mextDeriv (fun x ↦ h x • RoughForm.interior X σ.val x) := by
  rw [rescaledForm_def, mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ]

/-- The rescaled form is closed. -/
theorem isClosed_rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) : (rescaledForm σ X h).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ _

/-- **The Leibniz rule for the rescaled form.** With `λ = ι_X σ`,
`d(h λ)(v, w) = dh(v) λ(w) - dh(w) λ(v) + h dλ(v, w)`. -/
theorem rescaledForm_apply (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    (rescaledForm σ X h).val x ![v, w] =
      mvfderiv I h x v * σ.val x ![X x, w] - mvfderiv I h x w * σ.val x ![X x, v] +
        h x * mextDeriv (RoughForm.interior X σ.val) x ![v, w] := by
  have hα := (σ.interiorₗ X).mdifferentiableAt x
  rw [SmoothTwoForm.coe_interiorₗ] at hα
  rw [coe_rescaledForm, mextDeriv_fun_smul_apply (h.contMDiff.mdifferentiableAt (by simp)) hα v w,
    RoughForm.interior_apply, RoughForm.interior_apply]

/-- **The rescaled form of a Liouville field.** If `X` is a Liouville field of a closed form `σ`
and `λ = ι_X σ`, then `d(h λ) = dh ∧ λ + h σ`:
`d(h λ)(v, w) = dh(v) σ(X, w) - dh(w) σ(X, v) + h σ(v, w)`. -/
theorem rescaledForm_apply_of_isLiouvilleVectorField (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (x : M) (v w : TangentSpace I x) :
    (rescaledForm σ X h).val x ![v, w] =
      mvfderiv I h x v * σ.val x ![X x, w] - mvfderiv I h x w * σ.val x ![X x, v] +
        h x * σ.val x ![v, w] := by
  rw [rescaledForm_apply]
  congr 2
  rw [← SmoothTwoForm.coe_interiorₗ, ← mextDerivₗ_apply, hX.mextDerivₗ_interiorₗ hσ]

/-- Rescaling the primitive of a Liouville field by the constant function `1` gives back the
form. -/
@[simp]
theorem rescaledForm_one (hσ : σ.IsClosed) (hX : IsLiouvilleVectorField σ.val X) :
    rescaledForm σ X 1 = σ := by
  rw [rescaledForm_def, SmoothForm.funSMulₗ_one, hX.mextDerivₗ_interiorₗ hσ]

/-- The rescaled form is additive in the function. -/
theorem rescaledForm_add (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h₁ h₂ : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X (h₁ + h₂) = rescaledForm σ X h₁ + rescaledForm σ X h₂ := by
  simp only [rescaledForm_def, SmoothForm.funSMulₗ_add, map_add]

/-- The rescaled form commutes with constant multiples of the function. -/
theorem rescaledForm_smul (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (c : ℝ) (h : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X (c • h) = c • rescaledForm σ X h := by
  simp only [rescaledForm_def, SmoothForm.funSMulₗ_smul, map_smul]

/-- **The rescaled form is affine in the function.** For a Liouville field `X` of a closed form
`σ`, rescaling by `(1 - t) • 1 + t • h` gives `(1 - t) • σ + t • rescaledForm σ X h`. -/
theorem rescaledForm_one_sub_smul_one_add_smul (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    rescaledForm σ X ((1 - t) • 1 + t • h) = (1 - t) • σ + t • rescaledForm σ X h := by
  rw [rescaledForm_add, rescaledForm_smul, rescaledForm_smul, rescaledForm_one hσ hX]

/-! ### The rescaled field -/

/-- The **rescaled field** `(h / (h + dh(X))) X` of a vector field `X` and a function `h`. -/
def rescaledField (X : (x : M) → TangentSpace I x) (h : M → ℝ) : (x : M) → TangentSpace I x :=
  fun x ↦ (h x / (h x + mvfderiv I h x (X x))) • X x

omit [IsManifold I ∞ M] in
/-- The rescaled field is, by definition, `x ↦ (h x / (h x + dh_x (X x))) • X x`. -/
theorem rescaledField_def (X : (x : M) → TangentSpace I x) (h : M → ℝ) :
    rescaledField X h = fun x ↦ (h x / (h x + mvfderiv I h x (X x))) • X x :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- The value of the rescaled field at a point. -/
theorem rescaledField_apply (X : (x : M) → TangentSpace I x) (h : M → ℝ) (x : M) :
    rescaledField X h x = (h x / (h x + mvfderiv I h x (X x))) • X x :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- Rescaling by the constant function `1` leaves the field unchanged. -/
@[simp]
theorem rescaledField_one (X : (x : M) → TangentSpace I x) : rescaledField X 1 = X := by
  funext x
  rw [rescaledField_apply, Pi.one_apply, Pi.one_def, mvfderiv_const]
  simp

/-- The factor `x ↦ h x / (h x + dh_x (X x))` of the rescaled field is smooth for smooth `X` and
`h`, where `h + dh(X)` vanishes nowhere. -/
theorem contMDiff_div_self_add_mvfderiv (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ h x / (h x + mvfderiv I h x (X x)) :=
  h.contMDiff.div₀ (h.contMDiff.add
    ((h.contMDiff.contMDiff_mvfderiv_apply (by simp)).comp X.contMDiff)) hne

/-- The rescaled field of smooth `X` and `h` is smooth where `h + dh(X)` vanishes nowhere. -/
theorem contMDiff_rescaledField (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    ContMDiff I I.tangent ∞ (T% (rescaledField X h)) :=
  (contMDiff_div_self_add_mvfderiv hne).smul_section X.contMDiff

/-! ### The rescaled structure -/

/-- **The contraction of the rescaled form with the rescaled field.** If `X` is a Liouville field
of a closed form `σ` and `h + dh(X)` vanishes nowhere, then
`ι_Y d(h ι_X σ) = h ι_X σ` for `Y = (h / (h + dh(X))) X`. -/
theorem interior_rescaledField_rescaledForm (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    RoughForm.interior (rescaledField X h) (rescaledForm σ X h).val =
      (SmoothForm.funSMulₗ h (σ.interiorₗ X)).val := by
  funext x
  refine ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_
  rw [RoughForm.interior_apply, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ,
    ContinuousAlternatingMap.smul_apply, RoughForm.interior_apply, rescaledField_apply]
  -- The pair `![c • X x, v]`, written so that the formula of the rescaled form applies.
  rw [show (Matrix.vecCons ((h x / (h x + mvfderiv I h x (X x))) • X x) ![v] :
      Fin 2 → TangentSpace I x) = ![(h x / (h x + mvfderiv I h x (X x))) • X x, v] from rfl,
    rescaledForm_apply_of_isLiouvilleVectorField hσ hX]
  set c := h x / (h x + mvfderiv I h x (X x))
  have hc : c * (h x + mvfderiv I h x (X x)) = h x := div_mul_cancel₀ _ (hne x)
  -- Read the values of `σ` at `x` through its bilinear form, which is linear in each slot.
  simp only [← SmoothBundleForm.eval₂_apply, ← SmoothForm.bilinFormAt_apply, map_smul,
    LinearMap.smul_apply, SmoothForm.isAlt_bilinFormAt σ x (X x), smul_eq_mul]
  have hB : σ.val x ![X x, v] = σ.bilinFormAt x (X x) v := by
    rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  linear_combination σ.bilinFormAt x (X x) v * hc - h x * hB

/-- **The rescaled field is a Liouville field of the rescaled form**, when `X` is a Liouville
field of a closed form `σ` and `h + dh(X)` vanishes nowhere. -/
theorem isLiouvilleVectorField_rescaledField (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    IsLiouvilleVectorField (rescaledForm σ X h).val (rescaledField X h) := by
  rw [coe_rescaledForm]
  refine isLiouvilleVectorField_mextDeriv_of_interior_eq ?_
    ((contMDiff_rescaledField hne).mdifferentiable (by simp)) ?_
  · have hs := (SmoothForm.funSMulₗ h (σ.interiorₗ X)).isSmoothForm
    rw [SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ] at hs
    exact hs.of_le (by simp)
  · simpa only [← coe_rescaledForm, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ] using
      interior_rescaledField_rescaledForm hσ hX hne

/-- **The rescaled form is nondegenerate** when `σ` is closed and nondegenerate, `X` is a
Liouville field of `σ`, and neither `h` nor `h + dh(X)` vanishes. -/
theorem isNondegenerate_rescaledForm (hσ : σ.IsClosed) (hnd : σ.IsNondegenerate)
    (hX : IsLiouvilleVectorField σ.val X) (hh : ∀ x, h x ≠ 0)
    (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    (rescaledForm σ X h).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hnd ⊢
  intro x v hv
  set B := σ.bilinFormAt x
  set a := mvfderiv I h x v
  set b := mvfderiv I h x (X x)
  -- The rescaled form at `x`, through the bilinear form `B` of `σ`.
  have hR (w : TangentSpace I x) :
      (rescaledForm σ X h).eval₂ x v w = a * B (X x) w - mvfderiv I h x w * B (X x) v +
        h x * B v w := by
    rw [SmoothBundleForm.eval₂_apply, rescaledForm_apply_of_isLiouvilleVectorField hσ hX]
    simp only [B, a, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  have hBX : B (X x) (X x) = 0 := SmoothForm.isAlt_bilinFormAt σ x (X x)
  have hswap : B v (X x) = -B (X x) v := by
    simpa only [B, SmoothForm.bilinFormAt_apply] using SmoothBundleForm.eval₂_swap σ x v (X x)
  -- Evaluating on `X` gives `(h + dh(X)) λ(v) = 0`.
  have hlam : B (X x) v = 0 := by
    have h₁ := hR (X x)
    rw [hv, hBX, hswap] at h₁
    exact (mul_eq_zero.1 (by linear_combination h₁)).resolve_left (hne x)
  -- Then `ι_v σ = -(dh(v) / h) ι_X σ`, so `v + (dh(v) / h) X` is in the kernel of `σ`.
  have hker : v + (a / h x) • X x = 0 := by
    refine hnd x _ fun w ↦ ?_
    have hw := hR w
    rw [hv, hlam] at hw
    rw [← SmoothForm.bilinFormAt_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    field_simp [hh x]
    linear_combination -hw
  -- Evaluating `dh` on `v = -(dh(v) / h) X` gives `dh(v) (h + dh(X)) = 0`, so `dh(v) = 0`.
  have hv' : v = -(a / h x) • X x := by rw [neg_smul, eq_neg_iff_add_eq_zero, hker]
  have ha : a = 0 := by
    have h₂ : a = -(a / h x) * b := by
      conv_lhs => rw [show a = mvfderiv I h x v from rfl, hv']
      rw [map_smul, smul_eq_mul]
    have h₃ : a * (h x + b) = 0 := by
      field_simp [hh x] at h₂
      linear_combination h₂
    exact (mul_eq_zero.1 h₃).resolve_right (hne x)
  rw [hv', ha, zero_div, neg_zero, zero_smul]

/-- **The rescaled form is symplectic** when `σ` is, `X` is a Liouville field of `σ`, and neither
`h` nor `h + dh(X)` vanishes. -/
theorem isSymplectic_rescaledForm (hσ : σ.IsSymplectic) (hX : IsLiouvilleVectorField σ.val X)
    (hh : ∀ x, h x ≠ 0) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    (rescaledForm σ X h).IsSymplectic :=
  ⟨isClosed_rescaledForm σ X h,
    isNondegenerate_rescaledForm hσ.isClosed hσ.isNondegenerate hX hh hne⟩

/-! ### Rescaling by the exponential of a function -/

omit [IsManifold I ∞ M] in
/-- **The field rescaled by `exp ∘ f`.** Where `f` is differentiable, rescaling `X` by `exp ∘ f`
gives `(1 + df(X))⁻¹ • X`. -/
theorem rescaledField_exp_comp_apply (X : (x : M) → TangentSpace I x) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    rescaledField X (Real.exp ∘ f) x = (1 + mvfderiv I f x (X x))⁻¹ • X x := by
  simp only [rescaledField_apply, Function.comp_def, mvfderiv_exp hf,
    smul_apply, smul_eq_mul]
  rw [← mul_one_add, div_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- **Rescaling by `exp ∘ f` makes a field complete.** Let `X` be a smooth vector field and `f` a
smooth proper function with `df(X) ≥ 0`. Then the rescaled field `(1 + df(X))⁻¹ • X` of `X` by
`exp ∘ f` is complete, whether or not `X` is: along it, `f` changes at a rate in `[0, 1)`. -/
theorem isCompleteVectorField_rescaledField_exp_comp [T2Space M] [BoundarylessManifold I M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : IsProperMap f) (hXf : ∀ x, 0 ≤ mvfderiv I f x (X x)) :
    IsCompleteVectorField (rescaledField X (Real.exp ∘ f)) := by
  have hfd : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hY : rescaledField X (Real.exp ∘ f) = fun x ↦ (1 + mvfderiv I f x (X x))⁻¹ • X x :=
    funext fun x ↦ rescaledField_exp_comp_apply X (hfd x)
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ (1 + mvfderiv I f x (X x))⁻¹ :=
    (contMDiff_const.add ((hf.contMDiff_mvfderiv_apply (by simp)).comp hX)).inv₀
      fun x ↦ (add_pos_of_pos_of_nonneg one_pos (hXf x)).ne'
  rw [hY]
  refine isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    ((hc.smul_section hX).of_le (by simp)) hfp hfd (C := 1) fun x ↦ ?_
  have h₀ := hXf x
  rw [map_smul, smul_eq_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

end SymplecticGeometry

end

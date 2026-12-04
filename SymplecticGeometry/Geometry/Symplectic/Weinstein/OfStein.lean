/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Potential

/-!
# The Liouville field and the Weinstein structure of a Stein function

Let `M` be a complex manifold modelled on `E`, seen as a real manifold, with complex structure
`J = ofComplexManifold E M`. For a smooth real function `φ`, write `λ_φ = -dφ ∘ J`, Tau Ceti's
`J.covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))`, and
`ω_φ = dλ_φ`. The vector field `dCLiouvilleField φ` is `(ω_φ♭)⁻¹ λ_φ`, the vector field `X`
with `ι_X ω_φ = λ_φ` wherever `ω_φ` is nondegenerate, and zero at the points where the flat
map of `ω_φ` is not invertible.

For `φ` strictly plurisubharmonic at every point, as a Stein function is, `ω_φ` is a Kähler
form, so `X` is smooth, it is a Liouville field of `ω_φ` (`L_X ω_φ = dλ_φ = ω_φ`), and it
is the gradient of `φ` for the Kähler metric `g(u, w) = ω_φ(u, J w)`: indeed
`g(X, w) = ω_φ(X, J w) = λ_φ(J w) = -dφ(J J w) = dφ(w)`. Hence it is
gradient-like for `φ`, with `δ = 1 / 2`. This is the Weinstein manifold of a Stein function of
Cieliebak–Eliashberg, §11.5.

The field need not be complete, but it becomes complete after a convex reparametrization of `φ`
(Cieliebak–Eliashberg, Remark 11.16), and `h = exp` serves for every Stein function. For
`ψ = h ∘ φ` the composition formulas give `λ_ψ = h'(φ) λ_φ` and
`ω_ψ = h'(φ) ω_φ + h''(φ) dφ ∧ λ_φ`, and evaluating `ι_X ω_ψ = λ_ψ` on `J X` for the field `X`
of `ψ` gives `h'(φ) dφ(X) = h'(φ) ω_φ(X, J X) + h''(φ) (dφ(X)² + dφ(J X)²)`. For `h = exp`
this forces `0 ≤ dφ(X) ≤ 1`, so the proper function `φ` changes at a bounded rate along `X`,
and Tau Ceti's `TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le` makes `X`
complete.

## Main declarations

* `SymplecticGeometry.dCLiouvilleField`: the field `(ω_φ♭)⁻¹ λ_φ`, with
  `SymplecticGeometry.dCLiouvilleField_def`.
* `SymplecticGeometry.apply_dCLiouvilleField_of_isInvertible`: `ω_φ(X, w) = λ_φ(w)` at a point
  where the flat map of `ω_φ` is invertible.
* `SymplecticGeometry.apply_dCLiouvilleField_toEndomorphism`: `ω_φ(X, J w) = dφ(w)` at such a
  point.
* `SymplecticGeometry.dCLiouvilleField_eq_of_forall`: at a point where `φ` is strictly
  plurisubharmonic, a vector `v` with `ω_φ(v, J w) = dφ(w)` for every `w` is the field.
* `SymplecticGeometry.four_mul_re_manifoldLeviForm_dCLiouvilleField`: at such a point,
  `4 Re L_φ(X, w) = dφ(w)` for the Liouville field `X` and the Levi form `L_φ` of `φ`.
* `SymplecticGeometry.dCLiouvilleField_eq_of_eq_mul_add`: `A * φ + c₀`, for `A ≠ 0`, has the
  same Liouville field as `φ`, by Tau Ceti's `ContinuousLinearMap.inverse_smul`.
* `SymplecticGeometry.interior_dCLiouvilleField`: `ι_X ω_φ = λ_φ` when `ω_φ` is nondegenerate,
  as it is for a Stein function by `SymplecticGeometry.IsSteinFunction.isSymplectic`.
* `SymplecticGeometry.contMDiff_dCLiouvilleField`: the field is smooth when `ω_φ` is
  nondegenerate.
* `SymplecticGeometry.isLiouvilleVectorField_dCLiouvilleField`: when `ω_φ` is nondegenerate,
  the field is a Liouville field of `ω_φ`, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsSymplectic.mlieDerivForm_interiorEquiv_symm`.
* `SymplecticGeometry.dCLiouvilleField_mem_of_codisjoint`: at a point where `φ` is strictly
  plurisubharmonic, the field lies in a subspace `T` with `T + N` the whole tangent space,
  for some subspace `N` on which `dφ` vanishes and with `ω_φ(T, J N) = 0`.
* `SymplecticGeometry.contMDiffAt_dCLiouvilleField` and
  `SymplecticGeometry.mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero`: at a single point where the
  flat map of `ω_φ` is invertible, the field is smooth, and it vanishes only at critical points
  of `φ`.
* `SymplecticGeometry.mvfderiv_dCLiouvilleField_pos`: at a single point where `φ` is strictly
  plurisubharmonic, `φ` increases along the field where it does not vanish.
* `SymplecticGeometry.dCLiouvilleField_eq_mgradient`: for `φ` strictly plurisubharmonic at
  every point, the field is the gradient of `φ` for the metric of the compatible pair `(ω_φ, J)`.
* `SymplecticGeometry.isGradientLike_dCLiouvilleField`: for `φ` strictly plurisubharmonic at
  every point, the field is gradient-like for `φ`, by `isGradientLike_mgradient`.
* `SymplecticGeometry.mul_mvfderiv_dCLiouvilleField_comp`: the identity above, for any
  `ψ = g ∘ φ`.
* `SymplecticGeometry.mvfderiv_dCLiouvilleField_exp_comp_mem_Icc`: `0 ≤ dφ(X) ≤ 1` for the
  field `X` of `exp ∘ φ`.
* `SymplecticGeometry.isCompleteVectorField_dCLiouvilleField_exp_comp`: the field of `exp ∘ φ`
  is complete for a Stein function `φ`.
* `SymplecticGeometry.IsSteinFunction.exists_comp_isCompleteVectorField`: a smooth `h` with
  `h' > 0` and `h'' ≥ 0` for which the field of `h ∘ φ` is complete.
* `SymplecticGeometry.IsSteinFunction.isWeinsteinStructure`: a generalized Morse Stein function
  `ψ` whose Liouville field `X` is complete gives the Weinstein structure `(ω_ψ, X, ψ)`.
* `SymplecticGeometry.IsSteinFunction.isWeinsteinStructure_comp`: for a Stein function `φ` that
  is generalized Morse, `ψ = exp ∘ φ` is a Stein function, and the previous result applies to it:
  `(ω_ψ, X, ψ)`, with `X` the Liouville field of `ψ`, is a Weinstein structure.
* `SymplecticGeometry.IsSteinFunction.exists_isWeinsteinStructure`: every Stein function has a
  Morse perturbation `φ'` such that `ψ = exp ∘ φ'` is a Morse Stein function with the
  Weinstein structure `(ω_ψ, X, ψ)`; the perturbation is
  `SymplecticGeometry.IsSteinFunction.exists_isMorse`. This is the direction from Stein to
  Weinstein of Cieliebak–Eliashberg, §11.5 and Definition 11.15.
* `SymplecticGeometry.mpullback_covectorComplexStructure_mextDerivₗ_ofFunction` and
  `SymplecticGeometry.mpullback_mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction`: for a
  holomorphic map `h` and `φ = ψ ∘ h`, `h^* λ_ψ = λ_φ` and `h^* ω_ψ = ω_φ`, from the library's
  `TauCeti.SmoothAlmostComplexStructure.mpullback_covectorComplexStructure`.
* `SymplecticGeometry.mfderiv_dCLiouvilleField_of_eq_comp`: where moreover the complex derivative
  of `h` is bijective and `ψ` is strictly plurisubharmonic, `dh` carries the Liouville field of
  `φ` to that of `ψ`. That `φ` is then strictly plurisubharmonic is Tau Ceti's
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`.

## Implementation notes

The field is defined pointwise with `ContinuousLinearMap.inverse`, as Tau Ceti's
`TauCeti.SmoothTwoForm.hamiltonianVectorField`, rather than through Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv`, which needs nondegeneracy everywhere to
be stated. Where `ω_φ` is nondegenerate the two agree
(`SymplecticGeometry.dCLiouvilleField_eq_interiorEquiv_symm`), which gives the contraction
identity and the smoothness.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.5, Definition 11.15, Remark 11.16
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **Liouville field of a function** `φ` on a complex manifold: the vector field
`X = (ω_φ♭)⁻¹ λ_φ`, where `λ_φ = -dφ ∘ J` and `ω_φ = dλ_φ`. Where the flat map of `ω_φ` is
invertible, `X` is the vector with `ι_X ω_φ = λ_φ`; elsewhere it is `0`. -/
def dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).inverse
    (SmoothForm.degreeOneEquiv ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) x)

/-- The Liouville field of `φ` unfolds as the inverse flat map of `ω_φ` applied to `λ_φ`. -/
theorem dCLiouvilleField_def (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    dCLiouvilleField φ x =
      (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
          ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).inverse
        (SmoothForm.degreeOneEquiv ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) x) :=
  (rfl)

/-- At a point where the flat map of `ω_φ` is invertible, `ω_φ(X, w) = λ_φ(w)` for the
Liouville field `X` of `φ`. -/
theorem apply_dCLiouvilleField_of_isInvertible (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x ![dCLiouvilleField φ x, w] =
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x ![w] := by
  rw [← SmoothBundleForm.eval₂_apply, dCLiouvilleField_def,
    SmoothTwoForm.eval₂_flat_inverse_apply hx, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- **The Liouville field paired with `J w`.** At a point where the flat map of `ω_φ` is
invertible, `ω_φ(X, J w) = dφ(w)` for the Liouville field `X` of `φ`. -/
theorem apply_dCLiouvilleField_toEndomorphism (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![dCLiouvilleField φ x, (ofComplexManifold E M).toEndomorphism x w] =
      mvfderiv 𝓘(ℝ, E) φ x w := by
  -- `λ_φ(J w) = -dφ(J (J w)) = dφ(w)`
  rw [apply_dCLiouvilleField_of_isInvertible φ hx, covectorComplexStructure_apply_vec,
    SmoothAlmostComplexStructure.apply_apply, SmoothForm.mextDerivₗ_ofFunction_apply, map_neg,
    _root_.neg_neg]

/-- **The Liouville field is unchanged by an affine change of the function.** If
`ψ = A * φ + c₀` with `A ≠ 0`, then `ψ` and `φ` have the same Liouville field: `λ_ψ = A λ_φ` and
`ω_ψ = A ω_φ`, so the flat map of `ω_ψ` is invertible exactly where that of `ω_φ` is, and the
factor `A` cancels. -/
theorem dCLiouvilleField_eq_of_eq_mul_add {φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {A c₀ : ℝ} (hA : A ≠ 0)
    (hψ : ∀ x, ψ x = A * φ x + c₀) : dCLiouvilleField ψ = dCLiouvilleField φ := by
  have hg (x : M) : HasDerivAt (fun t ↦ A * t + c₀) A (φ x) := by
    simpa using ((hasDerivAt_id (φ x)).const_mul A).add_const c₀
  -- `λ_ψ = A λ_φ` and `ω_ψ = A ω_φ + 0 (dφ ∧ λ_φ)`.
  have hl := covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
    (J := ofComplexManifold E M) (g' := ContMDiffMap.const A) hψ hg
  have hω := mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
    (J := ofComplexManifold E M) (g' := fun _ ↦ A) (g'' := fun _ ↦ 0)
    (a := ContMDiffMap.const A) (b := 0) hψ (fun _ ↦ rfl) (fun _ ↦ rfl) hg
    (fun _ ↦ hasDerivAt_const _ _)
  rw [SmoothForm.funSMulₗ_zero, add_zero, SmoothForm.funSMulₗ_const] at hω
  rw [SmoothForm.funSMulₗ_const] at hl
  funext x
  rw [dCLiouvilleField_def, dCLiouvilleField_def, hω, hl, SmoothTwoForm.flat_smul,
    ContinuousLinearMap.inverse_smul, map_smul, smul_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, map_smul, inv_smul_smul₀ hA]

/-- **The rate of change of `φ` along the Liouville field of `g ∘ φ`.** Let `ψ = g ∘ φ`, where the
derivative of `g` at `φ x` is `g' (φ x)` and that of `g'` is `g'' (φ x)`, and let the smooth
functions `a` and `b` be `g' ∘ φ` and `g'' ∘ φ`. At a point where the flat map of `ω_ψ` is
invertible, the Liouville field `X` of `ψ` satisfies
`a dφ(X) = a ω_φ(X, J X) + b (dφ(X)² + dφ(J X)²)`. -/
theorem mul_mvfderiv_dCLiouvilleField_comp {g g' g'' : ℝ → ℝ} {φ ψ a b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ x, ψ x = g (φ x)) (ha : ∀ x, a x = g' (φ x)) (hb : ∀ x, b x = g'' (φ x))
    (hg : ∀ x, HasDerivAt g (g' (φ x)) (φ x)) (hg' : ∀ x, HasDerivAt g' (g'' (φ x)) (φ x))
    {x : M} (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) x).IsInvertible) :
    a x * mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) =
      a x * (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
          ![dCLiouvilleField ψ x, (ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x)] +
      b x * (mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ^ 2 +
        mvfderiv 𝓘(ℝ, E) φ x
          ((ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x)) ^ 2) := by
  -- The wedge is read in degree `0 + 1 + 1`, which is `2` by definition.
  have hcast (u w : TangentSpace 𝓘(ℝ, E) x) :
      ![u, w] ∘ Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) = ![u, w] := rfl
  -- Evaluate `ι_X ω_ψ = λ_ψ` on `J X`, with `ω_ψ = a ω_φ + b (dφ ∧ λ_φ)` and `λ_ψ = a λ_φ`.
  have key := apply_dCLiouvilleField_of_isInvertible ψ hx
    ((ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x))
  rw [mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt hψ ha hb hg hg',
    covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt (g' := a) hψ
      fun y ↦ ha y ▸ hg y] at key
  simp only [SmoothBundleForm.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    SmoothForm.extDerivWedgeₗ_apply, hcast, RoughForm.wedge_apply_one_one,
    mextDeriv_ofFunction_apply, covectorComplexStructure_apply_vec,
    SmoothForm.mextDerivₗ_ofFunction_apply, SmoothAlmostComplexStructure.apply_apply, map_neg,
    ← mvfderiv_apply_eq_mfderiv_apply] at key
  linear_combination -key

variable [FiniteDimensional ℂ E]

/-- **The Liouville field is the gradient of `φ` for `ω_φ(·, J ·)`.** At a point `x` where `φ` is
strictly plurisubharmonic, a tangent vector `v` with `ω_φ(v, J w) = dφ(w)` for every `w` is the
Liouville field of `φ` at `x`. -/
theorem dCLiouvilleField_eq_of_forall {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : ∀ w, (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] = mvfderiv 𝓘(ℝ, E) φ x w) :
    dCLiouvilleField φ x = v := by
  have hinv := isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ
  -- The flat map of `ω_φ` at `x` is injective, and takes the same value at both vectors.
  refine hinv.injective (ContinuousLinearMap.ext fun u ↦ ?_)
  obtain ⟨w, rfl⟩ := (ofComplexManifold E M).surjective x u
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply, apply_dCLiouvilleField_toEndomorphism φ hinv, hv]

/-- **The Liouville field through the Levi form.** At a point `x` where `φ` is strictly
plurisubharmonic, `4 Re L_φ(X, w) = dφ(w)` for the Liouville field `X` of `φ` and every tangent
vector `w`. -/
theorem four_mul_re_manifoldLeviForm_dCLiouvilleField {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (w : TangentSpace 𝓘(ℝ, E) x) :
    4 * (manifoldLeviForm E φ x (dCLiouvilleField φ x) w).re = mvfderiv 𝓘(ℝ, E) φ x w := by
  rw [← mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
    apply_dCLiouvilleField_toEndomorphism φ
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ)]

/-- Where `ω_φ` is nondegenerate, the Liouville field of `φ` is the vector field that Tau Ceti's
contraction equivalence `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` assigns to
`λ_φ`. -/
theorem dCLiouvilleField_eq_interiorEquiv_symm (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    dCLiouvilleField φ = ⇑(hω.interiorEquiv.symm ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) :=
  funext fun x ↦ by
    rw [dCLiouvilleField_def, SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply]

/-- Where `ω_φ` is nondegenerate, the Liouville field `X` of `φ` satisfies `ι_X ω_φ = λ_φ`. -/
theorem interior_dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    RoughForm.interior (dCLiouvilleField φ) (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val =
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val := by
  rw [dCLiouvilleField_eq_interiorEquiv_symm φ hω,
    SmoothTwoForm.IsNondegenerate.interior_interiorEquiv_symm]

/-- Where `ω_φ` is nondegenerate, the Liouville field of `φ` is smooth. -/
theorem contMDiff_dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (dCLiouvilleField φ)) := by
  rw [dCLiouvilleField_eq_interiorEquiv_symm φ hω]
  exact ContMDiffSection.contMDiff _

variable {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- **The Liouville field of `φ` is a Liouville field** where `ω_φ` is nondegenerate:
`L_X ω_φ = ω_φ`. -/
theorem isLiouvilleVectorField_dCLiouvilleField
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    IsLiouvilleVectorField (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val (dCLiouvilleField φ) := by
  have hσ : SmoothTwoForm.IsSymplectic (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) :=
    ⟨SmoothForm.isClosed_mextDerivₗ _, hω⟩
  rw [isLiouvilleVectorField_iff, dCLiouvilleField_eq_interiorEquiv_symm φ hω,
    hσ.mlieDerivForm_interiorEquiv_symm, mextDerivₗ_apply]

/-- **A criterion for the Liouville field to lie in a subspace.** Let `φ` be strictly
plurisubharmonic at `x`, and let `T` and `N` be real subspaces of the tangent space at `x` with
`T + N` the whole tangent space, such that `dφ` vanishes on `N` at `x` and `ω_φ(u, J n) = 0`
for `u ∈ T` and `n ∈ N`. Then the Liouville field of `φ` at `x` lies in `T`. -/
theorem dCLiouvilleField_mem_of_codisjoint {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x)
    {T N : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} (hTN : Codisjoint T N)
    (hdφ : ∀ n ∈ N, mvfderiv 𝓘(ℝ, E) φ x n = 0)
    (hω : ∀ u ∈ T, ∀ n ∈ N, (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![u, (ofComplexManifold E M).toEndomorphism x n] = 0) :
    dCLiouvilleField φ x ∈ T := by
  obtain ⟨u, n, hu, hn, hX⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hTN (dCLiouvilleField φ x)
  -- `ω_φ(X, J n) = dφ(n) = 0`, and `ω_φ(u, J n) = 0`, so `ω_φ(n, J n) = 0`.
  have key := apply_dCLiouvilleField_toEndomorphism φ
    (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ) n
  rw [← hX, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_apply, hω u hu n hn, zero_add, hdφ n hn] at key
  -- Strict plurisubharmonicity at `x` forces `n = 0`.
  obtain rfl : n = 0 := by
    by_contra hn0
    exact (hφ.pos_eval₂ hn0).ne' key
  simpa [← hX] using hu

/-- **The Liouville field is smooth where `ω_φ` is nondegenerate.** If the flat map of `ω_φ` is
invertible at `x`, as it is where `φ` is strictly plurisubharmonic
(`isInvertible_flat_mextDerivₗ_covectorComplexStructure`), the Liouville field of `φ` is smooth
at `x`, as a map into the tangent bundle. -/
theorem contMDiffAt_dCLiouvilleField {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (dCLiouvilleField φ)) x := by
  have hl := (SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := id) (m₀ := x)
    (α := fun _ : M ↦ (ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).2
    ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).contMDiff.contMDiffAt
  exact SmoothTwoForm.contMDiffAt_sectionAlong_flat_inverse_apply (b := id)
    (σ := fun _ : M ↦ mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
    (SmoothForm.contMDiff _).contMDiffAt hx hl

/-- **`φ` increases along its Liouville field.** At a point `x` where `φ` is strictly
plurisubharmonic and the Liouville field `X` of `φ` does not vanish, `dφ(X) = ω_φ(X, J X) > 0`.
-/
theorem mvfderiv_dCLiouvilleField_pos {x : M} (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (h : dCLiouvilleField φ x ≠ 0) : 0 < mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField φ x) := by
  rw [← apply_dCLiouvilleField_toEndomorphism φ
    (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ), ← SmoothBundleForm.eval₂_apply]
  exact hφ.pos_eval₂ h

omit [FiniteDimensional ℂ E] in
/-- **The zeros of the Liouville field are critical points.** At a point `x` where the flat map
of `ω_φ` is invertible and the Liouville field of `φ` vanishes, the differential of `φ`
vanishes: `dφ(w) = ω_φ(X, J w)` for every `w`. -/
theorem mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (h : dCLiouvilleField φ x = 0) :
    mvfderiv 𝓘(ℝ, E) φ x = 0 := by
  ext w
  rw [zero_apply, ← apply_dCLiouvilleField_toEndomorphism φ hx w, h]
  exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl

/-- **The Liouville field of a strictly plurisubharmonic function is a gradient.** If `φ` is
strictly plurisubharmonic at every point, the Liouville field of `φ` is the gradient of `φ` for
the Kähler metric `g(u, w) = ω_φ(u, J w)` of the compatible pair `(ω_φ, J)`. -/
theorem dCLiouvilleField_eq_mgradient (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    letI := (isKahler_mextDerivₗ_covectorComplexStructure hφ).compatible.riemannianBundle
    dCLiouvilleField φ = mgradient 𝓘(ℝ, E) φ := by
  have hK := isKahler_mextDerivₗ_covectorComplexStructure hφ
  let := hK.compatible.riemannianBundle
  funext x
  refine eq_mgradient_iff.2 fun v ↦ ?_
  -- `g(X, v) = ω_φ(X, J v) = λ_φ(J v) = -dφ(J J v) = dφ(v)`
  rw [hK.compatible.inner_eq_eval₂, SmoothBundleForm.eval₂_apply,
    apply_dCLiouvilleField_toEndomorphism φ (hK.isSymplectic.isNondegenerate.isInvertible_flat x)]

/-- **The Liouville field of a strictly plurisubharmonic function is gradient-like** for the
function. -/
theorem isGradientLike_dCLiouvilleField (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    IsGradientLike φ (dCLiouvilleField φ) := by
  rw [dCLiouvilleField_eq_mgradient hφ, SmoothTwoForm.Compatible.riemannianBundle_def]
  exact isGradientLike_mgradient _ _

/-- **The Liouville field of `exp ∘ φ` moves `φ` at a bounded rate.** If `φ` is strictly
plurisubharmonic at every point and `ψ = exp ∘ φ`, then
`0 ≤ dφ(X) ≤ 1` for the Liouville field `X` of `ψ`. -/
theorem mvfderiv_dCLiouvilleField_exp_comp_mem_Icc {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) (hψ : ⇑ψ = Real.exp ∘ φ)
    (x : M) : mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ∈ Set.Icc 0 1 := by
  have hψφ : ∀ y, IsManifoldStrictlyPlurisubharmonicAt E ψ y := fun y ↦
    hψ ▸ (hφ y).exp_comp (φ.contMDiff.contMDiffAt.of_le (by simp))
  have hω := (isKahler_mextDerivₗ_covectorComplexStructure hψφ).isSymplectic.isNondegenerate
  have hψx (y : M) : ψ y = Real.exp (φ y) := congrFun hψ y
  have key := mul_mvfderiv_dCLiouvilleField_comp (a := ψ) (b := ψ) hψx hψx hψx
    (fun _ ↦ Real.hasDerivAt_exp _) (fun _ ↦ Real.hasDerivAt_exp _) (hω.isInvertible_flat x)
  set X := dCLiouvilleField ψ x
  have hpos : 0 < ψ x := hψx x ▸ Real.exp_pos _
  -- `ω_φ(X, J X) ≥ 0`, since `J` tames `ω_φ`.
  have hωX : 0 ≤ (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![X, (ofComplexManifold E M).toEndomorphism x X] := by
    have hK := isKahler_mextDerivₗ_covectorComplexStructure hφ
    simpa only [SmoothBundleForm.eval₂_apply] using hK.compatible.tames.eval₂_nonneg x X
  -- `dφ(X) = ω_φ(X, J X) + dφ(X)² + dφ(J X)²`
  have e := mul_left_cancel₀ hpos.ne' (key.trans (mul_add _ _ _).symm)
  constructor <;>
    nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x ((ofComplexManifold E M).toEndomorphism x X))]

/-- **The Liouville field of `exp ∘ φ` is complete** for a Stein function `φ` on a Hausdorff
complex manifold: `φ` is proper, and changes at a rate in `[0, 1]` along the field. -/
theorem isCompleteVectorField_dCLiouvilleField_exp_comp [T2Space M] {φ : M → ℝ}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : IsSteinFunction E φ) (hψ : ⇑ψ = Real.exp ∘ φ) :
    IsCompleteVectorField (dCLiouvilleField ψ) := by
  have hω := (isKahler_mextDerivₗ_covectorComplexStructure fun y ↦
    hψ ▸ hφ.exp_comp.isStrictlyPlurisubharmonic y).isSymplectic.isNondegenerate
  refine isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    ((contMDiff_dCLiouvilleField ψ hω).of_le (by simp)) hφ.isProperMap
    (hφ.contMDiff.mdifferentiable (by simp)) (C := 1) fun x ↦ ?_
  obtain ⟨h0, h1⟩ : mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ∈ Set.Icc 0 1 :=
    mvfderiv_dCLiouvilleField_exp_comp_mem_Icc (φ := ⟨φ, hφ.contMDiff⟩)
      hφ.isStrictlyPlurisubharmonic hψ x
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **A convex reparametrization makes the Liouville field of a Stein function complete.** For a
Stein function `φ` on a Hausdorff complex manifold there is a smooth `h : ℝ → ℝ` with `h' > 0`
and `h'' ≥ 0` such that the Liouville field of the Stein function `h ∘ φ`
(`SymplecticGeometry.IsSteinFunction.comp`) is complete; `h = exp` works. -/
theorem IsSteinFunction.exists_comp_isCompleteVectorField [T2Space M] {φ : M → ℝ}
    (hφ : IsSteinFunction E φ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, 0 ≤ iteratedDeriv 2 h t) ∧
      ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑ψ = h ∘ φ ∧ IsCompleteVectorField (dCLiouvilleField ψ) :=
  ⟨Real.exp, Real.contDiff_exp,
    fun t ↦ by simp [Real.exp_pos], fun t ↦ by simp [(Real.exp_pos t).le],
    ⟨Real.exp ∘ φ, hφ.exp_comp.contMDiff⟩, rfl,
    isCompleteVectorField_dCLiouvilleField_exp_comp hφ rfl⟩

/-! ### The Weinstein structure of a Stein function -/

/-- **The Weinstein structure of a Stein function with complete Liouville field.** If `ψ` is a
generalized Morse Stein function whose Liouville field `X` is complete, then `(ω_ψ, X, ψ)` is a
Weinstein structure, where `ω_ψ = d(-dψ ∘ J)`. -/
theorem IsSteinFunction.isWeinsteinStructure {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hS : IsSteinFunction E ψ) (hm : IsGeneralizedMorse E ψ)
    (hc : IsCompleteVectorField (dCLiouvilleField ψ)) :
    IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ :=
  have hω := hS.isSymplectic
  { isSymplectic := hω
    contMDiff_field := contMDiff_dCLiouvilleField ψ hω.isNondegenerate
    isLiouvilleVectorField := isLiouvilleVectorField_dCLiouvilleField hω.isNondegenerate
    isCompleteVectorField := hc
    isProperMap := hS.isProperMap
    bddBelow := hS.bddBelow
    isGeneralizedMorse := hm
    isGradientLike := isGradientLike_dCLiouvilleField hS.isStrictlyPlurisubharmonic }

/-- **The Weinstein structure of `exp ∘ φ`.** If `φ` is a Stein function on a Hausdorff complex
manifold that is generalized Morse, and `ψ = exp ∘ φ`, then `ψ` is a Stein function and
`(ω_ψ, X, ψ)` is a Weinstein structure, where `ω_ψ = d(-dψ ∘ J)` and `X` is the Liouville field
of `ψ`. -/
theorem IsSteinFunction.isWeinsteinStructure_comp [T2Space M] {φ : M → ℝ}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : IsSteinFunction E φ) (hm : IsGeneralizedMorse E φ)
    (hψ : ⇑ψ = Real.exp ∘ φ) :
    IsSteinFunction E ψ ∧
      IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ := by
  have hS : IsSteinFunction E ψ := hψ ▸ hφ.exp_comp
  exact ⟨hS, hS.isWeinsteinStructure
    (hψ ▸ hm.comp Real.contDiff_exp fun x ↦ by simp [Real.exp_pos])
    (isCompleteVectorField_dCLiouvilleField_exp_comp hφ hψ)⟩

/-- **From Stein to Weinstein.** For a Stein function `φ` on a Hausdorff complex manifold there
is a Morse Stein function `φ'` within `C⁰` distance `1` of `φ`, whose critical points have real
Morse index at most `dim_ℂ E`, such that `ψ = exp ∘ φ'` is a Morse Stein function and
`(ω_ψ, X, ψ)` is a Weinstein structure, where `ω_ψ = d(-dψ ∘ J)` and `X` is the Liouville field
of `ψ`. -/
theorem IsSteinFunction.exists_isWeinsteinStructure [T2Space M] {φ : M → ℝ}
    (hφ : IsSteinFunction E φ) :
    ∃ φ' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, IsMorse 𝓘(ℝ, E) φ' ∧ IsSteinFunction E φ' ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) φ', manifoldMorseIndex 𝓘(ℝ, E) φ' x ≤ finrank ℂ E) ∧
      (∀ x, |φ' x - φ x| < 1) ∧
      ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑ψ = Real.exp ∘ φ' ∧ IsMorse 𝓘(ℝ, E) ψ ∧
        IsSteinFunction E ψ ∧
        IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
          ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ := by
  obtain ⟨φ', hm, hS, hi, hd⟩ := hφ.exists_isMorse
  let ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨Real.exp ∘ φ', hS.exp_comp.contMDiff⟩
  have hψ : ⇑ψ = Real.exp ∘ φ' := rfl
  obtain ⟨hSψ, hW⟩ := hS.isWeinsteinStructure_comp hm.isGeneralizedMorse hψ
  refine ⟨φ', hm, hS, hi, hd, ψ, hψ, ?_, hSψ, hW⟩
  rw [hψ]
  exact hm.scalar_comp (fun _ ↦ Real.contDiff_exp.contDiffAt) fun _ ↦ by
    simp [(Real.exp_pos _).ne']

/-! ### Naturality under holomorphic maps -/

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {h : M → N}

omit [FiniteDimensional ℂ E] in
/-- **`λ_ψ` pulls back along holomorphic maps.** If `h : M → N` is a smooth holomorphic map of
complex manifolds and `φ = ψ ∘ h`, then `h^* λ_ψ = λ_φ`, where `λ_ψ = -dψ ∘ J`. -/
theorem mpullback_covectorComplexStructure_mextDerivₗ_ofFunction
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h) (hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') h)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯} (hφ : ⇑φ = ψ ∘ h) :
    SmoothForm.mpullback h hh ((ofComplexManifold E' N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E') 0 (SmoothForm.ofFunction ψ))) =
      (ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) := by
  -- `h^* ψ = φ` as `0`-forms, so `h^* dψ = dφ`.
  have hψφ : SmoothForm.mpullback h hh (SmoothForm.ofFunction ψ) = SmoothForm.ofFunction φ := by
    ext1
    simp [TauCeti.mpullback_ofFunction, hφ]
  rw [SmoothAlmostComplexStructure.mpullback_covectorComplexStructure hh
      (isPseudoholomorphic_ofComplexManifold_iff.2 hhol),
    ← SmoothForm.mextDerivₗ_mpullback, hψφ]

omit [FiniteDimensional ℂ E] in
/-- **`ω_ψ` pulls back along holomorphic maps.** If `h : M → N` is a smooth holomorphic map of
complex manifolds and `φ = ψ ∘ h`, then `h^* ω_ψ = ω_φ`, where `ω_ψ = d(-dψ ∘ J)`. -/
theorem mpullback_mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h) (hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') h)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯} (hφ : ⇑φ = ψ ∘ h) :
    SmoothForm.mpullback h hh (mextDerivₗ 𝓘(ℝ, E') 1
        ((ofComplexManifold E' N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E') 0 (SmoothForm.ofFunction ψ)))) =
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) := by
  rw [← SmoothForm.mextDerivₗ_mpullback,
    mpullback_covectorComplexStructure_mextDerivₗ_ofFunction hh hhol hφ]

variable [FiniteDimensional ℂ E']

/-- **The Liouville field is natural under local biholomorphisms.** Let `h : M → N` be a smooth
map of complex manifolds that is holomorphic, and `φ = ψ ∘ h`. At a point `x` where `ψ` is
strictly plurisubharmonic at `h x` and the complex derivative of `h` is bijective, the
differential of `h` carries the Liouville field of `φ` at `x` to that of `ψ` at `h x`. There `φ`
is strictly plurisubharmonic too, by Tau Ceti's
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`. -/
theorem mfderiv_dCLiouvilleField_of_eq_comp (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h)
    (hhol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 2 h) {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯} (hφ : ⇑φ = ψ ∘ h) {x : M}
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E' ψ (h x))
    (hbij : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') h x)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x (dCLiouvilleField φ x) = dCLiouvilleField ψ (h x) := by
  have hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') h := hhol.mdifferentiable two_ne_zero
  -- `φ = ψ ∘ h` is strictly plurisubharmonic at `x`, so the flat map of `ω_φ` is invertible.
  have hφx : IsManifoldStrictlyPlurisubharmonicAt E φ x := by
    rw [hφ]
    exact hψ.comp (ψ.contMDiff.contMDiffAt.of_le (by simp)) hhol.contMDiffAt hbij.1
  -- The real derivative of `h` at `x` agrees with the complex one, so it is onto as well.
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x) := fun w' ↦
    (hbij.2 w').imp fun w hw ↦
      ((hd x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ w).trans hw
  -- It suffices that `ω_ψ(dh X, J (dh w)) = dψ(dh w)` for every `w`, `X` the field of `φ`.
  refine (dCLiouvilleField_eq_of_forall hψ fun w' ↦ ?_).symm
  obtain ⟨w, rfl⟩ := hsurj w'
  -- `J x v` is notation for `J.toEndomorphism x v`, by the coercion of Tau Ceti's structure.
  have hJ : (ofComplexManifold E' N).toEndomorphism (h x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x ((ofComplexManifold E M).toEndomorphism x w) :=
    ((hd x).mfderiv_ofComplexManifold_apply w).symm
  -- `h^* ω_ψ = ω_φ`, evaluated on `X` and `J w`.
  have hω := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℝ 2 ↦
      α.val x ![dCLiouvilleField φ x, (ofComplexManifold E M).toEndomorphism x w])
    (mpullback_mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction hh hd hφ)
  have hvec : (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x
      (![dCLiouvilleField φ x, (ofComplexManifold E M).toEndomorphism x w] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x (dCLiouvilleField φ x),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x ((ofComplexManifold E M).toEndomorphism x w)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  simp only [SmoothForm.mpullback_apply, hvec] at hω
  rw [hJ, hω, apply_dCLiouvilleField_toEndomorphism φ
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφx), hφ,
    mvfderiv_comp_apply x (ψ.contMDiff.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))]

end Naturality

end SymplecticGeometry

end

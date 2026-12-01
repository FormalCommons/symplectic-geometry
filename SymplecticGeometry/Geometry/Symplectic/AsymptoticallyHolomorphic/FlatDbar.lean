/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import SymplecticGeometry.Analysis.InnerProductSpace.RightInverse
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import SymplecticGeometry.Analysis.Calculus.FDeriv.Equiv
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The flat and model `∂̄` and `∂` on `StdSpace ι`

For a complex function `f` on the standard space `StdSpace ι = ℂⁿ`, the flat `∂̄`
`SymplecticGeometry.flatDbar f z` is the complex-antilinear part of `df_z` for the constant
structure `J₀ = stdComplexStructure ι` and multiplication by `i` on `ℂ`, that is
`SymplecticGeometry.flatDbarWith` for the constant field `J₀`. This file gives its API and
compares it with Tau Ceti's `∂̄` on functions and with Tau Ceti's Wirtinger derivatives. Its
`(1,0)` counterpart, the flat `∂` `SymplecticGeometry.flatDel`, is the complex-linear part of
`df_z` for the same structures, that is `SymplecticGeometry.flatDelWith` for the constant field
`J₀`; it gets the same API and is compared with Tau Ceti's `∂` on functions.

The last sections add the model `∂̄` and `∂`, `SymplecticGeometry.modelDbar` and
`SymplecticGeometry.modelDel`: the complex-antilinear and complex-linear parts for `J₀` of the
model connection `SymplecticGeometry.modelConnection`, which differ from the flat `∂̄` and `∂` by
the connection term.

## Main definitions

* `SymplecticGeometry.flatDbar`: the flat `∂̄`, `v ↦ ½ (df_z v + i df_z (J₀ v))`.
* `SymplecticGeometry.flatDel`: the flat `∂`, `v ↦ ½ (df_z v - i df_z (J₀ v))`; with the flat `∂̄`
  it adds up to `df_z` (`SymplecticGeometry.flatDel_add_flatDbar`).
* `SymplecticGeometry.modelDbar`: the model `∂̄` of a complex function on `StdSpace ι`, the
  complex-antilinear part for `J₀` of `v ↦ df_z v - (ω₀(z, v) / 2) • (i f(z))`:
  `SymplecticGeometry.modelDbarWith` for the constant structure `J₀`. Its smoothness,
  linearity and Leibniz rule come from those of `modelDbarWith`; it differs from the flat `∂̄`
  `SymplecticGeometry.flatDbar` by the connection term (`SymplecticGeometry.modelDbar_apply`).
* `SymplecticGeometry.modelDel`: the model `∂`, the complex-linear part for `J₀` of the model
  connection. With the model `∂̄` it adds up to the model connection
  (`SymplecticGeometry.modelDel_add_modelDbar`).

## Main results

* `SymplecticGeometry.dbarFunction_eq_flatDbar_comp`,
  `SymplecticGeometry.flatDbar_apply_eq_dbarFunction`: the flat `∂̄` is Tau Ceti's `∂̄` on
  functions, `TauCeti.SmoothAlmostComplexStructure.dbarFunction`, for the constant structure
  `J₀.constSmooth`; `SymplecticGeometry.flatDbar_eq_zero_iff`: it vanishes at `z` exactly when
  `df_z` is complex linear for `J₀`.
* `SymplecticGeometry.contDiffAt_flatDbar`, `SymplecticGeometry.contDiff_flatDbar`: the flat `∂̄`
  of a `C^(n + 1)` function is `C^n`.
* `SymplecticGeometry.flatDbar_add`, `SymplecticGeometry.flatDbar_neg`,
  `SymplecticGeometry.flatDbar_smul`, `SymplecticGeometry.flatDbar_mul`: it is additive, commutes
  with negation and complex scalars and satisfies the Leibniz rule;
  `SymplecticGeometry.flatDbar_const`: it vanishes on constant functions;
  `SymplecticGeometry.flatDbar_congr_of_eventuallyEq`: its value at `z` depends only on the germ
  of `f` at `z`, and `SymplecticGeometry.flatDbar_eventuallyEq` says the same of its germ;
  `SymplecticGeometry.flatDbar_complexToRealEuclideanCoord`: the flat `∂̄` of a complex coordinate
  vanishes, and `SymplecticGeometry.flatDbar_eq_zero_of_isComplexLinear`: so does that of any
  map that is complex linear for `J₀`, whose flat `∂` is the map itself
  (`SymplecticGeometry.flatDel_eq_of_isComplexLinear`).
* `SymplecticGeometry.delFunction_eq_flatDel_comp`,
  `SymplecticGeometry.flatDel_apply_eq_delFunction`: the flat `∂` is Tau Ceti's `∂` on functions,
  `TauCeti.SmoothAlmostComplexStructure.delFunction`, for `J₀.constSmooth`;
  `SymplecticGeometry.flatDel_eq_zero_iff`: it vanishes at `z` exactly when `df_z` is complex
  antilinear for `J₀`; `SymplecticGeometry.contDiffAt_flatDel`,
  `SymplecticGeometry.contDiff_flatDel`: the flat `∂` of a `C^(n + 1)` function is `C^n`;
  `SymplecticGeometry.flatDel_add`, `SymplecticGeometry.flatDel_neg`,
  `SymplecticGeometry.flatDel_smul`, `SymplecticGeometry.flatDel_mul`: it is additive, commutes
  with negation and complex scalars and satisfies the Leibniz rule;
  `SymplecticGeometry.flatDel_const`: it vanishes on constant functions;
  `SymplecticGeometry.flatDel_congr_of_eventuallyEq`: its value at `z` depends only on the germ
  of `f` at `z`, and `SymplecticGeometry.flatDel_eventuallyEq` says the same of its germ.
* `SymplecticGeometry.norm_flatDelWith_sub_flatDel_le`,
  `SymplecticGeometry.norm_flatDbarWith_sub_flatDbar_le`: for a field `J'` of structures, the `∂`
  and `∂̄` of `f` at `z` for `J'` are within `½ ‖df_z‖ ‖J' z - J₀‖` of the flat ones,
  whose norms are at most `‖df_z‖` (`SymplecticGeometry.norm_flatDel_le`,
  `SymplecticGeometry.norm_flatDbar_le`); so their norms are at most
  `‖df_z‖ (1 + ½ ‖J' z - J₀‖)`
  (`SymplecticGeometry.norm_flatDelWith_le`, `SymplecticGeometry.norm_flatDbarWith_le`).
* `SymplecticGeometry.conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`,
  `SymplecticGeometry.wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`: read through the
  real isometry `e = TauCeti.complexToRealEuclideanIsometry ι : ℂⁿ → StdSpace ι`, which carries
  multiplication by `i` to `J₀`, the flat `∂̄` and the flat `∂` of `f` are Tau Ceti's Wirtinger
  derivatives `TauCeti.conjWirtingerDeriv` and `TauCeti.wirtingerDeriv` of `f ∘ e`. Their norms
  agree
  (`SymplecticGeometry.norm_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry`,
  `SymplecticGeometry.norm_wirtingerDeriv_comp_complexToRealEuclideanIsometry`), and so do those
  of the derivatives of the two `∂̄` in a fixed direction
  (`SymplecticGeometry.norm_fderiv_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`).
  Their jet norms in a fixed direction `b` agree as well
  (`SymplecticGeometry.jetNormAt_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`),
  so that of `∂̄(f ∘ e)` is at most `‖b‖` times the jet norm of `flatDbar f`
  (`SymplecticGeometry.jetNormAt_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply_le`).
* `SymplecticGeometry.wirtingerDeriv_comp_complexToRealEuclideanIsometry_euclidean_apply`,
  `SymplecticGeometry.norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`: for
  a map `g : StdSpace ι → ℂ^κ`, coordinate `i` of `∂(g ∘ e)` is the flat `∂` of `g_i` read through
  `e`, and the norm of `∂(g ∘ e)(u)† y` is that of the covector `Σ_i conj (y_i) ∂g_i(e u)`.
  So a lower bound `ε ‖y‖` on these covectors gives a right inverse of norm at most `ε⁻¹` of the
  real-linear map `v ↦ (∂g_i(z) v)_i`
  (`SymplecticGeometry.exists_comp_pi_flatDel_eq_id_and_norm_le`), by the adjoint
  criterion `ContinuousLinearMap.exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint`.
* `SymplecticGeometry.contDiffAt_modelDbar`: the model `∂̄` of a `C^(n + 1)` function is `C^n`;
  `SymplecticGeometry.modelDbar_add`, `SymplecticGeometry.modelDbar_neg`,
  `SymplecticGeometry.modelDbar_smul`: it is additive and commutes with negation and complex
  scalars; `SymplecticGeometry.modelDbar_congr_of_eventuallyEq`: its value at `z` depends only on
  the germ of `f` at `z`; `SymplecticGeometry.norm_modelDbar_le`: its norm is at most that of
  the model connection, and `SymplecticGeometry.norm_modelDbar_le_jetNormAt` that at the origin it
  is at most the jet norm of `f`.
* `SymplecticGeometry.modelDbar_mul`, `SymplecticGeometry.modelDbar_coord_mul`: the Leibniz rule
  for the model `∂̄`, and its form for a product with a complex coordinate;
  `SymplecticGeometry.modelDel_mul`: the Leibniz rule for the model `∂`;
  `SymplecticGeometry.modelDel_add`, `SymplecticGeometry.modelDel_neg`,
  `SymplecticGeometry.modelDel_smul`: it is additive and commutes with negation and complex
  scalars; `SymplecticGeometry.norm_modelDel_le`: its norm is at most that of the model
  connection, and `SymplecticGeometry.norm_modelDel_le_jetNormAt` at the origin that of the jet
  norm of `f`; `SymplecticGeometry.modelDel_congr_of_eventuallyEq`: its value at `z` depends only
  on the germ of `f` at `z`, and `SymplecticGeometry.modelDel_eventuallyEq` says the same of its
  germ.

## Implementation notes

The flat `∂̄` is defined on `StdSpace ι` itself rather than as Tau Ceti's `dbarFunction`, whose
values are forms on the tangent spaces `TangentSpace 𝓘(ℝ, StdSpace ι) z`, a family of types
depending on `z`, so that its jets can be taken with `jetNormAt`. The two agree by
`dbarFunction_eq_flatDbar_comp`, and the vanishing criterion of the flat `∂̄` is read off from Tau
Ceti's `dbarFunction_eq_zero_iff`. Its additivity, the commutation with negation and scalars, the
Leibniz rule and the dependence on germs are the constant-`J₀` cases of the lemmas
`flatDbarWith_add`, `flatDbarWith_neg`, `flatDbarWith_smul`, `flatDbarWith_mul`,
`flatDbarWith_congr_of_eventuallyEq` and `flatDbarWith_eventuallyEq` for a field of structures.
In the same way the flat `∂` agrees with Tau Ceti's `delFunction` by
`delFunction_eq_flatDel_comp`, and its API is the constant-`J₀` case of that of `flatDelWith`.
Tau Ceti has no vanishing criterion for `delFunction`, so that of the flat `∂` comes from
`isComplexAntilinear_iff_complexLinearPart_eq_zero` through `toLinearMap_flatDel`.

The model `∂̄` is `modelDbarWith` for the constant field `J₀`, and its API is the constant-`J₀`
case of that of `modelDbarWith`. The model `∂` is
`TauCeti.complexLinearPartContinuousLinearMap` applied to the model connection, and its
linearity and Leibniz rule come from those of `modelConnection` and of
`TauCeti.complexLinearPartContinuousLinearMap`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
-/

public section

open TauCeti
open scoped Topology

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- The **flat `∂̄`** of a complex function `f` on `StdSpace ι` at `z`: the flat `∂̄`
`SymplecticGeometry.flatDbarWith` for the constant structure `J₀ = stdComplexStructure ι`, that
is the complex-antilinear part of `df_z` for `J₀` and multiplication by `i` on `ℂ`,
`v ↦ ½ (df_z v + i df_z (J₀ v))`. -/
noncomputable def flatDbar (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  flatDbarWith (fun _ ↦ stdComplexStructureCLM ι) f z

theorem flatDbar_def (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbar f z =
      flatDbarWith (fun _ ↦ stdComplexStructureCLM ι)
        f z :=
  (rfl)

/-- The flat `∂̄` of `f` at `z` is the operator `TauCeti.complexAntilinearPartContinuousLinearMap`
for `J₀` and multiplication by `i`, applied to `df_z`. -/
theorem flatDbar_eq (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbar f z = complexAntilinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z) := by
  rw [flatDbar_def, flatDbarWith_def]

/-- The flat `∂̄` of `f` at `z` has operator norm at most that of `df_z`, since `J₀` and
multiplication by `i` preserve norms. -/
theorem norm_flatDbar_le (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [flatDbar_eq]
  exact norm_complexAntilinearPartContinuousLinearMap_le
    (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp) _

theorem flatDbar_apply (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    flatDbar f z v =
      (2⁻¹ : ℝ) • (fderiv ℝ f z v + Complex.I * fderiv ℝ f z (stdComplexStructure ι v)) := by
  rw [flatDbar_def, flatDbarWith_apply, stdComplexStructureCLM_apply]

/-- The flat `∂̄` of `f` is `C^n` at a point where `f` is `C^(n + 1)`. -/
theorem contDiffAt_flatDbar {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hf : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (flatDbar f) z := by
  rw [show flatDbar f = _ from funext (flatDbar_def f)]
  exact contDiffAt_flatDbarWith contDiffAt_const hf

/-- The flat `∂̄` of a `C^(n + 1)` function is `C^n`. -/
theorem contDiff_flatDbar {n : ℕ∞} {f : StdSpace ι → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (flatDbar f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_flatDbar hf.contDiffAt

/-- The **flat `∂̄` is Tau Ceti's `∂̄` on functions**: for the constant smooth almost complex
structure `J₀` on `StdSpace ι`, `TauCeti.SmoothAlmostComplexStructure.dbarFunction f z` is the flat
`∂̄` of `f` at `z`, read on the tangent space at `z` through `NormedSpace.fromTangentSpace z`. -/
theorem dbarFunction_eq_flatDbar_comp (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (stdComplexStructure ι).constSmooth.dbarFunction f z =
      flatDbar f z ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) z : _ →L[ℝ] StdSpace ι) := by
  ext v
  simp [SmoothAlmostComplexStructure.dbarFunction_apply, mvfderiv_eq_fderiv, flatDbar_apply]

/-- The flat `∂̄` of `f` at `z`, applied to `v`, is Tau Ceti's `∂̄` on functions for the constant
structure `J₀`, applied to `v` read as a tangent vector at `z`. -/
theorem flatDbar_apply_eq_dbarFunction (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    flatDbar f z v = (stdComplexStructure ι).constSmooth.dbarFunction f z
      ((NormedSpace.fromTangentSpace z).symm v) := by
  rw [dbarFunction_eq_flatDbar_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- The flat `∂̄` of `f` vanishes at `z` exactly when `df_z` is complex linear for `J₀`:
`df_z (J₀ v) = i df_z v` for all `v`. -/
theorem flatDbar_eq_zero_iff (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbar f z = 0 ↔
      ∀ v, fderiv ℝ f z (stdComplexStructure ι v) = Complex.I * fderiv ℝ f z v := by
  have h := (stdComplexStructure ι).constSmooth.dbarFunction_eq_zero_iff f z
  simp only [mvfderiv_eq_fderiv, smul_eq_mul, ContinuousLinearMap.comp_apply,
    dbarFunction_eq_flatDbar_comp, ContinuousLinearMap.ext_iff] at h
  rw [ContinuousLinearMap.ext_iff]
  refine h.trans (forall_congr' fun v ↦ ?_)
  -- `v` lies in the type synonym `TangentSpace _ z`, so the lemmas take it explicitly.
  simp only [ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
    AlmostComplexStructure.constSmooth_apply _ z v,
    NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z ((stdComplexStructure ι).toLinearMap v)]

/-- The flat `∂̄` is additive on functions differentiable at `z`. -/
theorem flatDbar_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : flatDbar (f + g) z = flatDbar f z + flatDbar g z := by
  simp only [flatDbar_def, flatDbarWith_add hf hg]

@[simp]
theorem flatDbar_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) : flatDbar (-f) z = -flatDbar f z := by
  simp only [flatDbar_def, flatDbarWith_neg]

/-- The flat `∂̄` commutes with complex scalars. -/
@[simp]
theorem flatDbar_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbar (c • f) z = c • flatDbar f z := by
  simp only [flatDbar_def, flatDbarWith_smul]

@[simp]
theorem flatDbar_zero (z : StdSpace ι) : flatDbar (0 : StdSpace ι → ℂ) z = 0 := by
  simp only [flatDbar_def, flatDbarWith_zero]

/-- The flat `∂̄` of a constant function vanishes. -/
@[simp]
theorem flatDbar_const (c : ℂ) (z : StdSpace ι) : flatDbar (fun _ ↦ c) z = 0 := by
  simp only [flatDbar_def, flatDbarWith_const]

/-- The **Leibniz rule** for the flat `∂̄`: for `f` and `g` differentiable at `z`, the flat `∂̄`
of `f * g` at `z` is `f z` times the flat `∂̄` of `g` plus `g z` times the flat `∂̄` of `f`. -/
theorem flatDbar_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDbar (fun y ↦ f y * g y) z = f z • flatDbar g z + g z • flatDbar f z := by
  simp only [flatDbar_def, flatDbarWith_mul hf hg]

/-- The flat `∂̄` at `z` depends only on the germ of `f` at `z`. -/
theorem flatDbar_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDbar f z = flatDbar g z := by
  simp only [flatDbar_def, flatDbarWith_congr_of_eventuallyEq h]

/-- If `f` and `g` agree near `z`, then so do their flat `∂̄`. -/
theorem flatDbar_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι} (h : f =ᶠ[𝓝 z] g) :
    flatDbar f =ᶠ[𝓝 z] flatDbar g :=
  (flatDbarWith_eventuallyEq h).mono fun w hw ↦ by rw [flatDbar_def, flatDbar_def]; exact hw

/-- The flat `∂̄` of the complex coordinate `z_j` vanishes: it is complex linear for `J₀`. -/
@[simp]
theorem flatDbar_complexToRealEuclideanCoord (j : ι) :
    flatDbar (complexToRealEuclideanCoord ι j) = 0 := by
  ext z : 1
  have h := isComplexLinear_complexToRealEuclideanCoord (ι := ι) j
  rw [← coe_stdComplexStructureCLM] at h
  rw [flatDbar_eq, (complexToRealEuclideanCoord ι j).fderiv,
    h.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq_zero, Pi.zero_apply]

/-- The flat `∂̄` of a real-linear map `ℓ` that is complex linear for `J₀` and multiplication by
`i` vanishes everywhere. -/
theorem flatDbar_eq_zero_of_isComplexLinear {ℓ : StdSpace ι →L[ℝ] ℂ}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ))
    (z : StdSpace ι) : flatDbar ℓ z = 0 := by
  rw [flatDbar_eq_zero_iff, ContinuousLinearMap.fderiv]
  intro v
  simpa [AlmostComplexStructure.ofComplexModule_apply] using hℓ.apply v

/-! ### The flat `∂` -/

/-- The **flat `∂`** of a complex function `f` on `StdSpace ι` at `z`: the flat `∂`
`SymplecticGeometry.flatDelWith` for the constant structure `J₀ = stdComplexStructure ι`, that
is the complex-linear part of `df_z` for `J₀` and multiplication by `i` on `ℂ`,
`v ↦ ½ (df_z v - i df_z (J₀ v))`. It is the `(1,0)` counterpart of the flat `∂̄`
`SymplecticGeometry.flatDbar`. -/
noncomputable def flatDel (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  flatDelWith (fun _ ↦ stdComplexStructureCLM ι) f z

theorem flatDel_def (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDel f z =
      flatDelWith (fun _ ↦ stdComplexStructureCLM ι)
        f z :=
  (rfl)

/-- The flat `∂` of `f` at `z` is the operator `TauCeti.complexLinearPartContinuousLinearMap`
for `J₀` and multiplication by `i`, applied to `df_z`. -/
theorem flatDel_eq (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDel f z = complexLinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z) := by
  rw [flatDel_def, flatDelWith_def]

/-- The flat `∂` of `f` at `z` has operator norm at most that of `df_z`, since `J₀` and
multiplication by `i` preserve norms. -/
theorem norm_flatDel_le (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDel f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [flatDel_eq]
  exact norm_complexLinearPartContinuousLinearMap_le
    (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp) _

/-- As a real-linear map, the flat `∂` of `f` at `z` is Tau Ceti's complex-linear part
`TauCeti.complexLinearPart` of `df_z`, for `J₀` and multiplication by `i`. -/
theorem toLinearMap_flatDel (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (flatDel f z : StdSpace ι →ₗ[ℝ] ℂ) =
      complexLinearPart (stdComplexStructure ι).toLinearMap
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (fderiv ℝ f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [flatDel_eq, toLinearMap_complexLinearPartContinuousLinearMap_smulIEquiv_apply,
    coe_stdComplexStructureCLM]

/-- The flat `∂` of `f` at `z` is complex linear for `J₀` and multiplication by `i` on `ℂ`. -/
theorem isComplexLinear_flatDel (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (flatDel f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [flatDel_def, ← coe_stdComplexStructureCLM]
  exact isComplexLinear_flatDelWith (J := fun _ ↦ stdComplexStructureCLM ι)
    stdComplexStructureCLM_comp_self f

/-- The coordinates `stdFrameCoords ι ℂ` of the flat `∂` of `f` at `z` have its operator norm,
since the flat `∂` is complex linear for `J₀`. -/
theorem norm_stdFrameCoords_flatDel [DecidableEq ι] (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖stdFrameCoords ι ℂ (flatDel f z)‖ = ‖flatDel f z‖ :=
  norm_stdFrameCoords_of_isComplexLinear (isComplexLinear_flatDel f z)

theorem flatDel_apply (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    flatDel f z v =
      (2⁻¹ : ℝ) • (fderiv ℝ f z v - Complex.I * fderiv ℝ f z (stdComplexStructure ι v)) := by
  rw [flatDel_def, flatDelWith_apply, stdComplexStructureCLM_apply]

/-- The flat `∂` of `f` is `C^n` at a point where `f` is `C^(n + 1)`. -/
theorem contDiffAt_flatDel {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hf : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (flatDel f) z := by
  rw [show flatDel f = _ from funext (flatDel_def f)]
  exact contDiffAt_flatDelWith contDiffAt_const hf

/-- The flat `∂` of a `C^(n + 1)` function is `C^n`. -/
theorem contDiff_flatDel {n : ℕ∞} {f : StdSpace ι → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (flatDel f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_flatDel hf.contDiffAt

/-- The flat `∂` of `f` vanishes at `z` exactly when `df_z` is complex antilinear for `J₀`:
`df_z (J₀ v) = -(i df_z v)` for all `v`. -/
theorem flatDel_eq_zero_iff (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDel f z = 0 ↔
      ∀ v, fderiv ℝ f z (stdComplexStructure ι v) = -(Complex.I * fderiv ℝ f z v) := by
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero, toLinearMap_flatDel,
    ← isComplexAntilinear_iff_complexLinearPart_eq_zero
      (AlmostComplexStructure.ofComplexModule ℂ).square_neg,
    isComplexAntilinear_iff, LinearMap.ext_iff]
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- The differential of `f` at `z` is the sum of its flat `∂` and its flat `∂̄`. -/
theorem flatDel_add_flatDbar (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDel f z + flatDbar f z = fderiv ℝ f z := by
  rw [flatDel_def, flatDbar_def, flatDelWith_add_flatDbarWith]

/-- The flat `∂` of a real-linear map `ℓ` that is complex linear for `J₀` and multiplication by
`i` is `ℓ` at every point. -/
theorem flatDel_eq_of_isComplexLinear {ℓ : StdSpace ι →L[ℝ] ℂ}
    (hℓ : IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ))
    (z : StdSpace ι) : flatDel ℓ z = ℓ := by
  have h := flatDel_add_flatDbar ℓ z
  rwa [flatDbar_eq_zero_of_isComplexLinear hℓ, add_zero, ContinuousLinearMap.fderiv] at h

/-- For a field `J'` of endomorphisms of `StdSpace ι`, the `∂` of `f` at `z` for `J'` is within
`½ ‖df_z‖ ‖J' z - J₀‖` of the flat `∂` of `f` at `z`. -/
theorem norm_flatDelWith_sub_flatDel_le (J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDelWith J' f z - flatDel f z‖ ≤
      2⁻¹ * (‖fderiv ℝ f z‖ * ‖J' z - stdComplexStructureCLM ι‖) := by
  have h := norm_complexLinearPartContinuousLinearMap_sub_le (J' z) (stdComplexStructureCLM ι)
    (J' := (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)) (by simp) (fderiv ℝ f z)
  rwa [← flatDelWith_def J', ← flatDel_eq] at h

/-- For a field `J'` of endomorphisms of `StdSpace ι`, the `∂̄` of `f` at `z` for `J'` is within
`½ ‖df_z‖ ‖J' z - J₀‖` of the flat `∂̄` of `f` at `z`. -/
theorem norm_flatDbarWith_sub_flatDbar_le (J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDbarWith J' f z - flatDbar f z‖ ≤
      2⁻¹ * (‖fderiv ℝ f z‖ * ‖J' z - stdComplexStructureCLM ι‖) := by
  have h : flatDbarWith J' f z - flatDbar f z = -(flatDelWith J' f z - flatDel f z) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, flatDelWith_add_flatDbarWith,
      flatDel_add_flatDbar]
  rw [h, norm_neg]
  exact norm_flatDelWith_sub_flatDel_le J' f z

/-- For a field `J'` of endomorphisms of `StdSpace ι`, the `∂` of `f` at `z` for `J'` has norm at
most `‖df_z‖ (1 + ½ ‖J' z - J₀‖)`. -/
theorem norm_flatDelWith_le (J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDelWith J' f z‖ ≤ ‖fderiv ℝ f z‖ * (1 + 2⁻¹ * ‖J' z - stdComplexStructureCLM ι‖) := by
  linarith [norm_flatDel_le f z,norm_le_norm_add_norm_sub' (flatDelWith J' f z) (flatDel f z),
    norm_flatDelWith_sub_flatDel_le J' f z]

/-- For a field `J'` of endomorphisms of `StdSpace ι`, the `∂̄` of `f` at `z` for `J'` has norm at
most `‖df_z‖ (1 + ½ ‖J' z - J₀‖)`. -/
theorem norm_flatDbarWith_le (J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖flatDbarWith J' f z‖ ≤ ‖fderiv ℝ f z‖ * (1 + 2⁻¹ * ‖J' z - stdComplexStructureCLM ι‖) := by
  linarith [norm_flatDbar_le f z,norm_le_norm_add_norm_sub' (flatDbarWith J' f z) (flatDbar f z),
    norm_flatDbarWith_sub_flatDbar_le J' f z]

/-- The flat `∂` commutes with complex scalars. -/
@[simp]
theorem flatDel_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDel (c • f) z = c • flatDel f z := by
  simp only [flatDel_def, flatDelWith_smul]

/-- The **flat `∂` is Tau Ceti's `∂` on functions**: for the constant smooth almost complex
structure `J₀` on `StdSpace ι`, `TauCeti.SmoothAlmostComplexStructure.delFunction f z` is the flat
`∂` of `f` at `z`, read on the tangent space at `z` through `NormedSpace.fromTangentSpace z`. -/
theorem delFunction_eq_flatDel_comp (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (stdComplexStructure ι).constSmooth.delFunction f z =
      flatDel f z ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) z : _ →L[ℝ] StdSpace ι) := by
  ext v
  simp [SmoothAlmostComplexStructure.delFunction_apply, mvfderiv_eq_fderiv, flatDel_apply]

/-- The flat `∂` of `f` at `z`, applied to `v`, is Tau Ceti's `∂` on functions for the constant
structure `J₀`, applied to `v` read as a tangent vector at `z`. -/
theorem flatDel_apply_eq_delFunction (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    flatDel f z v = (stdComplexStructure ι).constSmooth.delFunction f z
      ((NormedSpace.fromTangentSpace z).symm v) := by
  rw [delFunction_eq_flatDel_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- The flat `∂` is additive on functions differentiable at `z`. -/
theorem flatDel_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : flatDel (f + g) z = flatDel f z + flatDel g z := by
  simp only [flatDel_def, flatDelWith_add hf hg]

@[simp]
theorem flatDel_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) : flatDel (-f) z = -flatDel f z := by
  simp only [flatDel_def, flatDelWith_neg]

@[simp]
theorem flatDel_zero (z : StdSpace ι) : flatDel (0 : StdSpace ι → ℂ) z = 0 := by
  simp only [flatDel_def, flatDelWith_zero]

/-- The flat `∂` of a constant function vanishes. -/
@[simp]
theorem flatDel_const (c : ℂ) (z : StdSpace ι) : flatDel (fun _ ↦ c) z = 0 := by
  simp only [flatDel_def, flatDelWith_const]

/-- The **Leibniz rule** for the flat `∂`: for `f` and `g` differentiable at `z`, the flat `∂`
of `f * g` at `z` is `f z` times the flat `∂` of `g` plus `g z` times the flat `∂` of `f`. -/
theorem flatDel_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDel (fun y ↦ f y * g y) z = f z • flatDel g z + g z • flatDel f z := by
  simp only [flatDel_def, flatDelWith_mul hf hg]

/-- The flat `∂` at `z` depends only on the germ of `f` at `z`. -/
theorem flatDel_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDel f z = flatDel g z := by
  simp only [flatDel_def, flatDelWith_congr_of_eventuallyEq h]

/-- If `f` and `g` agree near `z`, then so do their flat `∂`. -/
theorem flatDel_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι} (h : f =ᶠ[𝓝 z] g) :
    flatDel f =ᶠ[𝓝 z] flatDel g :=
  (flatDelWith_eventuallyEq h).mono fun w hw ↦ by rw [flatDel_def, flatDel_def]; exact hw

/-! ### The flat operators against the Wirtinger derivatives

Read through the real isometry `e = complexToRealEuclideanIsometry ι` from `ℂⁿ` to
`StdSpace ι`, which carries multiplication by `i` to `J₀`, a function `f` on `StdSpace ι` becomes
the function `f ∘ e` on `EuclideanSpace ℂ ι`, and its flat `∂̄` and flat `∂` become
Tau Ceti's Wirtinger derivatives of `f ∘ e`, with the same norms. -/

section Wirtinger

/-- **The flat `∂̄` is the conjugate Wirtinger derivative**: for the isometry
`e = complexToRealEuclideanIsometry ι`, the conjugate Wirtinger derivative of `f ∘ e` at `u`,
applied to `v`, is the flat `∂̄` of `f` at `e u`, applied to `e v`. -/
theorem conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply (f : StdSpace ι → ℂ)
    (u v : EuclideanSpace ℂ ι) :
    conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u v =
      flatDbar f (complexToRealEuclideanIsometry ι u) (complexToRealEuclideanIsometry ι v) := by
  rw [conjWirtingerDeriv_apply, flatDbar_apply, LinearIsometryEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    stdComplexStructure_complexToRealEuclideanIsometry]
  simp [Complex.real_smul, mul_add]

/-- For the isometry `e = complexToRealEuclideanIsometry ι`, the conjugate Wirtinger derivative
of `f ∘ e` at `u` has the norm of the flat `∂̄` of `f` at `e u`. -/
theorem norm_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry (f : StdSpace ι → ℂ)
    (u : EuclideanSpace ℂ ι) :
    ‖conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u‖ =
      ‖flatDbar f (complexToRealEuclideanIsometry ι u)‖ := by
  have h : ContinuousLinearMap.restrictScalarsₛₗLI
      (conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u) =
      flatDbar f (complexToRealEuclideanIsometry ι u) ∘L
        ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv :
          EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) := by
    ext v
    simp [ContinuousLinearMap.restrictScalarsₛₗLI_apply,
      conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply]
  rw [← ContinuousLinearMap.restrictScalarsₛₗLI.norm_map, h]
  exact (flatDbar f _).opNorm_comp_linearIsometryEquiv _

/-- For the isometry `e = complexToRealEuclideanIsometry ι` and a direction `b`, the derivative
at `u` of `y ↦ ∂̄(f ∘ e)(y) b`, the conjugate Wirtinger derivative, has the norm of the
derivative at `e u` of `z ↦ flatDbar f z (e b)`. -/
theorem norm_fderiv_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply
    (f : StdSpace ι → ℂ) (u b : EuclideanSpace ℂ ι) :
    ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) y b) u‖ =
      ‖fderiv ℝ (fun z ↦ flatDbar f z (complexToRealEuclideanIsometry ι b))
        (complexToRealEuclideanIsometry ι u)‖ := by
  simp_rw [conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply]
  simpa only [norm_iteratedFDeriv_one, Function.comp_def] using
    (complexToRealEuclideanIsometry ι).norm_iteratedFDeriv_comp_right
      (fun z ↦ flatDbar f z (complexToRealEuclideanIsometry ι b)) u 1

/-- For the isometry `e = complexToRealEuclideanIsometry ι` and a direction `b`, the `r`-jet norm
at `u` of `y ↦ ∂̄(f ∘ e)(y) b`, the conjugate Wirtinger derivative, is the `r`-jet norm at `e u`
of `z ↦ flatDbar f z (e b)`. -/
theorem jetNormAt_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply (r : ℕ)
    (f : StdSpace ι → ℂ) (u b : EuclideanSpace ℂ ι) :
    jetNormAt ℝ r (fun y ↦ conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) y b) u =
      jetNormAt ℝ r (fun z ↦ flatDbar f z (complexToRealEuclideanIsometry ι b))
        (complexToRealEuclideanIsometry ι u) := by
  simp_rw [conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply]
  exact jetNormAt_comp_linearIsometryEquiv (complexToRealEuclideanIsometry ι) r
    (fun z ↦ flatDbar f z (complexToRealEuclideanIsometry ι b)) u

/-- For the isometry `e = complexToRealEuclideanIsometry ι`, a direction `b` and `f` that is
`C^(r + 1)` at `e u`, the `r`-jet norm at `u` of `y ↦ ∂̄(f ∘ e)(y) b`, the conjugate Wirtinger
derivative, is at most `‖b‖` times the `r`-jet norm of the flat `∂̄` of `f` at `e u`. -/
theorem jetNormAt_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply_le {r : ℕ}
    {f : StdSpace ι → ℂ} {u : EuclideanSpace ℂ ι}
    (hf : ContDiffAt ℝ (r + 1 : ℕ) f (complexToRealEuclideanIsometry ι u))
    (b : EuclideanSpace ℂ ι) :
    jetNormAt ℝ r (fun y ↦ conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) y b) u ≤
      ‖b‖ * jetNormAt ℝ r (flatDbar f) (complexToRealEuclideanIsometry ι u) := by
  rw [jetNormAt_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply,
    ← (complexToRealEuclideanIsometry ι).norm_map b]
  exact jetNormAt_clm_apply_const_le (contDiffAt_flatDbar (n := r) (by exact_mod_cast hf)) _

/-- **The flat `∂` is the Wirtinger derivative**: for the isometry
`e = complexToRealEuclideanIsometry ι`, the Wirtinger derivative of `f ∘ e` at `u`, applied to
`v`, is the flat `∂` of `f` at `e u`, applied to `e v`. -/
theorem wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply (f : StdSpace ι → ℂ)
    (u v : EuclideanSpace ℂ ι) :
    wirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u v =
      flatDel f (complexToRealEuclideanIsometry ι u) (complexToRealEuclideanIsometry ι v) := by
  rw [wirtingerDeriv_apply, flatDel_apply, LinearIsometryEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    stdComplexStructure_complexToRealEuclideanIsometry]
  simp [Complex.real_smul, mul_sub]

/-- For the isometry `e = complexToRealEuclideanIsometry ι`, the Wirtinger derivative of `f ∘ e`
at `u` has the norm of the flat `∂` of `f` at `e u`. -/
theorem norm_wirtingerDeriv_comp_complexToRealEuclideanIsometry (f : StdSpace ι → ℂ)
    (u : EuclideanSpace ℂ ι) :
    ‖wirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u‖ =
      ‖flatDel f (complexToRealEuclideanIsometry ι u)‖ := by
  have h : (wirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u).restrictScalars ℝ =
      flatDel f (complexToRealEuclideanIsometry ι u) ∘L
        ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv :
          EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) := by
    ext v
    simp [wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply]
  rw [← (wirtingerDeriv _ u).norm_restrictScalars (𝕜' := ℝ), h]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

/-- For the isometry `e = complexToRealEuclideanIsometry ι` and a map `g : StdSpace ι → ℂ^κ`
differentiable at `e u`, coordinate `i` of the Wirtinger derivative of `g ∘ e` at `u`, applied to
`v`, is the flat `∂` of the component `g_i = fun x ↦ g x i` at `e u`, applied to `e v`. -/
theorem wirtingerDeriv_comp_complexToRealEuclideanIsometry_euclidean_apply {κ : Type*}
    [Fintype κ] {g : StdSpace ι → EuclideanSpace ℂ κ} {u : EuclideanSpace ℂ ι}
    (hg : DifferentiableAt ℝ g (complexToRealEuclideanIsometry ι u)) (v : EuclideanSpace ℂ ι)
    (i : κ) :
    wirtingerDeriv (g ∘ complexToRealEuclideanIsometry ι) u v i =
      flatDel (fun x ↦ g x i) (complexToRealEuclideanIsometry ι u)
        (complexToRealEuclideanIsometry ι v) := by
  rw [wirtingerDeriv_euclidean_apply
    (hg.comp u (complexToRealEuclideanIsometry ι).differentiableAt)]
  exact wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply (fun x ↦ g x i) u v

/-- For the isometry `e = complexToRealEuclideanIsometry ι` and a map `g : StdSpace ι → ℂ^κ`
differentiable at `e u`, the adjoint of the Wirtinger derivative of `g ∘ e` at `u`, applied to `y`,
has the norm of the covector `Σ_i conj (y_i) ∂g_i(e u)` on `StdSpace ι`, for the flat `∂` of the
components `g_i`. -/
theorem norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply {κ : Type*}
    [Fintype κ] {g : StdSpace ι → EuclideanSpace ℂ κ} {u : EuclideanSpace ℂ ι}
    (hg : DifferentiableAt ℝ g (complexToRealEuclideanIsometry ι u)) (y : EuclideanSpace ℂ κ) :
    ‖ContinuousLinearMap.adjoint (wirtingerDeriv (g ∘ complexToRealEuclideanIsometry ι) u) y‖ =
      ‖∑ i, starRingEnd ℂ (y i) •
        flatDel (fun x ↦ g x i) (complexToRealEuclideanIsometry ι u)‖ := by
  set e := complexToRealEuclideanIsometry ι
  set T := wirtingerDeriv (g ∘ e) u
  have hT (i : κ) (v : EuclideanSpace ℂ ι) : T v i = flatDel (fun x ↦ g x i) (e u) (e v) :=
    wirtingerDeriv_comp_complexToRealEuclideanIsometry_euclidean_apply hg v i
  have hS : ((innerSL ℂ y).comp T).restrictScalars ℝ =
      (∑ i, starRingEnd ℂ (y i) • flatDel (fun x ↦ g x i) (e u)) ∘L
        (e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) := by
    ext1 v
    simp [PiLp.inner_apply, hT, mul_comm]
  rw [← innerSL_apply_norm ℂ, ← ContinuousLinearMap.innerSL_apply_comp,
    ← ((innerSL ℂ y).comp T).norm_restrictScalars (𝕜' := ℝ), hS]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

/-- **A lower bound on the covectors of the flat `∂` gives a bounded right inverse.** Let
`g : StdSpace ι → ℂ^κ` be differentiable at `z` and `ε > 0`. If the covectors
`Σ_i conj (y_i) ∂g_i(z)` on `StdSpace ι`, for the flat `∂` of the components `g_i`, have norm at
least `ε ‖y‖` for every `y`, then the real-linear map `v ↦ (∂g_i(z) v)_i` to `ℂ^κ` has a right
inverse of norm at most `ε⁻¹`. -/
theorem exists_comp_pi_flatDel_eq_id_and_norm_le {κ : Type*} [Fintype κ]
    {g : StdSpace ι → EuclideanSpace ℂ κ} {z : StdSpace ι} (hg : DifferentiableAt ℝ g z)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y : EuclideanSpace ℂ κ, ε * ‖y‖ ≤ ‖∑ i, starRingEnd ℂ (y i) • flatDel (g · i) z‖) :
    ∃ r : EuclideanSpace ℂ κ →L[ℝ] StdSpace ι,
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℂ).symm : (κ → ℂ) →L[ℝ] _) ∘L
        ContinuousLinearMap.pi fun i ↦ flatDel (g · i) z) ∘L r =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℂ κ) ∧ ‖r‖ ≤ ε⁻¹ := by
  set e := complexToRealEuclideanIsometry ι
  set u := e.symm z
  have heu : e u = z := e.apply_symm_apply z
  have hgu : DifferentiableAt ℝ g (e u) := heu ▸ hg
  set A := wirtingerDeriv (g ∘ e) u
  obtain ⟨r₀, hr₀, hr₀ε⟩ :=
    ContinuousLinearMap.exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint A hε
      fun y ↦ by
        rw [norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply hgu, heu]
        exact h y
  refine ⟨(e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) ∘L
    r₀.restrictScalars ℝ, ?_, ?_⟩
  · ext1 w
    refine PiLp.ext fun i ↦ ?_
    have hA := wirtingerDeriv_comp_complexToRealEuclideanIsometry_euclidean_apply hgu (r₀ w) i
    rw [← ContinuousLinearMap.comp_apply, hr₀, ContinuousLinearMap.id_apply, heu] at hA
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      ContinuousLinearMap.pi_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.id_apply, PiLp.toLp_apply]
    exact hA.symm
  · calc _ ≤ ‖(e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι)‖ *
          ‖r₀.restrictScalars ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ε⁻¹ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
          · rwa [ContinuousLinearMap.norm_restrictScalars]
      _ = ε⁻¹ := one_mul _

end Wirtinger

/-! ### The model `∂̄` -/

/-- The **model `∂̄`** of a complex function `f` on `StdSpace ι` at `z`: the model `∂̄`
`SymplecticGeometry.modelDbarWith` for the constant structure `J₀ = stdComplexStructure ι`, that
is Tau Ceti's complex-antilinear part `TauCeti.complexAntilinearPart`, for `J₀` and
multiplication by `i` on `ℂ`, of the model connection `SymplecticGeometry.modelConnection f z`,
`v ↦ df_z v - (ω₀(z, v) / 2) • (i f(z))`, with `ω₀ = stdForm ι`. The `∂̄` reading
`RescaledUnitaryCharts.dbarReading` is `SymplecticGeometry.modelDbarWith` for the structure of
the chart instead. -/
noncomputable def modelDbar (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  modelDbarWith (fun _ ↦ stdComplexStructureCLM ι) f z

theorem modelDbar_def (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbar f z =
      modelDbarWith (fun _ ↦ stdComplexStructureCLM ι)
        f z :=
  (rfl)

/-- The model `∂̄` of `f` at `z`, applied to `v`, is the flat `∂̄` of `f` at `z`, applied to `v`,
plus `¼ (⟪z, v⟫ - i ω₀(z, v)) f(z)`. -/
theorem modelDbar_apply (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelDbar f z v =
      flatDbar f z v +
        (4⁻¹ : ℝ) • ((inner ℝ z v : ℝ) - Complex.I * (stdForm ι z v : ℝ)) * f z := by
  rw [modelDbar_def, modelDbarWith_apply, flatDbar_apply, modelConnection_apply,
    modelConnection_apply, stdComplexStructureCLM_apply]
  simp only [stdForm_apply_stdComplexStructure,
    Complex.real_smul]
  push_cast
  linear_combination (-(4⁻¹ : ℂ) * f z * (inner ℝ z v : ℂ)) * Complex.I_sq

/-- The model `∂̄` is additive on functions differentiable at `z`. -/
theorem modelDbar_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : modelDbar (f + g) z = modelDbar f z + modelDbar g z := by
  simp only [modelDbar_def, modelDbarWith_add hf hg]

@[simp]
theorem modelDbar_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbar (-f) z = -modelDbar f z := by
  simp only [modelDbar_def, modelDbarWith_neg]

/-- The model `∂̄` commutes with complex scalars. -/
@[simp]
theorem modelDbar_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbar (c • f) z = c • modelDbar f z := by
  simp only [modelDbar_def, modelDbarWith_smul]

@[simp]
theorem modelDbar_zero (z : StdSpace ι) : modelDbar (0 : StdSpace ι → ℂ) z = 0 := by
  simp only [modelDbar_def, modelDbarWith_zero]

/-- The model `∂̄` at `z` depends only on the germ of `f` at `z`. -/
theorem modelDbar_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[nhds z] g) : modelDbar f z = modelDbar g z := by
  simp only [modelDbar_def, modelDbarWith_congr_of_eventuallyEq h]

/-- Near `z`, the model `∂̄` of `f` depends only on the germ of `f` at `z`. -/
theorem modelDbar_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[nhds z] g) : modelDbar f =ᶠ[nhds z] modelDbar g :=
  (modelDbarWith_eventuallyEq h).mono fun w hw ↦ by rw [modelDbar_def, modelDbar_def, hw]

/-- The model `∂̄` of `f` is `C^n` at a point where `f` is `C^(n + 1)`. -/
theorem contDiffAt_modelDbar {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hf : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (modelDbar f) z := by
  rw [show modelDbar f = _ from funext (modelDbar_def f)]
  exact contDiffAt_modelDbarWith contDiffAt_const hf

/-- The model `∂̄` of a `C^(n + 1)` function is `C^n`. -/
theorem contDiff_modelDbar {n : ℕ∞} {f : StdSpace ι → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (modelDbar f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_modelDbar hf.contDiffAt

/-- The **Leibniz rule** for the model `∂̄`: for `f` and `g` differentiable at `z`, the model
`∂̄` of `f * g` at `z` is `f z` times the model `∂̄` of `g` plus `g z` times the flat `∂̄` of
`f`. -/
theorem modelDbar_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelDbar (fun y ↦ f y * g y) z = f z • modelDbar g z + g z • flatDbar f z := by
  simp only [modelDbar_def, flatDbar_def, modelDbarWith_mul hf hg]

/-! ### The model `∂` -/

/-- The **model `∂`** of a complex function `f` on `StdSpace ι` at `z`: the model `∂`
`SymplecticGeometry.modelDelWith` for the constant structure `J₀ = stdComplexStructure ι`, that is
the complex-linear part of the model connection `SymplecticGeometry.modelConnection f z` for `J₀`
and multiplication by `i` on `ℂ`. It is the `(1,0)` counterpart of the model `∂̄`
`SymplecticGeometry.modelDbar`. -/
noncomputable def modelDel (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  modelDelWith (fun _ ↦ stdComplexStructureCLM ι) f z

theorem modelDel_def (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDel f z =
      modelDelWith (fun _ ↦ stdComplexStructureCLM ι)
        f z :=
  (rfl)

/-- As a real-linear map, the model `∂` of `f` at `z` is Tau Ceti's complex-linear part
`TauCeti.complexLinearPart` of the model connection of `f` at `z`, for `J₀` and multiplication
by `i`. -/
theorem toLinearMap_modelDel (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (modelDel f z : StdSpace ι →ₗ[ℝ] ℂ) =
      complexLinearPart (stdComplexStructure ι).toLinearMap
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [modelDel_def, toLinearMap_modelDelWith, coe_stdComplexStructureCLM]

/-- The model `∂` of `f` at `z` is complex linear for `J₀` and multiplication by `i` on `ℂ`. -/
theorem isComplexLinear_modelDel (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (modelDel f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [modelDel_def, ← coe_stdComplexStructureCLM]
  exact isComplexLinear_modelDelWith (J := fun _ ↦ stdComplexStructureCLM ι)
    stdComplexStructureCLM_comp_self f

/-- The coordinates `stdFrameCoords ι ℂ` of the model `∂` of `f` at `z` have its operator norm,
since the model `∂` is complex linear for `J₀`. -/
theorem norm_stdFrameCoords_modelDel [DecidableEq ι] (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖stdFrameCoords ι ℂ (modelDel f z)‖ = ‖modelDel f z‖ :=
  norm_stdFrameCoords_of_isComplexLinear (isComplexLinear_modelDel f z)

/-- The model `∂` of `f` at `z`, evaluated on `v`, is the complex-linear part
`TauCeti.complexLinearPart` of the model connection of `f` at `z`, for `J₀` and multiplication
by `i`, evaluated on `v`. -/
theorem modelDel_apply_eq_complexLinearPart (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelDel f z v =
      complexLinearPart (stdComplexStructure ι).toLinearMap
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) v := by
  rw [modelDel_def, modelDelWith_apply_eq_complexLinearPart, coe_stdComplexStructureCLM]

theorem modelDel_apply (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelDel f z v = (2⁻¹ : ℝ) •
      (modelConnection f z v - Complex.I * modelConnection f z (stdComplexStructure ι v)) := by
  rw [modelDel_def, modelDelWith_apply, stdComplexStructureCLM_apply]

/-- The model connection of `f` at `z` is the sum of its model `∂` and its model `∂̄`. -/
theorem modelDel_add_modelDbar (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDel f z + modelDbar f z = modelConnection f z := by
  rw [modelDel_def, modelDbar_def, modelDelWith_add_modelDbarWith]

/-- The model `∂` commutes with complex scalars. -/
@[simp]
theorem modelDel_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDel (c • f) z = c • modelDel f z := by
  simp only [modelDel_def, modelDelWith_smul]

/-- The model `∂` is additive on functions differentiable at `z`. -/
theorem modelDel_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : modelDel (f + g) z = modelDel f z + modelDel g z := by
  simp only [modelDel_def, modelDelWith_add hf hg]

@[simp]
theorem modelDel_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDel (-f) z = -modelDel f z := by
  simp only [modelDel_def, modelDelWith_neg]

/-- The model `∂` at `z` depends only on the germ of `f` at `z`. -/
theorem modelDel_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[nhds z] g) : modelDel f z = modelDel g z := by
  simp only [modelDel_def, modelDelWith_congr_of_eventuallyEq h]

/-- Near `z`, the model `∂` of `f` depends only on the germ of `f` at `z`. -/
theorem modelDel_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[nhds z] g) : modelDel f =ᶠ[nhds z] modelDel g :=
  (modelDelWith_eventuallyEq h).mono fun w hw ↦ by rw [modelDel_def, modelDel_def, hw]

@[simp]
theorem modelDel_zero (z : StdSpace ι) : modelDel (0 : StdSpace ι → ℂ) z = 0 := by
  simp only [modelDel_def, modelDelWith_zero]

/-- The model `∂` of `f` at `z` has operator norm at most that of the model connection of `f` at
`z`, since `J₀` and multiplication by `i` preserve norms. -/
theorem norm_modelDel_le (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖modelDel f z‖ ≤ ‖modelConnection f z‖ := by
  rw [modelDel_def, modelDelWith_def]
  exact norm_complexLinearPartContinuousLinearMap_le
    (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp) _

/-- The model `∂̄` of `f` at `z` has operator norm at most that of the model connection of `f` at
`z`, since `J₀` and multiplication by `i` preserve norms. -/
theorem norm_modelDbar_le (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    ‖modelDbar f z‖ ≤ ‖modelConnection f z‖ := by
  rw [modelDbar_def, modelDbarWith_def]
  exact norm_complexAntilinearPartContinuousLinearMap_le
    (fun v ↦ by simp [norm_stdComplexStructure]) (fun w ↦ by simp) _

/-- At the origin, the model `∂` of `f` has operator norm at most the `n`-jet norm of `f` at `0`,
for `1 ≤ n`. -/
theorem norm_modelDel_le_jetNormAt {n : ℕ} (hn : 1 ≤ n) (f : StdSpace ι → ℂ) :
    ‖modelDel f 0‖ ≤ jetNormAt ℝ n f 0 :=
  calc ‖modelDel f 0‖ ≤ ‖modelConnection f 0‖ := norm_modelDel_le f 0
    _ = ‖fderiv ℝ f 0‖ := by rw [modelConnection_zero_eq_fderiv]
    _ ≤ jetNormAt ℝ n f 0 := norm_fderiv_le_jetNormAt hn f 0

/-- At the origin, the model `∂̄` of `f` has operator norm at most the `n`-jet norm of `f` at `0`,
for `1 ≤ n`. -/
theorem norm_modelDbar_le_jetNormAt {n : ℕ} (hn : 1 ≤ n) (f : StdSpace ι → ℂ) :
    ‖modelDbar f 0‖ ≤ jetNormAt ℝ n f 0 :=
  calc ‖modelDbar f 0‖ ≤ ‖modelConnection f 0‖ := norm_modelDbar_le f 0
    _ = ‖fderiv ℝ f 0‖ := by rw [modelConnection_zero_eq_fderiv]
    _ ≤ jetNormAt ℝ n f 0 := norm_fderiv_le_jetNormAt hn f 0

/-- The **Leibniz rule** for the model `∂`: for `f` and `g` differentiable at `z`, the model
`∂` of `f * g` at `z` is `f z` times the model `∂` of `g` plus `g z` times the flat `∂` of
`f`. -/
theorem modelDel_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelDel (fun y ↦ f y * g y) z = f z • modelDel g z + g z • flatDel f z := by
  simp only [modelDel_def, modelDelWith_def, flatDel_eq, modelConnection_mul hf hg, map_add,
    complexLinearPartContinuousLinearMap_smulIEquiv_complex_smul]

/-- The model `∂̄` of `z_j` times `f` is `z_j` times the model `∂̄` of `f`. -/
theorem modelDbar_coord_mul {f : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (j : ι) :
    modelDbar (fun y ↦ (complexToRealEuclidean ι).symm y j * f y) z =
      (complexToRealEuclidean ι).symm z j • modelDbar f z := by
  simp only [← complexToRealEuclideanCoord_apply]
  rw [modelDbar_mul (complexToRealEuclideanCoord ι j).differentiableAt hf,
    flatDbar_complexToRealEuclideanCoord]
  ext v
  simp

end SymplecticGeometry

end

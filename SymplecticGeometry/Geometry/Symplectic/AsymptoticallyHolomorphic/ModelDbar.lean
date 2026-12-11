/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.ComplexBasis
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI

/-!
# The model connection and the `∂̄` and `∂` operators on `StdSpace ι`

For a complex function `f` on `StdSpace ι`, this file defines the formula by which the rescaled
unitary charts read the connection on the powers of a prequantum line bundle, and the `∂̄` and `∂`
operators built from it and from `df`, for a field `J` of real-linear endomorphisms of `StdSpace ι`:

* `SymplecticGeometry.modelConnectionField`: the model connection field
  `A₀(z)(v)(w) = -(ω₀(z, v) / 2) • (i w)`, with `ω₀ = stdForm ι`, which is linear and hence
  smooth in `z` (`SymplecticGeometry.contDiff_modelConnectionField`);
* `SymplecticGeometry.modelConnection f z`: the real-linear map `df_z + A₀(z)(·)(f z)`, that is
  `v ↦ df_z v - (ω₀(z, v) / 2) • (i f(z))` (`SymplecticGeometry.modelConnection_apply`);
* `SymplecticGeometry.flatDbarWith J f z`: Tau Ceti's complex-antilinear part
  `TauCeti.complexAntilinearPart` of `df_z`, for `J z` on `StdSpace ι` and multiplication by `i`
  on `ℂ`, that is `v ↦ ½ (df_z v + i df_z (J z v))`;
* `SymplecticGeometry.flatDelWith J f z`: the complex-linear part of `df_z` for the same
  structures, the flat `∂`, so that `flatDelWith J f z + flatDbarWith J f z = df_z`
  (`SymplecticGeometry.flatDelWith_add_flatDbarWith`);
* `SymplecticGeometry.modelDbarWith J f z`: the complex-antilinear part of `modelConnection f z`
  for the same structures;
* `SymplecticGeometry.modelDelWith J f z`: its complex-linear part, the model `∂`, so that
  `modelDelWith J f z + modelDbarWith J f z = modelConnection f z`
  (`SymplecticGeometry.modelDelWith_add_modelDbarWith`).

The readings of `RescaledUnitaryCharts` are these at the structure `J` pushed forward by the
chart, and the model operators `SymplecticGeometry.modelDbar` and `SymplecticGeometry.modelDel`
are these at the constant structure `J₀ = stdComplexStructure ι`.

## Main results

* `SymplecticGeometry.modelConnection_add`, `SymplecticGeometry.modelDbarWith_add`,
  `SymplecticGeometry.flatDbarWith_add` and their companions `_neg`, `_smul` and `_zero` for
  negation, complex scalars and zero: the three operators are additive on functions
  differentiable at `z`, and commute with complex scalars; `SymplecticGeometry.flatDbarWith_const`:
  the flat `∂̄` of a constant function vanishes. The model `∂` has the same four lemmas
  (`SymplecticGeometry.modelDelWith_add`, `_neg`, `_smul` and `_zero`), and the flat `∂` has
  those of the flat `∂̄` (`SymplecticGeometry.flatDelWith_add`, `_neg`, `_smul`, `_zero` and
  `_const`).
* `SymplecticGeometry.modelConnection_mul`, `SymplecticGeometry.flatDbarWith_mul`,
  `SymplecticGeometry.flatDelWith_mul`, `SymplecticGeometry.modelDbarWith_mul`: the Leibniz
  rules, `∂̄ (f g) = f ∂̄ g + g ∂̄_flat f` for the model `∂̄`; and
  `SymplecticGeometry.flatDelWith_inv`, `∂ (1 / f) = -∂f / f ^ 2` where `f` does not vanish.
* `SymplecticGeometry.flatDelWith_comp`: the chain rule for the flat `∂` under a map `τ` whose
  derivative at `w` is complex linear from `J' w` to `J (τ w)`, `∂(f ∘ τ)_w = ∂f_{τ w} ∘ dτ_w`
  (from `TauCeti.IsComplexLinear.complexLinearPartContinuousLinearMap_comp_right`).
* `SymplecticGeometry.contDiffAt_modelConnection`, `SymplecticGeometry.contDiffAt_flatDbarWith`,
  `SymplecticGeometry.contDiffAt_modelDbarWith`: where `f` is `C^(n + 1)` and `J` is `C^n`, all
  three are `C^n`, and so are the flat and the model `∂`
  (`SymplecticGeometry.contDiffAt_flatDelWith`, `SymplecticGeometry.contDiffAt_modelDelWith`).
* `SymplecticGeometry.modelDelWith_comp_eq_I_smul`: where `J z` squares to `-1`, the model `∂`
  at `z` is complex linear for `J z`, and so is the flat `∂`
  (`SymplecticGeometry.flatDelWith_comp_eq_I_smul`); in the form of Tau Ceti's
  `TauCeti.IsComplexLinear`, these are `SymplecticGeometry.isComplexLinear_modelDelWith` and
  `SymplecticGeometry.isComplexLinear_flatDelWith`. For any field `ℓ` of real-linear maps that
  is complex linear for `J` near `z`, the derivative of `ℓ` at `z` in the direction `b` fails to
  be complex linear for `J z` by `-(ℓ z ∘L dJ_z b)`
  (`SymplecticGeometry.fderiv_apply_comp_sub_I_smul_eq_neg_comp_fderiv_apply`), of norm at most
  `‖ℓ z‖ ‖dJ_z‖ ‖b‖` (`SymplecticGeometry.norm_fderiv_apply_comp_sub_I_smul_le`).
* `SymplecticGeometry.hasFDerivAt_flatDelWith`: where `J` and `df` are differentiable at `z`, the
  derivative of the flat `∂` at `z` in the direction `a` is the complex-linear part, for `J z`,
  of `d²f_z a`, minus `½ i • df_z ∘L dJ_z a` (from
  `HasFDerivAt.complexLinearPartContinuousLinearMap`); so the two differ by at most
  `½ ‖df_z‖ ‖dJ_z a‖` (`SymplecticGeometry.norm_fderiv_flatDelWith_apply_sub_le`);
  `SymplecticGeometry.hasFDerivAt_flatDbarWith`: the derivative of the flat `∂̄` is then `d²f_z`
  minus this one.
* `SymplecticGeometry.norm_complexAntilinearPart_fderiv_flatDelWith_le`: where moreover
  `J z = J₀` and `f` is `C²` at `z`, the part of the derivative of the flat `∂` at `z` that is
  complex antilinear for `J₀` has norm at most `‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖`, by the symmetry of
  `d²f_z`; with the coordinates `SymplecticGeometry.stdFrameCoords` on the vectors `e_i`, the
  bound gains a factor `√(card ι)`
  (`SymplecticGeometry.norm_complexAntilinearPart_fderiv_stdFrameCoords_flatDelWith_le`).
  Write `B` for the part of `d²f_z` that is complex linear in both arguments. The complex-linear
  part of the derivative of the flat `∂`, a real-bilinear form, differs from `B` by at most
  `½ ‖dJ_z‖ ‖df_z‖ ‖x‖ ‖y‖`
  (`SymplecticGeometry.norm_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le`).
  Where `f` is `C²` at `z`, `B` is symmetric, as `d²f_z` is, so that complex-linear part is
  symmetric up to `‖dJ_z‖ ‖df_z‖`
  (`SymplecticGeometry.norm_complexLinearPart_fderiv_flatDelWith_apply_sub_le`). The sum over `i`
  of the complex coordinates `(w x)ᵢ` times the values of that complex-linear part at `(y, e_i)`
  differs from `B y x` by at most `card ι * (½ ‖dJ_z‖ ‖df_z‖ ‖x‖ ‖y‖)`
  (`SymplecticGeometry.norm_sum_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le`);
  `d²f_z` differs from `B` by at most `(2 ‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖) ‖x‖ ‖y‖`
  (`SymplecticGeometry.norm_fderiv_fderiv_apply_sub_complexLinearPart_le`).
  So, with `M` the matrix of the values of that complex-linear part on the pairs `(e_j, e_i)`, as
  in the complex Hessian, `d²f_z a v` differs from the symmetrisation of the complex bilinear
  form of `M` in the complex coordinates of `a` and `v` by at most `(2 + card ι)` times
  `(‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖) ‖a‖ ‖v‖`
  (`SymplecticGeometry.norm_fderiv_fderiv_apply_sub_toLinearMap₂'_le`).
* `SymplecticGeometry.jetNormAt_flatDelWith_le`: there, for `n = r`, the `r`-jet norm of the
  flat `∂` of `f` at `z` is at most `2 ^ r` times the `(r + 1)`-jet norm of `f` times
  `max 1 (jetNormAt ℝ r J z)` (from `SymplecticGeometry.jetNormAt_bilinear_le` applied to
  `ContinuousLinearMap.compL`).
* `SymplecticGeometry.exists_jetNormAt_modelConnection_le`: since `ω₀(z, ·)` is linear in `z`,
  the `r`-jet norm of `modelConnection f` at `z` is at most a constant, depending only on `r`,
  times `1 + ‖z‖` and the `(r + 1)`-jet norm of `f` at `z`
  (from `SymplecticGeometry.jetNormAt_bilinear_le`).
* `SymplecticGeometry.modelDbarWith_eq_add`: changing the field of structures from `J'` to `J`
  adds `(i / 2) L ∘ (J z - J' z)` to the model `∂̄`, for `L = modelConnection f z`; so the
  `r`-jet norm of the difference is at most a constant times `1 + ‖z‖`, the `r`-jet norm of
  `J - J'` and the `(r + 1)`-jet norm of `f`
  (`SymplecticGeometry.exists_jetNormAt_modelDbarWith_sub_le`), and the same holds for the model
  `∂`, from which the change subtracts that term (`SymplecticGeometry.modelDelWith_eq_sub`,
  `SymplecticGeometry.exists_jetNormAt_modelDelWith_sub_le`).
* `SymplecticGeometry.exists_jetNormAt_modelDbarWith_le`: comparing with the zero field, for
  which the model `∂̄` is half the model connection
  (`SymplecticGeometry.modelDbarWith_zero_left`), the `r`-jet norm of the model `∂̄` of `f` at `z`
  is at most a constant times `1 + ‖z‖`, `max 1 (jetNormAt ℝ r J z)` and the `(r + 1)`-jet norm
  of `f`.
* `SymplecticGeometry.modelConnection_congr_of_eventuallyEq`,
  `SymplecticGeometry.flatDbarWith_congr_of_eventuallyEq`,
  `SymplecticGeometry.modelDbarWith_congr_of_eventuallyEq`: their values at `z` depend only on the
  germ of `f` at `z`; `SymplecticGeometry.modelConnection_eventuallyEq`,
  `SymplecticGeometry.flatDbarWith_eventuallyEq` and `SymplecticGeometry.modelDbarWith_eventuallyEq`
  say the same of their germs. So do `SymplecticGeometry.flatDelWith_congr_of_eventuallyEq` and
  `SymplecticGeometry.flatDelWith_eventuallyEq` for the flat `∂`, and
  `SymplecticGeometry.modelDelWith_congr_of_eventuallyEq` and
  `SymplecticGeometry.modelDelWith_eventuallyEq` for the model `∂`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
-/

public section

open TauCeti ContinuousLinearMap
open scoped Topology

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-! ### The model connection -/

/-- The **model connection field** `A₀(z)(v)(w) = -(ω₀(z, v) / 2) i w` on `StdSpace ι`, with
`ω₀ = stdForm ι`: the connection form of the model connection
`SymplecticGeometry.modelConnection`, as a field of real-bilinear maps. -/
noncomputable def modelConnectionField (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((2⁻¹ : ℝ) • (stdForm ι).toBilinForm.toContinuousBilinearMap z).smulRight
    (-(Complex.I • ContinuousLinearMap.id ℝ ℂ))

theorem modelConnectionField_def (z : StdSpace ι) :
    modelConnectionField z =
      ((2⁻¹ : ℝ) • (stdForm ι).toBilinForm.toContinuousBilinearMap z).smulRight
        (-(Complex.I • ContinuousLinearMap.id ℝ ℂ)) :=
  (rfl)

theorem modelConnectionField_apply (z v : StdSpace ι) (w : ℂ) :
    modelConnectionField z v w = -((2⁻¹ * stdForm ι z v : ℝ) • (Complex.I * w)) := by
  simp [modelConnectionField_def, smul_eq_mul]

/-- The model connection field is complex-linear in its last argument. -/
theorem modelConnectionField_apply_mul (z v : StdSpace ι) (c w : ℂ) :
    modelConnectionField z v (c * w) = c * modelConnectionField z v w := by
  simp only [modelConnectionField_apply, Complex.real_smul]
  ring

/-- The model connection field is a continuous linear map of the point:
`z ↦ R (ω₀(z, ·) / 2) (-i)`, for `R = ContinuousLinearMap.smulRightL`. -/
theorem modelConnectionField_eq :
    modelConnectionField (ι := ι) =
      ⇑(((smulRightL ℝ ℝ ℝ (StdSpace ι) (ℂ →L[ℝ] ℂ)).flip
        (-(Complex.I • ContinuousLinearMap.id ℝ ℂ))).comp
          ((2⁻¹ : ℝ) • (stdForm ι).toBilinForm.toContinuousBilinearMap)) := by
  funext z
  ext v w : 2
  simp only [modelConnectionField_def, comp_apply, flip_apply, smulRightL_apply_apply, smul_apply]

/-- The model connection field is smooth, since it is linear in the point. -/
theorem contDiff_modelConnectionField {n : WithTop ℕ∞} :
    ContDiff ℝ n (modelConnectionField (ι := ι)) := by
  rw [modelConnectionField_eq]
  exact ContinuousLinearMap.contDiff _

/-- The **model connection** of a complex function `f` on `StdSpace ι` at `z`: the real-linear map
`df_z + A₀(z)(·)(f(z))`, for the model connection field
`A₀ = SymplecticGeometry.modelConnectionField`, that is
`v ↦ df_z v - (ω₀(z, v) / 2) • (i f(z))`, with `ω₀ = stdForm ι`
(`SymplecticGeometry.modelConnection_apply`). -/
noncomputable def modelConnection (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  fderiv ℝ f z + (modelConnectionField z).flip (f z)

theorem modelConnection_def (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelConnection f z = fderiv ℝ f z + (modelConnectionField z).flip (f z) :=
  (rfl)

/-- The model connection is `d + A₀`. -/
theorem modelConnection_apply_eq_fderiv_add (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelConnection f z v = fderiv ℝ f z v + modelConnectionField z v (f z) := by
  rw [modelConnection_def, add_apply, flip_apply]

theorem modelConnection_apply (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelConnection f z v = fderiv ℝ f z v - (2⁻¹ * stdForm ι z v : ℝ) • (Complex.I * f z) := by
  rw [modelConnection_apply_eq_fderiv_add, modelConnectionField_apply, sub_eq_add_neg]

/-- The model connection is additive on functions differentiable at `z`. -/
theorem modelConnection_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelConnection (f + g) z = modelConnection f z + modelConnection g z := by
  ext v
  simp only [modelConnection_apply, fderiv_add hf hg, Pi.add_apply, add_apply, mul_add, smul_add]
  abel

@[simp]
theorem modelConnection_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelConnection (-f) z = -modelConnection f z := by
  ext v
  simp only [modelConnection_apply, fderiv_neg, Pi.neg_apply, neg_apply, mul_neg, smul_neg]
  abel

@[simp]
theorem modelConnection_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelConnection (c • f) z = c • modelConnection f z := by
  ext v
  simp only [modelConnection_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

@[simp]
theorem modelConnection_zero (z : StdSpace ι) :
    modelConnection (0 : StdSpace ι → ℂ) z = 0 := by
  ext v
  simp [modelConnection_apply]

/-- At the origin, where the model connection form vanishes, the model connection of `f` is the
derivative of `f`. -/
theorem modelConnection_zero_eq_fderiv (f : StdSpace ι → ℂ) :
    modelConnection f 0 = fderiv ℝ f 0 := by
  ext v
  simp [modelConnection_apply]

/-- The **Leibniz rule for the model connection**: for `f` and `g` differentiable at `z`, the
model connection of `f * g` at `z` is `f z` times that of `g` plus `g z • df_z`. -/
theorem modelConnection_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelConnection (fun y ↦ f y * g y) z = f z • modelConnection g z + g z • fderiv ℝ f z := by
  ext v
  simp only [modelConnection_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul,
    Complex.real_smul]
  ring

/-- The model connection at `z` depends only on the germ of `f` at `z`. -/
theorem modelConnection_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelConnection f z = modelConnection g z := by
  rw [modelConnection_def, modelConnection_def, h.fderiv_eq, h.eq_of_nhds]

/-- Functions with the same germ at `z` have model connections with the same germ at `z`. -/
theorem modelConnection_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelConnection f =ᶠ[𝓝 z] modelConnection g :=
  h.eventually_nhds.mono fun _ hw ↦ modelConnection_congr_of_eventuallyEq hw

/-- The model connection of `f` is `C^n` at a point where `f` is `C^(n + 1)`. -/
theorem contDiffAt_modelConnection {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hf : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (modelConnection f) z := by
  -- Instance search does not find the operator norm on these spaces of bilinear maps unaided.
  let : NormedAddCommGroup (StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (ℂ →L[ℝ] StdSpace ι →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] StdSpace ι →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  -- The connection term is the flip of the smooth field `A₀`, applied to `f`.
  have hA : ContDiff ℝ n fun y : StdSpace ι ↦ (modelConnectionField y).flip := by
    simpa only [Function.comp_def, coe_flipₗᵢ] using
      (flipₗᵢ ℝ (StdSpace ι) ℂ ℂ).contDiff.comp (contDiff_modelConnectionField (ι := ι))
  have h := (hf.fderiv_right le_rfl).add (hA.contDiffAt.clm_apply (hf.of_le le_self_add))
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ modelConnection_def ..)

/-- **Jets of the model connection.** For every order `r` there is a constant `C ≥ 0` such that,
for every `f` and at every point `z` where `f` is `C^(r + 1)`, the `r`-jet norm at `z` of the model
connection of `f` is at most `C * (1 + ‖z‖)` times the `(r + 1)`-jet norm of `f` at `z`. -/
theorem exists_jetNormAt_modelConnection_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : StdSpace ι → ℂ) {z : StdSpace ι}, ContDiffAt ℝ (r + 1 : ℕ) f z →
      jetNormAt ℝ r (modelConnection f) z ≤ C * (1 + ‖z‖) * jetNormAt ℝ (r + 1) f z := by
  -- Instance search does not find the operator norm on this space of bilinear maps unaided.
  let : NormedAddCommGroup (StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (ℂ →L[ℝ] StdSpace ι →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] StdSpace ι →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  -- The field `A₀` is a continuous linear map `Ω` of the point.
  obtain ⟨Ω, hΩA⟩ : ∃ Ω : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ,
      modelConnectionField = ⇑Ω := ⟨_, modelConnectionField_eq⟩
  set R : (StdSpace ι →L[ℝ] ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] StdSpace ι →L[ℝ] ℂ :=
    (flipₗᵢ ℝ (StdSpace ι) ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨1 + 2 ^ r * ‖R‖ * ‖Ω‖, by positivity, fun g z hs ↦ ?_⟩
  set J1 := jetNormAt ℝ (r + 1) g z
  have hJ1 : 0 ≤ J1 := jetNormAt_nonneg _ _ _
  have hs' : ContDiffAt ℝ (r + 1) g z := by exact_mod_cast hs
  have hΩ : jetNormAt ℝ r Ω z ≤ ‖Ω‖ * (1 + ‖z‖) := by
    have := jetNormAt_continuousLinearMap_le Ω r z
    have := Ω.le_opNorm z
    nlinarith [norm_nonneg Ω]
  have hg : jetNormAt ℝ r g z ≤ J1 := jetNormAt_mono g z (Nat.le_succ r)
  have hgc : ContDiffAt ℝ r g z := hs.of_le (by exact_mod_cast Nat.le_succ r)
  have hRjet := jetNormAt_bilinear_le R Ω.contDiff.contDiffAt hgc
  have hd : jetNormAt ℝ r (fderiv ℝ g) z ≤ J1 := jetNormAt_fderiv_le r g z
  have hL : modelConnection g = fderiv ℝ g + fun w ↦ R (Ω w) (g w) := by
    funext w
    rw [modelConnection_def, hΩA, Pi.add_apply]
    simp only [R, LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      coe_flipₗᵢ]
  rw [hL]
  refine (jetNormAt_add_le (hs'.fderiv_right le_rfl)
    ((R.contDiff.contDiffAt.comp z Ω.contDiff.contDiffAt).clm_apply hgc)).trans ?_
  have : 0 ≤ ‖R‖ := ContinuousLinearMap.opNorm_nonneg R
  have : 0 ≤ ‖Ω‖ := Ω.opNorm_nonneg
  have : 0 ≤ jetNormAt ℝ r Ω z := jetNormAt_nonneg _ _ _
  have : 0 ≤ jetNormAt ℝ r g z := jetNormAt_nonneg _ _ _
  calc _ ≤ J1 + 2 ^ r * ‖R‖ * (‖Ω‖ * (1 + ‖z‖)) * J1 := by
        refine add_le_add hd (hRjet.trans ?_)
        gcongr
    _ ≤ (1 + 2 ^ r * ‖R‖ * ‖Ω‖) * (1 + ‖z‖) * J1 := by
        nlinarith [mul_nonneg hJ1 (norm_nonneg z)]

/-! ### The flat `∂̄` for a field of structures -/

/-- The **flat `∂̄`** of a complex function `f` on `StdSpace ι` at `z`, for a field `J` of
real-linear endomorphisms of `StdSpace ι`: Tau Ceti's complex-antilinear part of `df_z`, for `J z`
and multiplication by `i` on `ℂ`, that is `v ↦ ½ (df_z v + i df_z (J z v))`. -/
noncomputable def flatDbarWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  complexAntilinearPartContinuousLinearMap (J z)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z)

theorem flatDbarWith_def (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z : StdSpace ι) :
    flatDbarWith J f z = complexAntilinearPartContinuousLinearMap (J z)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z) :=
  (rfl)

theorem flatDbarWith_apply (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z v : StdSpace ι) :
    flatDbarWith J f z v = (2⁻¹ : ℝ) • (fderiv ℝ f z v + Complex.I * fderiv ℝ f z (J z v)) := by
  simp only [flatDbarWith_def, complexAntilinearPartContinuousLinearMap_apply_apply,
    TauCeti.complexAntilinearPart_apply, coe_coe, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, smul_eq_mul]

variable {J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι}

/-- The flat `∂̄` is additive on functions differentiable at `z`. -/
theorem flatDbarWith_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDbarWith J (f + g) z = flatDbarWith J f z + flatDbarWith J g z := by
  simp [flatDbarWith_def, fderiv_add hf hg]

@[simp]
theorem flatDbarWith_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbarWith J (-f) z = -flatDbarWith J f z := by
  rw [flatDbarWith_def, flatDbarWith_def, fderiv_neg, map_neg]

/-- The flat `∂̄` commutes with complex scalars. -/
@[simp]
theorem flatDbarWith_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDbarWith J (c • f) z = c • flatDbarWith J f z := by
  ext v
  simp only [flatDbarWith_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

@[simp]
theorem flatDbarWith_zero (z : StdSpace ι) : flatDbarWith J (0 : StdSpace ι → ℂ) z = 0 := by
  simp [flatDbarWith_def]

/-- The flat `∂̄` of a constant function vanishes. -/
@[simp]
theorem flatDbarWith_const (c : ℂ) (z : StdSpace ι) : flatDbarWith J (fun _ ↦ c) z = 0 := by
  simp [flatDbarWith_def]

/-- The **Leibniz rule for the flat `∂̄`**: for `f` and `g` differentiable at `z`, the flat `∂̄`
of `f * g` at `z` is `f z` times the flat `∂̄` of `g` plus `g z` times the flat `∂̄` of `f`. -/
theorem flatDbarWith_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDbarWith J (fun y ↦ f y * g y) z = f z • flatDbarWith J g z + g z • flatDbarWith J f z := by
  ext v
  simp only [add_apply, smul_apply, flatDbarWith_apply, fderiv_fun_mul hf hg, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-- The flat `∂̄` at `z` depends only on the germ of `f` at `z`. -/
theorem flatDbarWith_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDbarWith J f z = flatDbarWith J g z := by
  rw [flatDbarWith_def, flatDbarWith_def, h.fderiv_eq]

/-- Functions with the same germ at `z` have flat `∂̄` with the same germ at `z`. -/
theorem flatDbarWith_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDbarWith J f =ᶠ[𝓝 z] flatDbarWith J g :=
  h.eventually_nhds.mono fun _ hw ↦ flatDbarWith_congr_of_eventuallyEq hw

/-- The flat `∂̄` of `f` is `C^n` at a point where `f` is `C^(n + 1)` and `J` is `C^n`. -/
theorem contDiffAt_flatDbarWith {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : ContDiffAt ℝ n J z) (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (flatDbarWith J f) z :=
  hJ.complexAntilinearPartContinuousLinearMap _ (hf.fderiv_right le_rfl)

/-! ### The flat `∂` for a field of structures -/

/-- The **flat `∂`** of a complex function `f` on `StdSpace ι` at `z`, for a field `J` of
real-linear endomorphisms of `StdSpace ι`: Tau Ceti's complex-linear part of `df_z`, for `J z`
and multiplication by `i` on `ℂ`, that is `v ↦ ½ (df_z v - i df_z (J z v))`. It is the `(1,0)`
counterpart of `SymplecticGeometry.flatDbarWith`. -/
noncomputable def flatDelWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  complexLinearPartContinuousLinearMap (J z)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z)

theorem flatDelWith_def (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z : StdSpace ι) :
    flatDelWith J f z = complexLinearPartContinuousLinearMap (J z)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ f z) :=
  (rfl)

theorem flatDelWith_apply (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z v : StdSpace ι) :
    flatDelWith J f z v = (2⁻¹ : ℝ) • (fderiv ℝ f z v - Complex.I * fderiv ℝ f z (J z v)) := by
  simp only [flatDelWith_def, complexLinearPartContinuousLinearMap_apply_apply,
    TauCeti.complexLinearPart_apply, coe_coe, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, smul_eq_mul]

/-- The differential of `f` at `z` is the sum of its flat `∂` and its flat `∂̄`, for the same
field of structures. -/
theorem flatDelWith_add_flatDbarWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDelWith J f z + flatDbarWith J f z = fderiv ℝ f z :=
  complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply _ _ _

/-- Where `J z` squares to `-1`, the flat `∂` of `f` at `z` is complex linear for `J z`:
precomposing it with `J z` multiplies it by `i`. -/
theorem flatDelWith_comp_eq_I_smul {J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι}
    {z : StdSpace ι} (hJ : J z ∘L J z = -1) (f : StdSpace ι → ℂ) :
    (flatDelWith J f z).comp (J z) = Complex.I • flatDelWith J f z := by
  rw [flatDelWith_def]
  exact complexLinearPartContinuousLinearMap_smulIEquiv_comp_eq_I_smul hJ _

/-- Where `J z` squares to `-1`, the flat `∂` of `f` at `z` is complex linear for `J z` and
multiplication by `i` on `ℂ`. -/
theorem isComplexLinear_flatDelWith {J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι}
    {z : StdSpace ι} (hJ : J z ∘L J z = -1) (f : StdSpace ι → ℂ) :
    IsComplexLinear (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (flatDelWith J f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [flatDelWith_def]
  exact isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJ _

/-- The flat `∂` is additive on functions differentiable at `z`. -/
theorem flatDelWith_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDelWith J (f + g) z = flatDelWith J f z + flatDelWith J g z := by
  rw [flatDelWith_def, fderiv_add hf hg, map_add, flatDelWith_def, flatDelWith_def]

@[simp]
theorem flatDelWith_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDelWith J (-f) z = -flatDelWith J f z := by
  rw [flatDelWith_def, flatDelWith_def, fderiv_neg, map_neg]

/-- The flat `∂` commutes with complex scalars. -/
@[simp]
theorem flatDelWith_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    flatDelWith J (c • f) z = c • flatDelWith J f z := by
  ext v
  simp only [flatDelWith_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

@[simp]
theorem flatDelWith_zero (z : StdSpace ι) : flatDelWith J (0 : StdSpace ι → ℂ) z = 0 := by
  simp [flatDelWith_def]

/-- The flat `∂` of a constant function vanishes. -/
@[simp]
theorem flatDelWith_const (c : ℂ) (z : StdSpace ι) : flatDelWith J (fun _ ↦ c) z = 0 := by
  simp [flatDelWith_def]

/-- The **Leibniz rule for the flat `∂`**: for `f` and `g` differentiable at `z`, the flat `∂`
of `f * g` at `z` is `f z` times the flat `∂` of `g` plus `g z` times the flat `∂` of `f`. -/
theorem flatDelWith_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    flatDelWith J (fun y ↦ f y * g y) z = f z • flatDelWith J g z + g z • flatDelWith J f z := by
  ext v
  simp only [add_apply, smul_apply, flatDelWith_apply, fderiv_fun_mul hf hg, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-- The flat `∂` at `z` depends only on the germ of `f` at `z`. -/
theorem flatDelWith_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDelWith J f z = flatDelWith J g z := by
  rw [flatDelWith_def, flatDelWith_def, h.fderiv_eq]

/-- Functions with the same germ at `z` have flat `∂` with the same germ at `z`. -/
theorem flatDelWith_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : flatDelWith J f =ᶠ[𝓝 z] flatDelWith J g :=
  h.eventually_nhds.mono fun _ hw ↦ flatDelWith_congr_of_eventuallyEq hw

/-- **The chain rule for the flat `∂`.** If `τ` is differentiable at `w`, `f` is differentiable at
`τ w`, and `dτ_w` is complex linear from `J' w` to `J (τ w)`, then the flat `∂` of `f ∘ τ` at `w`,
for `J'`, is the flat `∂` of `f` at `τ w`, for `J`, composed with `dτ_w`. -/
theorem flatDelWith_comp {J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι} {f : StdSpace ι → ℂ}
    {τ : StdSpace ι → StdSpace ι} {w : StdSpace ι} (hf : DifferentiableAt ℝ f (τ w))
    (hτ : DifferentiableAt ℝ τ w)
    (hT : IsComplexLinear (J' w : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (J (τ w) : StdSpace ι →ₗ[ℝ] StdSpace ι) (fderiv ℝ τ w : StdSpace ι →ₗ[ℝ] StdSpace ι)) :
    flatDelWith J' (f ∘ τ) w = flatDelWith J f (τ w) ∘L fderiv ℝ τ w := by
  rw [flatDelWith_def, flatDelWith_def, fderiv_comp w hf hτ,
    hT.complexLinearPartContinuousLinearMap_comp_right]

/-- The flat `∂` of the inverse: at a point `z` where `f` is differentiable and nonzero, the flat
`∂` of `y ↦ (f y)⁻¹` at `z` is `-(f z)⁻¹ ^ 2` times the flat `∂` of `f`. -/
theorem flatDelWith_inv {f : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (h0 : f z ≠ 0) :
    flatDelWith J (fun y ↦ (f y)⁻¹) z = -((f z)⁻¹ ^ 2) • flatDelWith J f z := by
  -- Differentiate `f * f⁻¹`, which is `1` near `z`.
  have hev : (fun y ↦ f y * (f y)⁻¹) =ᶠ[𝓝 z] fun _ ↦ 1 :=
    (hf.continuousAt.eventually_ne h0).mono fun y hy ↦ mul_inv_cancel₀ hy
  have h := flatDelWith_mul (J := J) hf (hf.fun_inv h0)
  rw [flatDelWith_congr_of_eventuallyEq hev, flatDelWith_const] at h
  ext v
  have hv := congrArg (fun L : StdSpace ι →L[ℝ] ℂ ↦ L v) h
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul] at hv
  simp only [smul_apply, smul_eq_mul]
  have ha : (f z)⁻¹ * f z = 1 := inv_mul_cancel₀ h0
  linear_combination (-(f z)⁻¹) * hv - flatDelWith J (fun y ↦ (f y)⁻¹) z v * ha

/-- The flat `∂` of `f` is `C^n` at a point where `f` is `C^(n + 1)` and `J` is `C^n`. -/
theorem contDiffAt_flatDelWith {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : ContDiffAt ℝ n J z) (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (flatDelWith J f) z :=
  hJ.complexLinearPartContinuousLinearMap _ (hf.fderiv_right le_rfl)

/-- **Derivative of the flat `∂` for a varying structure.** Where the field `J` and the derivative
of `f` are differentiable at `z`, the flat `∂` of `f` has derivative at `z` sending `a` to the
complex-linear part, for `J z`, of the second derivative of `f` at `z` in the direction `a`, minus
`½ i • df_z ∘L dJ_z a`. -/
theorem hasFDerivAt_flatDelWith {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    HasFDerivAt (flatDelWith J f)
      (complexLinearPartContinuousLinearMap (J z) (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) ∘L
          fderiv ℝ (fderiv ℝ f) z -
        (2⁻¹ : ℝ) • (compL ℝ (StdSpace ι) (StdSpace ι) ℂ
          ((Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) ∘L fderiv ℝ f z) ∘L fderiv ℝ J z)) z :=
  hJ.hasFDerivAt.complexLinearPartContinuousLinearMap _ hf.hasFDerivAt

/-- **Derivative of the flat `∂̄` for a varying structure.** Where the field `J` and the
derivative of `f` are differentiable at `z`, the flat `∂̄` of `f` has derivative at `z` equal to
the second derivative of `f` at `z` minus the derivative of the flat `∂` that
`SymplecticGeometry.hasFDerivAt_flatDelWith` gives. -/
theorem hasFDerivAt_flatDbarWith {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    HasFDerivAt (flatDbarWith J f)
      (fderiv ℝ (fderiv ℝ f) z -
        (complexLinearPartContinuousLinearMap (J z) (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) ∘L
            fderiv ℝ (fderiv ℝ f) z -
          (2⁻¹ : ℝ) • (compL ℝ (StdSpace ι) (StdSpace ι) ℂ
            ((Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) ∘L fderiv ℝ f z) ∘L fderiv ℝ J z))) z := by
  refine (hf.hasFDerivAt.sub (hasFDerivAt_flatDelWith hJ hf)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Pi.sub_apply, ← flatDelWith_add_flatDbarWith J f w, add_sub_cancel_left]

/-- Where the field `J` and the derivative of `f` are differentiable at `z`, the derivative of the
flat `∂` of `f` at `z` in the direction `a` differs from the complex-linear part, for `J z`, of
the second derivative of `f` in that direction by at most `½ ‖df_z‖ ‖dJ_z a‖`. -/
theorem norm_fderiv_flatDelWith_apply_sub_le {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (a : StdSpace ι) :
    ‖fderiv ℝ (flatDelWith J f) z a - complexLinearPartContinuousLinearMap (J z)
        (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (fderiv ℝ (fderiv ℝ f) z a)‖ ≤
      2⁻¹ * ‖fderiv ℝ f z‖ * ‖fderiv ℝ J z a‖ := by
  rw [(hasFDerivAt_flatDelWith hJ hf).fderiv]
  simp only [sub_apply, coe_comp, Function.comp_apply, smul_apply, sub_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_assoc]
  gcongr
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [compL_apply, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, norm_smul, Complex.norm_I, one_mul]
  rw [mul_assoc]
  exact le_opNorm_of_le _ (le_opNorm _ _)

/-- The four terms `L (DJ x y)` of the derivative of the flat `∂` where the structure is `J₀`:
their combination has norm at most `4 ‖DJ‖ ‖L‖ ‖a‖ ‖v‖`. -/
private theorem norm_neg_I_mul_add_mul_le (DJ : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] StdSpace ι)
    (L : StdSpace ι →L[ℝ] ℂ) (a v : StdSpace ι) :
    ‖-(Complex.I * L (DJ a v)) + L (DJ (stdComplexStructure ι a) v) -
        Complex.I * L (DJ v a) - L (DJ (stdComplexStructure ι v) a)‖ ≤
      4 * (‖DJ‖ * ‖L‖ * ‖a‖ * ‖v‖) := by
  set J₀ := stdComplexStructure ι
  have h₁ := L.le_opNorm_of_le (DJ.le_opNorm₂ a v)
  have h₂ := L.le_opNorm_of_le (DJ.le_opNorm₂ (J₀ a) v)
  have h₃ := L.le_opNorm_of_le (DJ.le_opNorm₂ v a)
  have h₄ := L.le_opNorm_of_le (DJ.le_opNorm₂ (J₀ v) a)
  rw [norm_stdComplexStructure] at h₂ h₄
  have hI (x : ℂ) : ‖Complex.I * x‖ = ‖x‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  calc _ ≤ ‖Complex.I * L (DJ a v)‖ + ‖L (DJ (J₀ a) v)‖ + ‖Complex.I * L (DJ v a)‖ +
        ‖L (DJ (J₀ v) a)‖ := by
        grw [norm_sub_le, norm_sub_le, norm_add_le, norm_neg]
    _ ≤ _ := by
        rw [hI, hI]
        nlinarith [norm_nonneg a, norm_nonneg v]

/-- The bound on the terms of the antilinear part of the derivative of the flat `∂`, once written
through a bilinear map `G` (the derivative of the flat `∂̄`) and the terms `L (DJ x y)`. -/
private theorem norm_half_smul_add_quarter_smul_le (G : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ)
    (DJ : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] StdSpace ι) (L : StdSpace ι →L[ℝ] ℂ)
    (a v : StdSpace ι) :
    ‖(2⁻¹ : ℝ) • (G v a - Complex.I * G (stdComplexStructure ι v) a) +
        (4⁻¹ : ℝ) • (-(Complex.I * L (DJ a v)) + L (DJ (stdComplexStructure ι a) v) -
          Complex.I * L (DJ v a) - L (DJ (stdComplexStructure ι v) a))‖ ≤
      (‖G‖ + ‖DJ‖ * ‖L‖) * ‖a‖ * ‖v‖ := by
  set J₀ := stdComplexStructure ι
  have h₁ := G.le_opNorm₂ v a
  have h₂ := G.le_opNorm₂ (J₀ v) a
  rw [norm_stdComplexStructure] at h₂
  have h₃ := norm_neg_I_mul_add_mul_le DJ L a v
  calc _ ≤ 2⁻¹ * (‖G v a‖ + ‖G (J₀ v) a‖) + 4⁻¹ * ‖-(Complex.I * L (DJ a v)) +
        L (DJ (J₀ a) v) - Complex.I * L (DJ v a) - L (DJ (J₀ v) a)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
          Real.norm_of_nonneg (by norm_num)]
        gcongr
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
    _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg v]

/-- **The derivative of the flat `∂` where `J` is standard.** Let `J` be differentiable at `z`
with `J z = J₀` and let `df` be differentiable at `z`. The derivative at `z` of the flat `∂` of
`f` for `J`, at `a` and then `v`, is
`½ (d²f_z a v - i d²f_z a (J₀ v)) - ½ i df_z (dJ_z a v)`. -/
theorem fderiv_flatDelWith_apply_of_eq {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (a v : StdSpace ι) :
    fderiv ℝ (flatDelWith J f) z a v =
      (2⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ f) z a v -
        Complex.I * fderiv ℝ (fderiv ℝ f) z a (stdComplexStructure ι v)) -
      (2⁻¹ : ℝ) • (Complex.I * fderiv ℝ f z (fderiv ℝ J z a v)) := by
  rw [(hasFDerivAt_flatDelWith hJ hf).fderiv]
  simp [hJz, TauCeti.complexLinearPart_apply]

/-- **The antilinear part of the derivative of the flat `∂`.** Let `J` be differentiable at `z`
with `J z = J₀` and let `f` be `C²` at `z`. The complex-antilinear part, for `J₀` on the source
and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the derivative of the flat `∂` of `f` at
`z` has norm at most `‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖`, for `∂̄f` the flat `∂̄` of `f` for `J`. -/
theorem norm_complexAntilinearPart_fderiv_flatDelWith_le {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : ContDiffAt ℝ 2 f z) :
    ‖complexAntilinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
        (fderiv ℝ (flatDelWith J f) z)‖ ≤
      ‖fderiv ℝ (flatDbarWith J f) z‖ + ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖ := by
  -- By the symmetry of `d²f_z`, the part of `d²f_z` that is antilinear in the first slot is read
  -- off the derivative of the flat `∂̄` with the slots exchanged, up to terms in `dJ_z` and `df_z`.
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp)
  have hδ := hasFDerivAt_flatDelWith hJ hdf
  -- The flat `∂̄` is `df - ∂`, so its derivative is `d²f` minus that of the flat `∂`.
  have hG (b u : StdSpace ι) : fderiv ℝ (flatDbarWith J f) z b u =
      fderiv ℝ (fderiv ℝ f) z b u - fderiv ℝ (flatDelWith J f) z b u := by
    rw [(hasFDerivAt_flatDbarWith hJ hdf).fderiv, hδ.fderiv, sub_apply, sub_apply]
  have hK (a v : StdSpace ι) := fderiv_flatDelWith_apply_of_eq hJ hJz hdf a v
  set K := fderiv ℝ (flatDelWith J f) z
  set G := fderiv ℝ (flatDbarWith J f) z
  set H := fderiv ℝ (fderiv ℝ f) z
  set L := fderiv ℝ f z
  set DJ := fderiv ℝ J z
  set J₀ := stdComplexStructure ι
  have hHs (x y : StdSpace ι) : H x y = H y x := hH x y
  refine opNorm_le_bound _ (by positivity) fun a ↦ opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [complexAntilinearPartContinuousLinearMap_smulIEquiv_eq]
  -- The antilinear part in `a` of `K a v`, written through `G` with the slots exchanged.
  have key : ((2⁻¹ : ℝ) • (K + Complex.I • K ∘L stdComplexStructureCLM ι)) a v =
      (2⁻¹ : ℝ) • (G v a - Complex.I * G (J₀ v) a) + (4⁻¹ : ℝ) • (-(Complex.I * L (DJ a v)) +
        L (DJ (J₀ a) v) - Complex.I * L (DJ v a) - L (DJ (J₀ v) a)) := by
    simp only [smul_apply, add_apply, comp_apply, stdComplexStructureCLM_apply, Complex.real_smul,
      smul_eq_mul]
    rw [hG, hG, hK a v, hK (J₀ a) v, hK v a, hK (J₀ v) a, hHs v a, hHs (J₀ v) a, hHs v (J₀ a),
      hHs (J₀ v) (J₀ a)]
    simp only [Complex.real_smul]
    push_cast
    linear_combination (4⁻¹ * (L (DJ (J₀ v) a) - L (DJ (J₀ a) v))) * Complex.I_sq
  rw [key]
  exact norm_half_smul_add_quarter_smul_le G DJ L a v

/-- **The antilinear part of the derivative of the coordinates of the flat `∂`.** Let `J` be
differentiable at `z` with `J z = J₀` and let `f` be `C²` at `z`. The complex-antilinear part, for
`J₀` on the source and multiplication by `i` on `EuclideanSpace ℂ ι`, of the derivative at `z` of
`w ↦ stdFrameCoords ι ℂ (∂f_w)`, the values of the flat `∂` of `f` for `J` on the vectors `e_i`,
has norm at most `√(card ι) * (‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖)`. -/
theorem norm_complexAntilinearPart_fderiv_stdFrameCoords_flatDelWith_le [DecidableEq ι]
    {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : ContDiffAt ℝ 2 f z) :
    ‖complexAntilinearPartContinuousLinearMap (stdComplexStructureCLM ι)
        (Complex.smulIEquiv (EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
        (fderiv ℝ (stdFrameCoords ι ℂ ∘ flatDelWith J f) z)‖ ≤
      √(Fintype.card ι) *
        (‖fderiv ℝ (flatDbarWith J f) z‖ + ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [((stdFrameCoords ι ℂ).hasFDerivAt.comp z
    (hasFDerivAt_flatDelWith hJ hdf).differentiableAt.hasFDerivAt).fderiv]
  -- Taking coordinates on the `e_i` commutes with multiplication by `i`.
  rw [(isComplexLinear_stdFrameCoords ι ℂ).complexAntilinearPartContinuousLinearMap_comp]
  refine (opNorm_comp_le _ _).trans ?_
  gcongr
  · exact norm_stdFrameCoords_le ι ℂ
  · exact norm_complexAntilinearPart_fderiv_flatDelWith_le hJ hJz hf

/-- **The complex-linear part of the derivative of the flat `∂` and that of `d²f_z`.** Let `J`
be differentiable at `z` with `J z = J₀` and let `df` be differentiable at `z`. At `(x, y)`, the
complex-linear part, for `J₀` and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the
derivative at `z` of the flat `∂` of `f` differs from the part of `d²f_z` that is complex linear
in both arguments (its complex-linear part in the first argument, and then that of each value in
the second) by at most `½ ‖dJ_z‖ ‖df_z‖ ‖x‖ ‖y‖`. -/
theorem norm_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le {f : StdSpace ι → ℂ}
    {z : StdSpace ι} (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (x y : StdSpace ι) :
    ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
          (fderiv ℝ (flatDelWith J f) z) x y -
        (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)).comp
          (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
            (fderiv ℝ (fderiv ℝ f) z)) x y‖ ≤
      2⁻¹ * ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖ * ‖x‖ * ‖y‖ := by
  rw [complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply,
    complexLinearPartContinuousLinearMap_smulIEquiv_eq]
  simp only [smul_apply, sub_apply, comp_apply, stdComplexStructureCLM_apply, Complex.real_smul,
    smul_eq_mul]
  rw [fderiv_flatDelWith_apply_of_eq hJ hJz hf x y,
    fderiv_flatDelWith_apply_of_eq hJ hJz hf (stdComplexStructure ι x) y]
  set H := fderiv ℝ (fderiv ℝ f) z
  set L := fderiv ℝ f z
  set DJ := fderiv ℝ J z
  set J₀ := stdComplexStructure ι
  -- The second derivative cancels; two terms in `dJ_z` remain.
  calc _ = ‖-(4⁻¹ * (Complex.I * L (DJ x y))) - 4⁻¹ * L (DJ (J₀ x) y)‖ := by
        congr 1
        simp only [Complex.real_smul]
        push_cast
        linear_combination (4⁻¹ * H (J₀ x) (J₀ y) + 4⁻¹ * L (DJ (J₀ x) y)) * Complex.I_sq
    _ ≤ 4⁻¹ * ‖L (DJ x y)‖ + 4⁻¹ * ‖L (DJ (J₀ x) y)‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp only [norm_neg, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, one_mul]
    _ ≤ _ := by
        have h₁ := L.le_opNorm_of_le (DJ.le_opNorm₂ x y)
        have h₂ := L.le_opNorm_of_le (DJ.le_opNorm₂ (J₀ x) y)
        rw [norm_stdComplexStructure] at h₂
        nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg L, norm_nonneg DJ]

/-- **The complex-linear part of the derivative of the flat `∂` is nearly symmetric.** Let `J` be
differentiable at `z` with `J z = J₀` and let `f` be `C²` at `z`. The complex-linear part, for
`J₀` on the source and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the derivative of the
flat `∂` of `f` at `z`, a real-bilinear form `K`, has `‖K a v - K v a‖ ≤ ‖dJ_z‖ ‖df_z‖ ‖a‖ ‖v‖`:
by the symmetry of `d²f_z`, only the terms in `dJ_z` fail to be symmetric. -/
theorem norm_complexLinearPart_fderiv_flatDelWith_apply_sub_le {f : StdSpace ι → ℂ}
    {z : StdSpace ι} (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : ContDiffAt ℝ 2 f z) (a v : StdSpace ι) :
    ‖complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
          (fderiv ℝ (flatDelWith J f) z) a v -
        complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
          (fderiv ℝ (flatDelWith J f) z) v a‖ ≤
      ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖ * ‖a‖ * ‖v‖ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp)
  have h₁ := norm_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le hJ hJz hdf a v
  have h₂ := norm_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le hJ hJz hdf v a
  set K := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
    (fderiv ℝ (flatDelWith J f) z)
  set B := (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)).comp
    (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
      (fderiv ℝ (fderiv ℝ f) z))
  have hB : B v a = B a v :=
    complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply_comm _ hH v a
  calc _ = ‖(K a v - B a v) - (K v a - B v a)‖ := by rw [hB]; abel_nf
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- **The second derivative and its part that is complex linear in both arguments.** Let `J` be
differentiable at `z` with `J z = J₀` and let `f` be `C²` at `z`. At `(x, y)`, `d²f_z` differs
from its part that is complex linear in both arguments, for `J₀` and multiplication by `i` (its
complex-linear part in the first argument, and then that of each value in the second), by at most
`(2 ‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖) ‖x‖ ‖y‖`, for `∂̄f` the flat `∂̄` of `f` for `J`. -/
theorem norm_fderiv_fderiv_apply_sub_complexLinearPart_le {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : ContDiffAt ℝ 2 f z) (x y : StdSpace ι) :
    ‖fderiv ℝ (fderiv ℝ f) z x y -
        (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)).comp
          (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
            (fderiv ℝ (fderiv ℝ f) z)) x y‖ ≤
      (2 * ‖fderiv ℝ (flatDbarWith J f) z‖ + ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖) * ‖x‖ * ‖y‖ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp)
  -- The flat `∂̄` is `df - ∂`, so its derivative is `d²f` minus that of the flat `∂`.
  have hG (b u : StdSpace ι) : fderiv ℝ (flatDbarWith J f) z b u =
      fderiv ℝ (fderiv ℝ f) z b u - fderiv ℝ (flatDelWith J f) z b u := by
    rw [(hasFDerivAt_flatDbarWith hJ hdf).fderiv, (hasFDerivAt_flatDelWith hJ hdf).fderiv,
      sub_apply, sub_apply]
  have hK (a v : StdSpace ι) := fderiv_flatDelWith_apply_of_eq hJ hJz hdf a v
  rw [complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply]
  simp only [stdComplexStructureCLM_apply]
  set G := fderiv ℝ (flatDbarWith J f) z
  set H := fderiv ℝ (fderiv ℝ f) z
  set L := fderiv ℝ f z
  set DJ := fderiv ℝ J z
  set J₀ := stdComplexStructure ι
  have hHs (a v : StdSpace ι) : H a v = H v a := hH a v
  -- By the symmetry of `d²f_z`, the difference is read off the derivative of the flat `∂̄`.
  have h : H x y - (4⁻¹ : ℝ) • (H x y - Complex.I • H (J₀ x) y - Complex.I • H x (J₀ y) -
        H (J₀ x) (J₀ y)) = 2⁻¹ * G x y + G y x - 2⁻¹ * (Complex.I * G (J₀ x) y) -
      4⁻¹ * (Complex.I * L (DJ x y)) - 2⁻¹ * (Complex.I * L (DJ y x)) -
        4⁻¹ * L (DJ (J₀ x) y) := by
    rw [hG, hG, hG, hK x y, hK y x, hK (J₀ x) y, hHs y x, hHs y (J₀ x)]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (4⁻¹ * (H (J₀ x) (J₀ y) + L (DJ (J₀ x) y))) * Complex.I_sq
  have h₁ := G.le_opNorm₂ x y
  have h₂ := G.le_opNorm₂ y x
  have h₃ := G.le_opNorm₂ (J₀ x) y
  have h₄ := L.le_opNorm_of_le (DJ.le_opNorm₂ x y)
  have h₅ := L.le_opNorm_of_le (DJ.le_opNorm₂ y x)
  have h₆ := L.le_opNorm_of_le (DJ.le_opNorm₂ (J₀ x) y)
  rw [norm_stdComplexStructure] at h₃ h₆
  rw [h]
  calc _ ≤ 2⁻¹ * ‖G x y‖ + ‖G y x‖ + 2⁻¹ * ‖G (J₀ x) y‖ + 4⁻¹ * ‖L (DJ x y)‖ +
        2⁻¹ * ‖L (DJ y x)‖ + 4⁻¹ * ‖L (DJ (J₀ x) y)‖ := by
        grw [norm_sub_le, norm_sub_le, norm_sub_le, norm_sub_le, norm_add_le]
        simp only [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, one_mul, le_refl]
    _ ≤ _ := by nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg L, norm_nonneg DJ]
/-- **The complex-linear part of the derivative of the flat `∂` in complex coordinates.** Let `J`
be differentiable at `z` with `J z = J₀` and let `df` be differentiable at `z`. Write `CLK` for
the complex-linear part, for `J₀` and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the
derivative at `z` of the flat `∂` of `f`, and `B` for the part of `d²f_z` that is complex linear in
both arguments. Then `∑ᵢ (w x)ᵢ CLK y e_i`, for `w = (complexToRealEuclidean ι).symm` and
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`, differs from `B y x` by at
most `card ι * (½ ‖dJ_z‖ ‖df_z‖ ‖x‖ ‖y‖)`. -/
theorem norm_sum_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le [DecidableEq ι]
    {f : StdSpace ι → ℂ} {z : StdSpace ι} (hJ : DifferentiableAt ℝ J z)
    (hJz : J z = stdComplexStructureCLM ι) (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (x y : StdSpace ι) :
    ‖∑ i, (complexToRealEuclidean ι).symm x i *
          complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
            (fderiv ℝ (flatDelWith J f) z) y
            (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) -
        (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
          (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)).comp
          (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
            (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
            (fderiv ℝ (fderiv ℝ f) z)) y x‖ ≤
      Fintype.card ι * (2⁻¹ * ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖ * ‖x‖ * ‖y‖) := by
  have hCLB := norm_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le hJ hJz hf
  -- The value of `B` at `y` is complex linear, so it is expanded on the `e_i`.
  have hB := isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap
    stdComplexStructureCLM_comp_self (complexLinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
      (fderiv ℝ (fderiv ℝ f) z) y)
  rw [coe_stdComplexStructureCLM] at hB
  have hBsum := apply_eq_sum_complexToRealEuclidean_symm_smul_of_isComplexLinear hB x
  simp only [coe_coe, smul_eq_mul] at hBsum
  rw [comp_apply, hBsum, ← Finset.sum_sub_distrib]
  simp only [← comp_apply (g := complexLinearPartContinuousLinearMap _ _), ← mul_sub]
  set E := ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : ι, 2⁻¹ * E * ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul]
        have h := hCLB y (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))
        rw [norm_complexToRealEuclideanIsometry_single_one, mul_one, mul_assoc (2⁻¹ : ℝ)] at h
        calc _ ≤ ‖x‖ * (2⁻¹ * E * ‖y‖) := by
              gcongr
              exact norm_complexToRealEuclidean_symm_apply_le x i
          _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [E]
      ring

/-- **The second derivative where `J` is standard, through the complex Hessian.** Let `J` be
differentiable at `z` with `J z = J₀` and let `f` be `C²` at `z`. Let `M` be the complex matrix
whose entry `(i, j)` is the value at `(e_j, e_i)`, for
`e_l = complexToRealEuclideanIsometry ι (EuclideanSpace.single l 1)`, of the complex-linear part,
for `J₀` and multiplication by `i` on `StdSpace ι →L[ℝ] ℂ`, of the derivative at `z` of the flat
`∂` of `f`, and let `β a v = Matrix.toLinearMap₂' ℂ M (w a) (w v)`, for
`w = (complexToRealEuclidean ι).symm`. Then `d²f_z a v` differs from `½ (β a v + β v a)` by at
most `(2 + card ι) * (‖d(∂̄f)_z‖ + ‖dJ_z‖ ‖df_z‖) * ‖a‖ * ‖v‖`, for `∂̄f` the flat `∂̄` of `f`
for `J`. -/
theorem norm_fderiv_fderiv_apply_sub_toLinearMap₂'_le [DecidableEq ι] {f : StdSpace ι → ℂ}
    {z : StdSpace ι} (hJ : DifferentiableAt ℝ J z) (hJz : J z = stdComplexStructureCLM ι)
    (hf : ContDiffAt ℝ 2 f z) {M : Matrix ι ι ℂ}
    (hM : ∀ i j, M i j = complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
      (fderiv ℝ (flatDelWith J f) z)
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1))
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))) (a v : StdSpace ι) :
    ‖fderiv ℝ (fderiv ℝ f) z a v - 2⁻¹ *
        (Matrix.toLinearMap₂' ℂ M ((complexToRealEuclidean ι).symm a)
            ((complexToRealEuclidean ι).symm v) +
          Matrix.toLinearMap₂' ℂ M ((complexToRealEuclidean ι).symm v)
            ((complexToRealEuclidean ι).symm a))‖ ≤
      (2 + Fintype.card ι) *
        (‖fderiv ℝ (flatDbarWith J f) z‖ + ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖) * ‖a‖ * ‖v‖ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hH : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp)
  have hHB := norm_fderiv_fderiv_apply_sub_complexLinearPart_le hJ hJz hf
  have hβB := norm_sum_complexLinearPart_fderiv_flatDelWith_sub_complexLinearPart_le hJ hJz hdf
  have hMeq : M = Matrix.of fun i j ↦ complexLinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
      (fderiv ℝ (flatDelWith J f) z)
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single j 1))
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := Matrix.ext hM
  -- The complex-linear part of `d(∂f)_z` is complex linear in its first argument.
  have hCLK := isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap
    stdComplexStructureCLM_comp_self (fderiv ℝ (flatDelWith J f) z)
  rw [coe_stdComplexStructureCLM] at hCLK
  rw [hMeq, toLinearMap₂'_complexToRealEuclidean_symm_of_isComplexLinear hCLK,
    toLinearMap₂'_complexToRealEuclidean_symm_of_isComplexLinear hCLK]
  set CLK := complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
    (fderiv ℝ (flatDelWith J f) z)
  set B := (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)).comp
    (complexLinearPartContinuousLinearMap (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (StdSpace ι →L[ℝ] ℂ) : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] _)
      (fderiv ℝ (fderiv ℝ f) z))
  set G := fderiv ℝ (flatDbarWith J f) z
  set H := fderiv ℝ (fderiv ℝ f) z
  set E := ‖fderiv ℝ J z‖ * ‖fderiv ℝ f z‖
  set w := (complexToRealEuclidean ι).symm
  set e : ι → StdSpace ι := fun i ↦ complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)
  -- Split along `B`, with `d²f_z v a = d²f_z a v`.
  have h : H a v - 2⁻¹ * (∑ i, w a i * CLK v (e i) + ∑ i, w v i * CLK a (e i)) =
      2⁻¹ * (H a v - B a v) + 2⁻¹ * (H v a - B v a) -
        2⁻¹ * (∑ i, w a i * CLK v (e i) - B v a) - 2⁻¹ * (∑ i, w v i * CLK a (e i) - B a v) := by
    rw [show H v a = H a v from hH v a]
    ring
  have h₁ := hHB a v
  have h₂ := hHB v a
  have h₃ := hβB a v
  have h₄ := hβB v a
  simp only [mul_assoc (2⁻¹ : ℝ) (‖fderiv ℝ J z‖)] at h₃ h₄
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP : 0 ≤ ‖a‖ * ‖v‖ := by positivity
  have hG₀ : 0 ≤ ‖G‖ := by positivity
  have hE₀ : 0 ≤ E := by positivity
  rw [h]
  calc _ ≤ 2⁻¹ * ‖H a v - B a v‖ + 2⁻¹ * ‖H v a - B v a‖ +
        2⁻¹ * ‖∑ i, w a i * CLK v (e i) - B v a‖ + 2⁻¹ * ‖∑ i, w v i * CLK a (e i) - B a v‖ := by
        grw [norm_sub_le, norm_sub_le, norm_add_le]
        simp only [norm_mul, norm_inv, Complex.norm_ofNat, le_refl]
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hn hG₀) hP, mul_nonneg (mul_nonneg hn hE₀) hP,
        mul_nonneg hG₀ hP, mul_nonneg hE₀ hP]

/-- **Jets of the flat `∂`.** At a point `z` where `J` is `C^r` and `f` is `C^(r + 1)`, the
`r`-jet norm at `z` of the flat `∂` of `f` for `J` is at most `2 ^ r` times the `(r + 1)`-jet norm
of `f` at `z` times `max 1 (jetNormAt ℝ r J z)`. -/
theorem jetNormAt_flatDelWith_le {r : ℕ} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : ContDiffAt ℝ r J z) (hf : ContDiffAt ℝ (r + 1 : ℕ) f z) :
    jetNormAt ℝ r (flatDelWith J f) z ≤
      2 ^ r * jetNormAt ℝ (r + 1) f z * max 1 (jetNormAt ℝ r J z) := by
  set B := compL ℝ (StdSpace ι) (StdSpace ι) ℂ
  -- The flat `∂` is `½ (df - i (df ∘ J))`, and `(ℓ, A) ↦ ℓ ∘ A` is bilinear.
  have heq : flatDelWith J f =
      (2⁻¹ : ℝ) • (fderiv ℝ f + (-Complex.I) • fun w ↦ B (fderiv ℝ f w) (J w)) := by
    funext w
    ext v
    simp [flatDelWith_apply, B, sub_eq_add_neg]
  have hf' : ContDiffAt ℝ ((r : ℕ∞) + 1) f z := by exact_mod_cast hf
  have hd : ContDiffAt ℝ r (fderiv ℝ f) z := hf'.fderiv_right le_rfl
  have hc : ContDiffAt ℝ r (fun w ↦ B (fderiv ℝ f w) (J w)) z :=
    (contDiffAt_const.clm_apply hd).clm_apply hJ
  set F := jetNormAt ℝ (r + 1) f z
  set M := max 1 (jetNormAt ℝ r J z)
  have hdF : jetNormAt ℝ r (fderiv ℝ f) z ≤ F := jetNormAt_fderiv_le r f z
  have hF : 0 ≤ F := jetNormAt_nonneg _ _ _
  have hM : 1 ≤ M := le_max_left _ _
  have hJM : jetNormAt ℝ r J z ≤ M := le_max_right _ _
  have h2 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hB : jetNormAt ℝ r (fun w ↦ B (fderiv ℝ f w) (J w)) z ≤ 2 ^ r * F * M := by
    refine (jetNormAt_bilinear_le B hd hJ).trans (le_of_le_of_eq (b := 2 ^ r * 1 * F * M) ?_
      (by ring))
    have := jetNormAt_nonneg (𝕜 := ℝ) r J z
    have := jetNormAt_nonneg (𝕜 := ℝ) r (fderiv ℝ f) z
    gcongr
    exact norm_compL_le ℝ _ _ _
  rw [heq, jetNormAt_smul]
  refine (mul_le_mul_of_nonneg_left (jetNormAt_add_le hd (g := (-Complex.I) • _)
    (hc.const_smul (-Complex.I)))
    (norm_nonneg _)).trans ?_
  rw [jetNormAt_smul, norm_neg, Complex.norm_I, one_mul, Real.norm_of_nonneg (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hM hF, mul_le_mul_of_nonneg_right h2 (mul_nonneg hF
    (zero_le_one.trans hM))]

/-! ### The model `∂̄` for a field of structures -/

/-- The **model `∂̄`** of a complex function `f` on `StdSpace ι` at `z`, for a field `J` of
real-linear endomorphisms of `StdSpace ι`: Tau Ceti's complex-antilinear part of the model
connection `SymplecticGeometry.modelConnection f z`, for `J z` and multiplication by `i` on `ℂ`. -/
noncomputable def modelDbarWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  complexAntilinearPartContinuousLinearMap (J z)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (modelConnection f z)

theorem modelDbarWith_def (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z : StdSpace ι) :
    modelDbarWith J f z = complexAntilinearPartContinuousLinearMap (J z)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (modelConnection f z) :=
  (rfl)

theorem modelDbarWith_apply (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z v : StdSpace ι) :
    modelDbarWith J f z v =
      (2⁻¹ : ℝ) • (modelConnection f z v + Complex.I * modelConnection f z (J z v)) := by
  simp only [modelDbarWith_def, complexAntilinearPartContinuousLinearMap_apply_apply,
    TauCeti.complexAntilinearPart_apply, coe_coe, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, smul_eq_mul]

/-- As a real-linear map, the model `∂̄` of `f` at `z` for `J` is Tau Ceti's complex-antilinear
part `TauCeti.complexAntilinearPart` of the model connection of `f` at `z`, for `J z` and
multiplication by `i`. -/
theorem toLinearMap_modelDbarWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (modelDbarWith J f z : StdSpace ι →ₗ[ℝ] ℂ) =
      complexAntilinearPart (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [modelDbarWith_def, toLinearMap_complexAntilinearPartContinuousLinearMap_smulIEquiv_apply]

/-- The model `∂̄` of `f` at `z` for `J`, evaluated on `v`, is Tau Ceti's complex-antilinear part
`TauCeti.complexAntilinearPart` of the model connection of `f` at `z`, for `J z` and
multiplication by `i`, evaluated on `v`. -/
theorem modelDbarWith_apply_eq_complexAntilinearPart
    (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelDbarWith J f z v =
      complexAntilinearPart (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) v := by
  rw [← toLinearMap_modelDbarWith, ContinuousLinearMap.coe_coe]

/-- **Change of structure in the model `∂̄`.** For two fields `J` and `J'` of real-linear
endomorphisms of `StdSpace ι`, the model `∂̄` of `f` for `J` at `z` is that for `J'` plus
`(i / 2) L ∘ (J z - J' z)`, for `L` the model connection of `f` at `z`. -/
theorem modelDbarWith_eq_add (J J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbarWith J f z = modelDbarWith J' f z +
      (((2⁻¹ : ℂ) * Complex.I) • modelConnection f z).comp (J z - J' z) := by
  ext v
  rw [add_apply, modelDbarWith_apply, modelDbarWith_apply, comp_apply, sub_apply, map_sub,
    smul_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The model `∂̄` is additive on functions differentiable at `z`. -/
theorem modelDbarWith_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelDbarWith J (f + g) z = modelDbarWith J f z + modelDbarWith J g z := by
  rw [modelDbarWith_def, modelConnection_add hf hg, map_add, modelDbarWith_def, modelDbarWith_def]

@[simp]
theorem modelDbarWith_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbarWith J (-f) z = -modelDbarWith J f z := by
  rw [modelDbarWith_def, modelConnection_neg, map_neg, modelDbarWith_def]

/-- The model `∂̄` commutes with complex scalars. -/
@[simp]
theorem modelDbarWith_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDbarWith J (c • f) z = c • modelDbarWith J f z := by
  ext v
  simp only [modelDbarWith_apply, modelConnection_smul, smul_apply, smul_eq_mul,
    Complex.real_smul]
  ring

@[simp]
theorem modelDbarWith_zero (z : StdSpace ι) : modelDbarWith J (0 : StdSpace ι → ℂ) z = 0 := by
  rw [modelDbarWith_def, modelConnection_zero, map_zero]

/-- The **Leibniz rule for the model `∂̄`**: for `f` and `g` differentiable at `z`, the model
`∂̄` of `f * g` at `z` is `f z` times the model `∂̄` of `g` plus `g z` times the flat `∂̄` of
`f`. -/
theorem modelDbarWith_mul {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelDbarWith J (fun y ↦ f y * g y) z =
      f z • modelDbarWith J g z + g z • flatDbarWith J f z := by
  ext v
  simp only [modelDbarWith_apply, flatDbarWith_apply, modelConnection_mul hf hg, add_apply,
    smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- The model `∂̄` at `z` depends only on the germ of `f` at `z`. -/
theorem modelDbarWith_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelDbarWith J f z = modelDbarWith J g z := by
  rw [modelDbarWith_def, modelDbarWith_def, modelConnection_congr_of_eventuallyEq h]

/-- Functions with the same germ at `z` have model `∂̄` with the same germ at `z`. -/
theorem modelDbarWith_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelDbarWith J f =ᶠ[𝓝 z] modelDbarWith J g :=
  h.eventually_nhds.mono fun _ hw ↦ modelDbarWith_congr_of_eventuallyEq hw

/-- The model `∂̄` of `f` is `C^n` at a point where `f` is `C^(n + 1)` and `J` is `C^n`. -/
theorem contDiffAt_modelDbarWith {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : ContDiffAt ℝ n J z) (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (modelDbarWith J f) z :=
  hJ.complexAntilinearPartContinuousLinearMap _ (contDiffAt_modelConnection hf)

/-- **Jets of a change of structure in the model `∂̄`.** For every order `r` there is a constant
`C ≥ 0` such that, for all fields `J` and `J'` of real-linear endomorphisms of `StdSpace ι`, every
`f` and every point `z` where `f` is `C^(r + 1)` and `J` and `J'` are `C^r`, the `r`-jet norm at
`z` of the difference of the model `∂̄` of `f` for `J` and for `J'` is at most `C * (1 + ‖z‖)`
times the `r`-jet norm of `J - J'` and the `(r + 1)`-jet norm of `f`. -/
theorem exists_jetNormAt_modelDbarWith_sub_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
      {z : StdSpace ι}, ContDiffAt ℝ (r + 1 : ℕ) f z → ContDiffAt ℝ r J z → ContDiffAt ℝ r J' z →
      jetNormAt ℝ r (fun w ↦ modelDbarWith J f w - modelDbarWith J' f w) z ≤
        C * (1 + ‖z‖) * jetNormAt ℝ r (fun w ↦ J w - J' w) z * jetNormAt ℝ (r + 1) f z := by
  set c : ℂ := (2⁻¹ : ℂ) * Complex.I
  -- Instance search does not find the operator norm on this space of bilinear maps unaided.
  let : NormedAddCommGroup ((StdSpace ι →L[ℝ] StdSpace ι) →L[ℝ] StdSpace ι →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((StdSpace ι →L[ℝ] StdSpace ι) →L[ℝ] StdSpace ι →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedSpace
  set B := compL ℝ (StdSpace ι) (StdSpace ι) ℂ
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelConnection_le (ι := ι) r
  refine ⟨2 ^ r * ‖B‖ * ‖c‖ * A, by positivity, fun J J' f z hf hJ hJ' ↦ ?_⟩
  -- The difference is bilinear in `c • L` and `J - J'`, for `L` the model connection of `f`.
  have heq : (fun w ↦ modelDbarWith J f w - modelDbarWith J' f w) =
      fun w ↦ B ((c • modelConnection f) w) (J w - J' w) := by
    funext w
    rw [modelDbarWith_eq_add J J', add_sub_cancel_left, compL_apply, Pi.smul_apply]
  have hf' : ContDiffAt ℝ (r + 1) f z := by exact_mod_cast hf
  have hT := jetNormAt_bilinear_le B (f := c • modelConnection f)
    ((contDiffAt_modelConnection hf').const_smul c) (hJ.sub hJ')
  rw [jetNormAt_smul] at hT
  rw [heq]
  refine hT.trans ?_
  have : 0 ≤ ‖B‖ := opNorm_nonneg B
  have : 0 ≤ jetNormAt ℝ r (fun w ↦ J w - J' w) z := jetNormAt_nonneg _ _ _
  have : 0 ≤ jetNormAt ℝ (r + 1) f z := jetNormAt_nonneg _ _ _
  calc 2 ^ r * ‖B‖ * (‖c‖ * jetNormAt ℝ r (modelConnection f) z) *
        jetNormAt ℝ r (fun w ↦ J w - J' w) z
      ≤ 2 ^ r * ‖B‖ * (‖c‖ * (A * (1 + ‖z‖) * jetNormAt ℝ (r + 1) f z)) *
          jetNormAt ℝ r (fun w ↦ J w - J' w) z := by
        gcongr
        exact hA f hf
    _ = _ := by ring

/-- For the zero field of endomorphisms, the model `∂̄` is half the model connection. -/
@[simp]
theorem modelDbarWith_zero_left (f : StdSpace ι → ℂ) :
    modelDbarWith 0 f = (2⁻¹ : ℂ) • modelConnection f := by
  ext z v
  simp only [modelDbarWith_apply, Pi.zero_apply, zero_apply, map_zero, mul_zero, add_zero,
    Pi.smul_apply, smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- **Jets of the model `∂̄`.** For every order `r` there is a constant `C ≥ 0` such that, for
every field `J` of real-linear endomorphisms of `StdSpace ι`, every `f` and every point `z` where
`f` is `C^(r + 1)` and `J` is `C^r`, the `r`-jet norm at `z` of the model `∂̄` of `f` for `J` is
at most `C * (1 + ‖z‖)` times `max 1 (jetNormAt ℝ r J z)` and the `(r + 1)`-jet norm of `f`. -/
theorem exists_jetNormAt_modelDbarWith_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
      {z : StdSpace ι}, ContDiffAt ℝ (r + 1 : ℕ) f z → ContDiffAt ℝ r J z →
      jetNormAt ℝ r (modelDbarWith J f) z ≤
        C * (1 + ‖z‖) * max 1 (jetNormAt ℝ r J z) * jetNormAt ℝ (r + 1) f z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelConnection_le (ι := ι) r
  obtain ⟨B, hB0, hB⟩ := exists_jetNormAt_modelDbarWith_sub_le (ι := ι) r
  refine ⟨B + A, by positivity, fun J f z hf hJ ↦ ?_⟩
  set J₀ : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι := 0
  have hf' : ContDiffAt ℝ (r + 1) f z := by exact_mod_cast hf
  have hJ₀ : ContDiffAt ℝ r J₀ z := contDiffAt_const
  -- Compare with the zero field, for which the model `∂̄` is half the model connection.
  have hsplit : modelDbarWith J f =
      (fun w ↦ modelDbarWith J f w - modelDbarWith J₀ f w) + modelDbarWith J₀ f := by
    funext w
    simp
  have hd := hB J J₀ f hf hJ hJ₀
  have h0 : jetNormAt ℝ r (modelDbarWith J₀ f) z ≤ A * (1 + ‖z‖) * jetNormAt ℝ (r + 1) f z := by
    rw [modelDbarWith_zero_left, jetNormAt_smul]
    have := hA f hf
    have : 0 ≤ jetNormAt ℝ r (modelConnection f) z := jetNormAt_nonneg _ _ _
    have : ‖(2⁻¹ : ℂ)‖ ≤ 1 := by norm_num
    nlinarith
  have hJJ : jetNormAt ℝ r (fun w ↦ J w - J₀ w) z = jetNormAt ℝ r J z := by
    simp only [J₀, Pi.zero_apply, sub_zero]
  rw [hJJ] at hd
  rw [hsplit]
  refine (jetNormAt_add_le ((contDiffAt_modelDbarWith hJ hf').sub
    (contDiffAt_modelDbarWith hJ₀ hf')) (contDiffAt_modelDbarWith hJ₀ hf')).trans ?_
  have : 0 ≤ jetNormAt ℝ (r + 1) f z := jetNormAt_nonneg _ _ _
  have : 0 ≤ 1 + ‖z‖ := by positivity
  have hm1 : 1 ≤ max 1 (jetNormAt ℝ r J z) := le_max_left _ _
  calc _ ≤ B * (1 + ‖z‖) * jetNormAt ℝ r J z * jetNormAt ℝ (r + 1) f z +
        A * (1 + ‖z‖) * jetNormAt ℝ (r + 1) f z := add_le_add hd h0
    _ ≤ B * (1 + ‖z‖) * max 1 (jetNormAt ℝ r J z) * jetNormAt ℝ (r + 1) f z +
        A * (1 + ‖z‖) * max 1 (jetNormAt ℝ r J z) * jetNormAt ℝ (r + 1) f z := by
      have : 0 ≤ A * (1 + ‖z‖) * jetNormAt ℝ (r + 1) f z := by positivity
      refine add_le_add ?_ (by nlinarith)
      gcongr; exact le_max_right _ _
    _ = _ := by ring

/-! ### The model `∂` for a field of structures -/

/-- The **model `∂`** of a complex function `f` on `StdSpace ι` at `z`, for a field `J` of
real-linear endomorphisms of `StdSpace ι`: Tau Ceti's complex-linear part of the model connection
`SymplecticGeometry.modelConnection f z`, for `J z` and multiplication by `i` on `ℂ`. It is the
`(1,0)` counterpart of `SymplecticGeometry.modelDbarWith`. -/
noncomputable def modelDelWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  complexLinearPartContinuousLinearMap (J z)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (modelConnection f z)

theorem modelDelWith_def (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z : StdSpace ι) :
    modelDelWith J f z = complexLinearPartContinuousLinearMap (J z)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (modelConnection f z) :=
  (rfl)

/-- As a real-linear map, the model `∂` of `f` at `z` for `J` is Tau Ceti's complex-linear part
`TauCeti.complexLinearPart` of the model connection of `f` at `z`, for `J z` and multiplication
by `i`. -/
theorem toLinearMap_modelDelWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    (modelDelWith J f z : StdSpace ι →ₗ[ℝ] ℂ) =
      complexLinearPart (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [modelDelWith_def, toLinearMap_complexLinearPartContinuousLinearMap_smulIEquiv_apply]

/-- The model `∂` of `f` at `z` for `J`, evaluated on `v`, is Tau Ceti's complex-linear part
`TauCeti.complexLinearPart` of the model connection of `f` at `z`, for `J z` and multiplication
by `i`, evaluated on `v`. -/
theorem modelDelWith_apply_eq_complexLinearPart (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z v : StdSpace ι) :
    modelDelWith J f z v =
      complexLinearPart (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (modelConnection f z : StdSpace ι →ₗ[ℝ] ℂ) v := by
  rw [← toLinearMap_modelDelWith, ContinuousLinearMap.coe_coe]

theorem modelDelWith_apply (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
    (z v : StdSpace ι) :
    modelDelWith J f z v =
      (2⁻¹ : ℝ) • (modelConnection f z v - Complex.I * modelConnection f z (J z v)) := by
  simp only [modelDelWith_def, complexLinearPartContinuousLinearMap_apply_apply,
    TauCeti.complexLinearPart_apply, coe_coe, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, smul_eq_mul]

/-- Where `J z` squares to `-1`, the model `∂` of `f` at `z` is complex linear for `J z`:
precomposing it with `J z` multiplies it by `i`. -/
theorem modelDelWith_comp_eq_I_smul {J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι}
    {z : StdSpace ι} (hJ : J z ∘L J z = -1) (f : StdSpace ι → ℂ) :
    (modelDelWith J f z).comp (J z) = Complex.I • modelDelWith J f z := by
  rw [modelDelWith_def]
  exact complexLinearPartContinuousLinearMap_smulIEquiv_comp_eq_I_smul hJ _

/-- Where `J z` squares to `-1`, the model `∂` of `f` at `z` is complex linear for `J z` and
multiplication by `i` on `ℂ`. -/
theorem isComplexLinear_modelDelWith {J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι}
    {z : StdSpace ι} (hJ : J z ∘L J z = -1) (f : StdSpace ι → ℂ) :
    IsComplexLinear (J z : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (modelDelWith J f z : StdSpace ι →ₗ[ℝ] ℂ) := by
  rw [modelDelWith_def]
  exact isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap hJ _

section ComplexLinearField

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- If a field `ℓ` of real-linear maps is complex linear for a field `J` of endomorphisms near
`z`, that is `ℓ p ∘L J p = i • ℓ p`, and both are differentiable at `z`, then the derivative of
`ℓ` at `z` in the direction `b` fails to be complex linear for `J z` by `-(ℓ z ∘L dJ_z b)`. -/
theorem fderiv_apply_comp_sub_I_smul_eq_neg_comp_fderiv_apply {ℓ : E → F →L[ℝ] W}
    {J : E → F →L[ℝ] F} {z : E} (hℓ : DifferentiableAt ℝ ℓ z) (hJ : DifferentiableAt ℝ J z)
    (h : (fun p ↦ (ℓ p).comp (J p)) =ᶠ[𝓝 z] Complex.I • ℓ) (b : E) :
    fderiv ℝ ℓ z b ∘L J z - Complex.I • fderiv ℝ ℓ z b = -((ℓ z).comp (fderiv ℝ J z b)) := by
  have hder : fderiv ℝ (fun p ↦ (ℓ p).comp (J p)) z b = fderiv ℝ (Complex.I • ℓ) z b := by
    rw [h.fderiv_eq]
  rw [fderiv_clm_comp hℓ hJ, (hℓ.hasFDerivAt.const_smul Complex.I).fderiv] at hder
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, smul_apply] at hder
  rw [← hder]
  abel

/-- If a field `ℓ` of real-linear maps is complex linear for a field `J` of endomorphisms near
`z`, and both are differentiable at `z`, then the derivative of `ℓ` at `z` in the direction `b`
fails to be complex linear for `J z` by at most `‖ℓ z‖ * ‖dJ_z‖ * ‖b‖` in operator norm. -/
theorem norm_fderiv_apply_comp_sub_I_smul_le {ℓ : E → F →L[ℝ] W} {J : E → F →L[ℝ] F} {z : E}
    (hℓ : DifferentiableAt ℝ ℓ z) (hJ : DifferentiableAt ℝ J z)
    (h : (fun p ↦ (ℓ p).comp (J p)) =ᶠ[𝓝 z] Complex.I • ℓ) (b : E) :
    ‖fderiv ℝ ℓ z b ∘L J z - Complex.I • fderiv ℝ ℓ z b‖ ≤ ‖ℓ z‖ * ‖fderiv ℝ J z‖ * ‖b‖ := by
  rw [fderiv_apply_comp_sub_I_smul_eq_neg_comp_fderiv_apply hℓ hJ h, norm_neg, mul_assoc]
  exact (opNorm_comp_le _ _).trans (by gcongr; exact le_opNorm _ _)

end ComplexLinearField

/-- The model connection of `f` at `z` is the sum of its model `∂` and its model `∂̄`, for the
same field of structures. -/
theorem modelDelWith_add_modelDbarWith (J : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDelWith J f z + modelDbarWith J f z = modelConnection f z :=
  complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply _ _ _

/-- **Change of structure in the model `∂`.** For two fields `J` and `J'` of real-linear
endomorphisms of `StdSpace ι`, the model `∂` of `f` for `J` at `z` is that for `J'` minus
`(i / 2) L ∘ (J z - J' z)`, for `L` the model connection of `f` at `z`. It is the `(1,0)`
counterpart of `SymplecticGeometry.modelDbarWith_eq_add`. -/
theorem modelDelWith_eq_sub (J J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι)
    (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDelWith J f z = modelDelWith J' f z -
      (((2⁻¹ : ℂ) * Complex.I) • modelConnection f z).comp (J z - J' z) := by
  rw [eq_sub_of_add_eq (modelDelWith_add_modelDbarWith J f z),
    eq_sub_of_add_eq (modelDelWith_add_modelDbarWith J' f z), modelDbarWith_eq_add J J' f z]
  abel

/-- The model `∂` is additive on functions differentiable at `z`. -/
theorem modelDelWith_add {f g : StdSpace ι → ℂ} {z : StdSpace ι} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    modelDelWith J (f + g) z = modelDelWith J f z + modelDelWith J g z := by
  rw [modelDelWith_def, modelConnection_add hf hg, map_add, modelDelWith_def, modelDelWith_def]

@[simp]
theorem modelDelWith_neg (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDelWith J (-f) z = -modelDelWith J f z := by
  rw [modelDelWith_def, modelConnection_neg, map_neg, modelDelWith_def]

/-- The model `∂` commutes with complex scalars. -/
@[simp]
theorem modelDelWith_smul (c : ℂ) (f : StdSpace ι → ℂ) (z : StdSpace ι) :
    modelDelWith J (c • f) z = c • modelDelWith J f z := by
  ext v
  simp only [modelDelWith_apply, modelConnection_smul, smul_apply, smul_eq_mul,
    Complex.real_smul]
  ring

@[simp]
theorem modelDelWith_zero (z : StdSpace ι) : modelDelWith J (0 : StdSpace ι → ℂ) z = 0 := by
  rw [modelDelWith_def, modelConnection_zero, map_zero]

/-- The model `∂` at `z` depends only on the germ of `f` at `z`. -/
theorem modelDelWith_congr_of_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelDelWith J f z = modelDelWith J g z := by
  rw [modelDelWith_def, modelDelWith_def, modelConnection_congr_of_eventuallyEq h]

/-- Functions with the same germ at `z` have model `∂` with the same germ at `z`. -/
theorem modelDelWith_eventuallyEq {f g : StdSpace ι → ℂ} {z : StdSpace ι}
    (h : f =ᶠ[𝓝 z] g) : modelDelWith J f =ᶠ[𝓝 z] modelDelWith J g :=
  h.eventually_nhds.mono fun _ hw ↦ modelDelWith_congr_of_eventuallyEq hw

/-- The model `∂` of `f` is `C^n` at a point where `f` is `C^(n + 1)` and `J` is `C^n`. -/
theorem contDiffAt_modelDelWith {n : ℕ∞} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : ContDiffAt ℝ n J z) (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (modelDelWith J f) z :=
  hJ.complexLinearPartContinuousLinearMap _ (contDiffAt_modelConnection hf)

/-- **Jets of a change of structure in the model `∂`.** For every order `r` there is a constant
`C ≥ 0` such that, for all fields `J` and `J'` of real-linear endomorphisms of `StdSpace ι`, every
`f` and every point `z` where `f` is `C^(r + 1)` and `J` and `J'` are `C^r`, the `r`-jet norm at
`z` of the difference of the model `∂` of `f` for `J` and for `J'` is at most `C * (1 + ‖z‖)`
times the `r`-jet norm of `J - J'` and the `(r + 1)`-jet norm of `f`. -/
theorem exists_jetNormAt_modelDelWith_sub_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι) (f : StdSpace ι → ℂ)
      {z : StdSpace ι}, ContDiffAt ℝ (r + 1 : ℕ) f z → ContDiffAt ℝ r J z → ContDiffAt ℝ r J' z →
      jetNormAt ℝ r (fun w ↦ modelDelWith J f w - modelDelWith J' f w) z ≤
        C * (1 + ‖z‖) * jetNormAt ℝ r (fun w ↦ J w - J' w) z * jetNormAt ℝ (r + 1) f z := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNormAt_modelDbarWith_sub_le (ι := ι) r
  refine ⟨C, hC0, fun J J' f z hf hJ hJ' ↦ ?_⟩
  -- The change of structure in the model `∂` is minus that in the model `∂̄`.
  have heq : (fun w ↦ modelDelWith J f w - modelDelWith J' f w) =
      -fun w ↦ modelDbarWith J f w - modelDbarWith J' f w := by
    funext w
    rw [Pi.neg_apply, modelDelWith_eq_sub J J', modelDbarWith_eq_add J J']
    abel
  rw [heq, jetNormAt_neg]
  exact hC J J' f hf hJ hJ'

/-- **A change of structure at a zero of the model connection.** Let `J` and `J'` be fields of
real-linear endomorphisms of `StdSpace ι` that agree at `z` and are differentiable there, and let
the model connection of `f` vanish at `z` and be differentiable there. Then the difference of the
model `∂` of `f` for `J` and for `J'` has derivative `0` at `z`. -/
theorem hasFDerivAt_modelDelWith_sub_modelDelWith_zero
    {J J' : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι} {f : StdSpace ι → ℂ} {z : StdSpace ι}
    (hJ : DifferentiableAt ℝ J z) (hJ' : DifferentiableAt ℝ J' z) (hJz : J z = J' z)
    (hf : DifferentiableAt ℝ (modelConnection f) z) (hfz : modelConnection f z = 0) :
    HasFDerivAt (fun w ↦ modelDelWith J f w - modelDelWith J' f w)
      (0 : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ) z := by
  -- The difference is `-(i / 2) L ∘ (J - J')`, for `L` the model connection of `f`.
  have heq : (fun w ↦ modelDelWith J f w - modelDelWith J' f w) =
      fun w ↦ -(((2⁻¹ : ℂ) * Complex.I) • modelConnection f w).comp (J w - J' w) := by
    funext w
    rw [modelDelWith_eq_sub J J' f w, sub_sub_cancel_left]
  rw [heq]
  convert ((hf.hasFDerivAt.const_smul ((2⁻¹ : ℂ) * Complex.I)).clm_comp
    (hJ.hasFDerivAt.sub hJ'.hasFDerivAt)).neg using 1
  simp [hfz, hJz]

end SymplecticGeometry

end

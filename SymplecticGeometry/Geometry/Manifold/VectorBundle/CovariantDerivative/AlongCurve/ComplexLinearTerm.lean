/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Pullback

/-!
# The zero-order term of the complex-linear part along a curve

Let `γ : ℝ → M` be a smooth curve, `cov` a covariant derivative on `TM`, and `J s` endomorphisms
of `T_(γ s) M`. The endomorphisms `J s` along `γ` have a covariant derivative `D_s J`: the
derivative of `J` for the connection that Tau Ceti's pullback connection
`CovariantDerivative.pullback` of `cov` along `γ` induces on endomorphisms
(`CovariantDerivative.hom`), in the direction `1`. This file names the endomorphisms
`-½ J s ∘ D_s J` (`CovariantDerivative.complexLinearTermAlongCurve`). When `J` is a complex
structure, `D / ds` plus this term is the complex-linear part of the pullback connection, and the
transport along `γ` for this zero-order term commutes with `J`
(`CovariantDerivative.transportAlongCurve_apply_complexStructure`).

When `J` is a field of endomorphisms of `TM` read along `γ`, the term is `-½ J (∇_(γ' s) J)`
(`CovariantDerivative.complexLinearTermAlongCurve_comp`, by
`CovariantDerivative.hom_pullback_apply_comp`): the term by which Tau Ceti's
`CovariantDerivative.complexLinearPart` differs from `cov` in the direction `γ' s`. This is the
`J`-preserving connection `∇ - ½ J (∇ J)` of McDuff and Salamon [McDuffSalamon2012], §3.1.

## Main definitions

* `CovariantDerivative.complexLinearTermAlongCurve`: the endomorphisms `-½ J s ∘ D_s J`.

## Main results

* `CovariantDerivative.complexLinearTermAlongCurve_comp`: for a field `J` on `M`, the term is
  `-½ J (∇_(γ' s) J)`.
* `CovariantDerivative.complexLinearTermAlongCurve_congr`: equal curves and equal structures give
  equal terms, as families of endomorphisms of the model space.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  2nd ed., AMS Colloquium Publications 52 (2012), §3.1.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The zero-order term `-½ J s ∘ D_s J` along a smooth curve `γ`, for endomorphisms `J s` of
`T_(γ s) M`: here `D_s J` is the derivative of `J` for the connection that the pullback connection
`cov.pullback γ` on `γ *ᵖ TM` induces on endomorphisms, in the direction `1`. -/
noncomputable def complexLinearTermAlongCurve (γ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯)
    (J : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)) (s : ℝ) :
    TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s) :=
  -(2⁻¹ : ℝ) • (J s).comp ((cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)).hom
    (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)) J s (1 : ℝ))

theorem complexLinearTermAlongCurve_def (γ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯)
    (J : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)) (s : ℝ) :
    cov.complexLinearTermAlongCurve γ J s =
      -(2⁻¹ : ℝ) • (J s).comp ((cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)).hom
        (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)) J s (1 : ℝ)) :=
  (rfl)

/-- **The zero-order term for a field on `M`.** If `J` is a field of endomorphisms of `TM`,
differentiable at `γ s`, then the zero-order term of `J` read along `γ` is `-½ J (∇_(γ' s) J)`,
where `∇J` is the derivative of `J` for the connection that `cov` induces on endomorphisms. -/
theorem complexLinearTermAlongCurve_comp [T2Space M] (γ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯)
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {s : ℝ}
    (hJ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) (γ s)) :
    cov.complexLinearTermAlongCurve γ (fun r ↦ J (γ r)) s =
      -(2⁻¹ : ℝ) • (J (γ s)).comp (cov.hom cov J (γ s) (curveVelocity I γ s)) := by
  rw [complexLinearTermAlongCurve_def, curveVelocity_apply]
  -- `hom_pullback_apply_comp` is stated for the fibres of `γ *ᵖ TM`, which are those of `TM`
  -- only up to unfolding `Bundle.Pullback`, so it is applied by `congrArg` and not rewritten.
  exact congrArg (fun D : TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s) ↦
    -(2⁻¹ : ℝ) • (J (γ s)).comp D)
    (DFunLike.congr_fun (hom_pullback_apply_comp cov (ContinuousMap.ofClass γ)
      ((γ.contMDiff s).mdifferentiableAt (by simp)) hJ) (1 : ℝ))

/-- **Congruence for the zero-order term.** Equal smooth curves `c₁ = c₂` and equal families
`j₁ = j₂` of endomorphisms of the model space `E` give equal zero-order terms, as families of
endomorphisms of `E`. Stated for families valued in `E →L[ℝ] E`, it needs no `HEq` when the
curves are only propositionally equal. -/
theorem complexLinearTermAlongCurve_congr {c₁ c₂ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯} (hc : c₁ = c₂)
    {j₁ j₂ : ℝ → E →L[ℝ] E} (hj : j₁ = j₂) :
    (fun s ↦ cov.complexLinearTermAlongCurve c₁ j₁ s : ℝ → E →L[ℝ] E) =
      fun s ↦ cov.complexLinearTermAlongCurve c₂ j₂ s := by
  subst hc hj
  rfl

end CovariantDerivative

end

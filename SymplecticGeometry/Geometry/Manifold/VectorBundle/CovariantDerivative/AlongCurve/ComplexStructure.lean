/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Transport
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# Transport along a curve commutes with a complex structure

Let `γ : ℝ → M` be a smooth curve, `cov` a smooth covariant derivative on `TM`, and `A s` a smooth
family of endomorphisms of `T_(γ s) M`, so that `CovariantDerivative.transportAlongCurve` solves
`D V / ds + A V = 0` along `γ`, where `D / ds` is Tau Ceti's `CovariantDerivative.alongCurve`.

If a family `B s` of endomorphisms along `γ` commutes with the operator `D / ds + A`, that is
`D (B W) / ds + A (B W) = B (D W / ds + A W)` for every differentiable field `W`, then `B` sends
solutions to solutions, and by uniqueness the transport intertwines `B`
(`CovariantDerivative.transportAlongCurve_apply_comm`).

The main case is a family `J s` of complex structures on `T_(γ s) M`, `J s ∘ J s = -1`. Its
covariant derivative along `γ` is taken from Tau Ceti's pullback connection
`CovariantDerivative.pullback`: `cov.pullback γ` is a connection on `γ *ᵖ TM` over `ℝ`, and
`D_s J` is the derivative of `J` for the connection that it induces on endomorphisms
(`CovariantDerivative.hom`), in the direction `1`. For the zero-order term
`A s = -½ J s ∘ D_s J`, the operator `D / ds + A` is Tau Ceti's
`CovariantDerivative.complexLinearPart` of `cov.pullback γ` in the direction `1`
(`CovariantDerivative.complexLinearPart_pullback_apply_one`, through
`CovariantDerivative.pullback_apply_one`). Tau Ceti's
`CovariantDerivative.complexLinearPart_apply_comm` then says that `J` commutes with it, so that
transport for this term carries `J s₀` to `J s`
(`CovariantDerivative.transportAlongCurve_apply_complexStructure`).

When `J` is an almost complex structure on `M` read along `γ`, `D_s J` is `∇_(γ' s) J`
(`CovariantDerivative.hom_pullback_apply_comp`, with `γ' s = dγ_s 1`), so that
`A s = -½ J (∇_(γ' s) J)`: the term by which the complex-linear part of `cov` differs from `cov`
in Tau Ceti's formula `CovariantDerivative.complexLinearPart_apply`, in the direction `γ' s`
(`CovariantDerivative.transportAlongCurve_apply_complexStructure_comp`). McDuff and Salamon
[McDuffSalamon2012], §3.1, use the connection `∇ - ½ J (∇ J)`, which preserves `J`.

## Main results

* `CovariantDerivative.transportAlongCurve_apply_comm`: transport for `A` commutes with every
  differentiable family `B` that commutes with `D / ds + A`.
* `CovariantDerivative.complexLinearPart_pullback_apply_one`: the complex-linear part of the
  pullback connection, in the direction `1`, is `D / ds - ½ J ∘ D_s J`.
* `CovariantDerivative.transportAlongCurve_apply_complexStructure`: transport for
  `A = -½ J ∘ D_s J` sends `J s₀ v` to `J s` of the transport of `v`.
* `CovariantDerivative.transportAlongCurve_apply_complexStructure_comp`: the case of an almost
  complex structure `J` on `M`, with `D_s J = ∇_(γ' s) J`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  2nd ed., AMS Colloquium Publications 52 (2012), §3.1.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

omit [T2Space M] in
/-- **The complex-linear part of the pullback connection along a curve.** Let `J s` be
endomorphisms of `T_(γ s) M` along a smooth curve `γ`, and let `D_s J` be the derivative of `J`
for the connection that the pullback connection `cov.pullback γ` induces on endomorphisms, in the
direction `1`. For a field `W` differentiable at `s` into `TM`, the complex-linear part with
respect to `J` of `cov.pullback γ`, applied to `W` at `s` in the direction `1`, is
`D W / ds + A s (W s)` for `A s = -½ J s ∘ D_s J`. -/
theorem complexLinearPart_pullback_apply_one (γ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯)
    (J : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)) {W : ∀ s, TangentSpace I (γ s)}
    {s : ℝ} (hW : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s) :
    (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)).complexLinearPart J W s (1 : ℝ) =
      cov.alongCurve γ W s + (-(2⁻¹ : ℝ) • (J s).comp
        ((cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)).hom
          (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)) J s (1 : ℝ))) (W s) := by
  -- The field `W` of `TM` along `γ` is a field of `γ *ᵖ TM` only up to unfolding
  -- `Bundle.Pullback`, so `rw` cannot rewrite with `complexLinearPart_apply` and
  -- `pullback_apply_one`; `erw` can.
  erw [complexLinearPart_apply, pullback_apply_one cov _ hW]
  -- For the same reason the last step is not a rewrite: `(c • T.comp D) w` is `c • T (D w)` by
  -- `smul_apply` and `comp_apply`, and the two curves differ by `ContinuousMap.coe_ofClass`.
  exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_smul _ _).symm)

variable [ContMDiffCovariantDerivative cov ∞]

section Curve

variable {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
  {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
  (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))

/-- **Transport commutes with a family that commutes with the equation.** Let `B s` be
endomorphisms of `T_(γ s) M`, differentiable in `s` as a map into the endomorphism bundle, such
that `D (B W) / ds + A (B W) = B (D W / ds + A W)` for every field `W` differentiable into `TM`.
Then the transport for `D V / ds + A V = 0` from `s₀` to `s` sends `B s₀ v` to `B s` applied to
the transport of `v`. -/
theorem transportAlongCurve_apply_comm
    {B : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hB : ∀ s, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (B r)) s)
    (hBA : ∀ (W : ∀ s, TangentSpace I (γ s)) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s →
        cov.alongCurve γ (fun r ↦ B r (W r)) s + A s (B s (W s)) =
          B s (cov.alongCurve γ W s + A s (W s)))
    (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₀ s (B s₀ v) = B s (cov.transportAlongCurve hγ hA s₀ s v) := by
  have hV : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (cov.transportAlongCurve hγ hA s₀ r v)) t := fun t ↦
    (contMDiff_transportAlongCurve cov hγ hA s₀ v t).mdifferentiableAt (by simp)
  have h := transportAlongCurve_apply_of_alongCurve_add_eq_zero cov hγ hA
    (W := fun r ↦ B r (cov.transportAlongCurve hγ hA s₀ r v))
    (fun t ↦ (hB t).clm_bundle_apply (hV t))
    (fun t ↦ by
      rw [hBA _ t (hV t), alongCurve_transportAlongCurve_add_eq_zero, map_zero]) s₀ s
  rwa [transportAlongCurve_apply_self] at h

end Curve

section SmoothCurve

variable (γ : C^∞⟮𝓘(ℝ), ℝ; I, M⟯) {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
  (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))

/-- **Transport for `-½ J (D_s J)` commutes with `J`.** Let `J s` be complex structures on
`T_(γ s) M`, `J s ∘ J s = -1`, differentiable in `s` as a map into the endomorphism bundle, and let
`D_s J` be their covariant derivative along `γ`: the derivative of `J` for the connection that the
pullback connection `cov.pullback γ` on `γ *ᵖ TM` induces on endomorphisms, in the direction `1`.
For the zero-order term `A s = -½ J s ∘ D_s J`, smooth along `γ`, the transport from `s₀` to `s`
satisfies `transport s₀ s (J s₀ v) = J s (transport s₀ s v)`. -/
theorem transportAlongCurve_apply_complexStructure
    {J : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hJ : ∀ s, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (J r)) s)
    (hJ2 : ∀ s, (J s).comp (J s) = -ContinuousLinearMap.id ℝ (TangentSpace I (γ s)))
    (hAJ : ∀ s, A s = -(2⁻¹ : ℝ) • (J s).comp
      ((cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)).hom
        (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ))
        J s (1 : ℝ)))
    (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve γ.contMDiff hA s₀ s (J s₀ v) =
      J s (cov.transportAlongCurve γ.contMDiff hA s₀ s v) := by
  have hγs : ∀ t, MDifferentiableAt 𝓘(ℝ) I (ContinuousMap.ofClass γ) t := fun t ↦
    (γ.contMDiff t).mdifferentiableAt (by simp)
  refine transportAlongCurve_apply_comm cov γ.contMDiff hA hJ (fun W t hW ↦ ?_) s₀ s v
  have hc := complexLinearPart_apply_comm
    (cov := cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass γ)) (J := J)
    ((Bundle.Pullback.mdifferentiableAt_hom_section_iff (V := fun x : M ↦ TangentSpace I x)
      (W := fun x : M ↦ TangentSpace I x) _ (hγs t) J).2 (hJ t)) hJ2
    (mdifferentiableAt_pullback_of_mdifferentiableAt (B := fun x : M ↦ TangentSpace I x)
      (ContinuousMap.ofClass γ) hW) (1 : ℝ)
  rw [hAJ]
  -- `hc` is stated for fields of `γ *ᵖ TM`, which are fields of `TM` along `γ` only up to
  -- unfolding `Bundle.Pullback`, so it is chained with `.trans` rather than rewritten.
  exact (complexLinearPart_pullback_apply_one cov γ J ((hJ t).clm_bundle_apply hW)).symm.trans
    (hc.trans (congrArg (J t) (complexLinearPart_pullback_apply_one cov γ J hW)))

/-- **Transport for the complex-linear part of `∇` along a curve commutes with `J`.** Suppose
that `J` is a section of the endomorphism bundle of `TM`, differentiable everywhere, with
`J x ∘ J x = -1`. Then the transport along `γ` for the zero-order term
`A s = -½ J (∇_(γ' s) J)`, smooth along `γ`, where `∇J` is the derivative of `J` for the
connection that `cov` induces on endomorphisms, sends `J (γ s₀) v` to `J (γ s)` applied to the
transport of `v`. -/
theorem transportAlongCurve_apply_complexStructure_comp
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hJ : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ2 : ∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace I x))
    (hAJ : ∀ s, A s = -(2⁻¹ : ℝ) • (J (γ s)).comp (cov.hom cov J (γ s) (curveVelocity I γ s)))
    (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve γ.contMDiff hA s₀ s (J (γ s₀) v) =
      J (γ s) (cov.transportAlongCurve γ.contMDiff hA s₀ s v) :=
  transportAlongCurve_apply_complexStructure cov γ hA (J := fun s ↦ J (γ s))
    (fun s ↦ (hJ (γ s)).comp s ((γ.contMDiff s).mdifferentiableAt (by simp))) (fun s ↦ hJ2 (γ s))
    -- `hom_pullback_apply_comp` is stated for the fibres of `γ *ᵖ TM`, which are those of `TM`
    -- only up to unfolding `Bundle.Pullback`, so it is applied by `congrArg` and not rewritten.
    (fun s ↦ by
      rw [hAJ, curveVelocity_apply]
      exact congrArg (fun D : TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s) ↦
        -(2⁻¹ : ℝ) • (J (γ s)).comp D)
        (DFunLike.congr_fun (hom_pullback_apply_comp cov (ContinuousMap.ofClass γ)
          ((γ.contMDiff s).mdifferentiableAt (by simp)) (hJ (γ s))) (1 : ℝ)).symm) s₀ s v

end SmoothCurve

end CovariantDerivative

end

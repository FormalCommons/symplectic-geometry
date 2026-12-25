/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Transport
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom

/-!
# Transport along a curve commutes with a complex structure

Let `γ : ℝ → M` be a smooth curve, `cov` a smooth covariant derivative on `TM`, and `A s` a smooth
family of endomorphisms of `T_(γ s) M`, so that `CovariantDerivative.transportAlongCurve` solves
`D V / ds + A V = 0` along `γ`, where `D / ds` is Tau Ceti's `CovariantDerivative.alongCurve`.

If a family `B s` of endomorphisms along `γ` commutes with the operator `D / ds + A`, that is
`D (B W) / ds + A (B W) = B (D W / ds + A W)` for every differentiable field `W`, then `B` sends
solutions to solutions, and by uniqueness the transport intertwines `B`
(`CovariantDerivative.transportAlongCurve_apply_comm`).

The main case is a family `J s` of complex structures on `T_(γ s) M`, `J s (J s w) = -w`, with
covariant derivative `D J / ds` along `γ`. Tau Ceti and the library have no covariant derivative
along a curve for an endomorphism field that depends on the parameter itself and not only on the
point `γ s`, so `D J / ds` enters as a family `DJ s` with the product rule
`D (J W) / ds = DJ s (W s) + J s (D W / ds)` for every differentiable field `W`; that rule
determines `DJ`. Differentiating `J ∘ J = -1` gives `DJ ∘ J = -J ∘ DJ`
(`CovariantDerivative.apply_apply_anticomm_of_alongCurve`), and then `J` commutes with
`D / ds + A` for the zero-order term `A s = -½ J s ∘ DJ s`, so that transport for this term
carries `J s₀` to `J s`
(`CovariantDerivative.transportAlongCurve_apply_complexStructure`).

When `J` is an almost complex structure on `M` read along `γ`, this zero-order term is the
connection `∇ - ½ J (∇ J)` read along `γ`, Tau Ceti's `CovariantDerivative.complexLinearPart`,
for which `J` is parallel (`CovariantDerivative.hom_complexLinearPart_eq_zero`); the computation
here is the along-curve version of Tau Ceti's `CovariantDerivative.hom_apply_apply_anticomm` and
`CovariantDerivative.complexLinearPart_apply_comm`. McDuff and Salamon [McDuffSalamon2012], §3.1,
use the connection `∇ - ½ J (∇ J)`, which preserves `J`.

## Main results

* `CovariantDerivative.transportAlongCurve_apply_comm`: transport for `A` commutes with every
  differentiable family `B` that commutes with `D / ds + A`.
* `CovariantDerivative.apply_apply_anticomm_of_alongCurve`: `DJ (J w) = -J (DJ w)`.
* `CovariantDerivative.transportAlongCurve_apply_complexStructure`: transport for
  `A = -½ J ∘ DJ` sends `J s₀ v` to `J s` of the transport of `v`.
* `CovariantDerivative.transportAlongCurve_apply_complexStructure_comp`: the case of an almost
  complex structure `J` on `M`, with `DJ s = ∇_(γ' s) J` by Tau Ceti's product rule
  `CovariantDerivative.alongCurve_clm_apply`.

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
/-- **The along-curve derivative of a complex structure anticommutes with it.** Let `J s` be
endomorphisms of `T_(γ s) M` with `J s (J s w) = -w`, differentiable in `s` as a map into the
endomorphism bundle, and let `DJ s` satisfy the product rule
`D (J W) / ds = DJ s (W s) + J s (D W / ds)` for every field `W` differentiable into `TM`. Then
`DJ s (J s (W s)) = -J s (DJ s (W s))` for every field `W` whose lift to `TM` is differentiable
at `s`. -/
theorem apply_apply_anticomm_of_alongCurve {γ : ℝ → M}
    {J DJ : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hJ : ∀ s, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (J r)) s)
    (hJ2 : ∀ s w, J s (J s w) = -w)
    (hDJ : ∀ (W : ∀ s, TangentSpace I (γ s)) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s →
        cov.alongCurve γ (fun r ↦ J r (W r)) s = DJ s (W s) + J s (cov.alongCurve γ W s))
    {W : ∀ s, TangentSpace I (γ s)} {s : ℝ}
    (hW : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s) :
    DJ s (J s (W s)) = -J s (DJ s (W s)) := by
  have h := hDJ (fun r ↦ J r (W r)) s ((hJ s).clm_bundle_apply hW)
  rw [hDJ W s hW, map_add, hJ2] at h
  simp only [hJ2] at h
  rw [show (fun r ↦ -W r) = fun r ↦ (-1 : ℝ) • W r by simp, alongCurve_const_smul,
    neg_one_smul] at h
  linear_combination (norm := module) -h

variable [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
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

/-- **Transport for `-½ J (D J / ds)` commutes with `J`.** Let `J s` be complex structures on
`T_(γ s) M`, `J s (J s w) = -w`, differentiable in `s` as a map into the endomorphism bundle, and
let `DJ s` be their covariant derivative along `γ`, given by the product rule
`D (J W) / ds = DJ s (W s) + J s (D W / ds)` for every field `W` differentiable into `TM`. For the
zero-order term `A s = -½ J s ∘ DJ s`, smooth along `γ`, the transport from `s₀` to `s` satisfies
`transport s₀ s (J s₀ v) = J s (transport s₀ s v)`. -/
theorem transportAlongCurve_apply_complexStructure
    {J DJ : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
    (hJ : ∀ s, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (J r)) s)
    (hJ2 : ∀ s w, J s (J s w) = -w)
    (hDJ : ∀ (W : ∀ s, TangentSpace I (γ s)) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s →
        cov.alongCurve γ (fun r ↦ J r (W r)) s = DJ s (W s) + J s (cov.alongCurve γ W s))
    (hAJ : ∀ s, A s = -(2⁻¹ : ℝ) • (J s).comp (DJ s))
    (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₀ s (J s₀ v) = J s (cov.transportAlongCurve hγ hA s₀ s v) := by
  refine transportAlongCurve_apply_comm cov hγ hA hJ (fun W t hW ↦ ?_) s₀ s v
  have hanti := apply_apply_anticomm_of_alongCurve cov hJ hJ2 hDJ hW
  rw [hDJ W t hW, hAJ]
  simp [hanti, hJ2]
  module

/-- **Transport for the complex-linear part of `∇` along a curve commutes with `J`.** Let `J`
be an almost complex structure on `M`, `J x (J x w) = -w`, differentiable as a section of the
endomorphism bundle. Then the transport along `γ` for the zero-order term
`A s = -½ J (∇_(γ' s) J)`, smooth along `γ`, where `∇J` is the derivative of `J` for the
connection that `cov` induces on endomorphisms, sends `J (γ s₀) v` to `J (γ s)` applied to the
transport of `v`. The equation `D V / ds + A V = 0` is that of parallel transport for Tau Ceti's
`CovariantDerivative.complexLinearPart` of `cov` read along `γ`. -/
theorem transportAlongCurve_apply_complexStructure_comp
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hJ : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ2 : ∀ x (w : TangentSpace I x), J x (J x w) = -w)
    (hAJ : ∀ s, A s = -(2⁻¹ : ℝ) • (J (γ s)).comp (cov.hom cov J (γ s) (curveVelocity I γ s)))
    (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₀ s (J (γ s₀) v) =
      J (γ s) (cov.transportAlongCurve hγ hA s₀ s v) :=
  transportAlongCurve_apply_complexStructure cov hγ hA (J := fun s ↦ J (γ s))
    (fun s ↦ (hJ (γ s)).comp s ((hγ s).mdifferentiableAt (by simp))) (fun s ↦ hJ2 (γ s))
    (fun W s hW ↦ alongCurve_clm_apply cov γ W J (hJ (γ s)) hW) hAJ s₀ s v

end CovariantDerivative

end

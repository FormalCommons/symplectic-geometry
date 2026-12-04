/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Geometry.Symplectic.Liouville.Scaling

/-!
# Conjugating one Liouville flow by another: the identities at a point

Let `X` be a Liouville field of a two-form `σ` on `M`, with maximal flow `φ`, and `X'` a Liouville
field of a two-form `σ'` on an open set `W` of `M`, with maximal flow `φ'`. Where both are defined,
the map `h = φ'_T ∘ φ_{-T}` first flows backwards along `X` for time `T`, landing in `W`, and then
forwards along `X'` for time `T`. If the two structures agree at the point `y = φ_{-T} x`, then at
`x` the map `h` carries the structure of `X` to that of `X'`:

* `TauCeti.IsLiouvilleVectorField.apply_mfderiv_flowOf_mfderiv_flowOf_neg`: `(h^* σ')ₓ = σₓ`;
* `TauCeti.apply_mfderiv_flowOf_mfderiv_flowOf_neg_of_interior_eq`: `(h^* α')ₓ = αₓ` for the
  primitives `α = ι_X σ` and `α' = ι_{X'} σ'`, when `dα = σ` and `dα' = σ'`;
* `TauCeti.mfderiv_flowOf_mfderiv_flowOf_neg_apply_self`: `dhₓ (X x) = X' (h x)`.

Both identities for forms are cases of `TauCeti.apply_mfderiv_mfderiv_of_mpullback_eq_smul`: if
`f` scales a form `β` by `a` at `x`, `g` scales a form `β'` by `b` at `f x`, `b * a = 1`, and
the two forms agree at `f x`, then `g ∘ f` pulls `β'` back to `β` at `x`. Here `f = φ_{-T}`,
`g = φ'_T`, `a = e^{-T}` and `b = e^T`.

The derivative of `h` at `x` is written as the composite of the derivatives of the two flows, so
the identities do not depend on how `h` is extended away from `x`. They follow from the scaling of
forms by Liouville flows, `(φ_{-T}^* β)ₓ = e^{-T} βₓ` and `(φ'_T^* β')_y = e^T β'_y`
(`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul` and
`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`), which need no completeness of either
field, and from the invariance of a field under its own flow (`TauCeti.mfderiv_flowOf_apply_self`).

These identities are the pointwise content of conjugating two Weinstein structures that agree near
the stable sets of their critical points by their Liouville flows, a step of the library's proof of
Proposition 13.12 of [CieliebakEliashberg2012].

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : (x : M) → TangentSpace I x} {W : Opens M} {X' : (y : W) → TangentSpace I y}
  {T : ℝ} {x : M}

section Field

variable [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I 1 M] [T2Space M]

/-- **The conjugated flow carries one field to the other.** Let `X` be a `C¹` field on `M` and `X'`
a `C¹` field on an open set `W`. If the flow of `X` takes `x` at time `-T` to a point `y` of `W`,
the flow of `X'` is defined at `(T, y)`, and `X' y = X y`, then the derivative of
`φ'_T ∘ φ_{-T}` at `x` takes `X x` to `X'` at the image point. -/
theorem mfderiv_flowOf_mfderiv_flowOf_neg_apply_self
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hxT : (-T, x) ∈ flowDomain X) (hxW : flowOf X (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain X')
    (hXX' : X' ⟨_, hxW⟩ = X (flowOf X (-T) x)) :
    mfderiv I I (flowOf X' T) ⟨_, hxW⟩ (mfderiv I I (flowOf X (-T)) x (X x)) =
      X' (flowOf X' T ⟨_, hxW⟩) := by
  rw [mfderiv_flowOf_apply_self hX hxT, ← hXX', mfderiv_flowOf_apply_self hX' hyT]

end Field

/-- **Composing two pullbacks that scale two forms by inverse factors.** Let `f : M → M` and
`g : W → W`, with `y = f x` in `W`. Let `β` be a `k`-form on `M` with `(f^* β)ₓ = a βₓ`, and `β'`
a `k`-form on `W` with `(g^* β')_y = b β'_y`, where `b * a = 1`. If `β' y = β y`, then `g ∘ f`
pulls `β'` back to `β` at `x`, its derivative at `x` being written as `dg_y ∘ df_x`. -/
theorem apply_mfderiv_mfderiv_of_mpullback_eq_smul {k : ℕ}
    {β : RoughForm I M ℝ k} {β' : RoughForm I W ℝ k} {f : M → M} {g : W → W} {a b : ℝ}
    (hxW : f x ∈ W) (hab : b * a = 1) (hβ : mpullback I I f β x = a • β x)
    (hβ' : mpullback I I g β' ⟨_, hxW⟩ = b • β' ⟨_, hxW⟩)
    (hββ' : β' ⟨_, hxW⟩ = β (f x)) (v : Fin k → TangentSpace I x) :
    β' (g ⟨_, hxW⟩) (fun i ↦ mfderiv I I g ⟨_, hxW⟩ (mfderiv I I f x (v i))) = β x v := by
  have h₁ := (mpullback_apply (I := I) (I' := I) g β' ⟨_, hxW⟩
    (fun i ↦ mfderiv I I f x (v i))).symm.trans
    (congrArg (fun c ↦ c (fun i ↦ mfderiv I I f x (v i))) hβ')
  have h₂ := congrArg (fun c ↦ c v) hβ
  have h₃ := congrArg (fun c ↦ (b • c) (fun i ↦ mfderiv I I f x (v i))) hββ'
  rw [mpullback_apply, ContinuousAlternatingMap.smul_apply] at h₂
  have h₄ : (b • β (f x)) (fun i ↦ mfderiv I I f x (v i)) = β x v := by
    rw [ContinuousAlternatingMap.smul_apply, h₂, smul_smul, hab, one_smul]
  exact (h₁.trans h₃).trans h₄

section Forms

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M] [T2Space M]

/-- **The conjugated flow carries one Liouville form to the other.** Let `X` be a `C¹` Liouville
field of a differentiable two-form `σ` on `M`, and `X'` one of a differentiable two-form `σ'` on an
open set `W`. If the flow of `X` takes `x` at time `-T` to a point `y` of `W`, the flow of `X'` is
defined at `(T, y)`, and `σ' y = σ y`, then `φ'_T ∘ φ_{-T}` pulls `σ'` back to `σ` at `x`. -/
theorem IsLiouvilleVectorField.apply_mfderiv_flowOf_mfderiv_flowOf_neg
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ z)))
    (hσ' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) z (σ' z)))
    (hXσ : IsLiouvilleVectorField σ X) (hX'σ' : IsLiouvilleVectorField σ' X')
    (hxT : (-T, x) ∈ flowDomain X) (hxW : flowOf X (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain X')
    (hσσ' : σ' ⟨_, hxW⟩ = σ (flowOf X (-T) x)) (v : Fin 2 → TangentSpace I x) :
    σ' (flowOf X' T ⟨_, hxW⟩)
        (fun i ↦ mfderiv I I (flowOf X' T) ⟨_, hxW⟩ (mfderiv I I (flowOf X (-T)) x (v i))) =
      σ x v :=
  apply_mfderiv_mfderiv_of_mpullback_eq_smul hxW
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    (hXσ.mpullback_flowOf_apply_eq_exp_smul hX hσ hxT)
    (hX'σ'.mpullback_flowOf_apply_eq_exp_smul hX' hσ' hyT) hσσ' v

/-- **The conjugated flow carries one Liouville primitive to the other.** Let `α` be a
differentiable one-form on `M` with `dα = σ`, and `X` a `C¹` field with `ι_X σ = α`; let `α'`,
`σ'` and `X'` on an open set `W` be the same. If the flow of `X` takes `x` at time `-T` to a point
`y` of `W`, the flow of `X'` is defined at `(T, y)`, `σ' y = σ y` and `X' y = X y`, then
`φ'_T ∘ φ_{-T}` pulls `α'` back to `α` at `x`. -/
theorem apply_mfderiv_flowOf_mfderiv_flowOf_neg_of_interior_eq
    {σ : RoughForm I M ℝ 2} {σ' : RoughForm I W ℝ 2}
    {α : RoughForm I M ℝ 1} {α' : RoughForm I W ℝ 1}
    (hX : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hX' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X' z⟩ : TangentBundle I W)))
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α z)))
    (hα' : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (α' z)))
    (hdα : mextDeriv α = σ) (hdα' : mextDeriv α' = σ')
    (hXα : σ.interior X = α) (hX'α' : σ'.interior X' = α')
    (hxT : (-T, x) ∈ flowDomain X) (hxW : flowOf X (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain X')
    (hσσ' : σ' ⟨_, hxW⟩ = σ (flowOf X (-T) x))
    (hXX' : X' ⟨_, hxW⟩ = X (flowOf X (-T) x)) (v : Fin 1 → TangentSpace I x) :
    α' (flowOf X' T ⟨_, hxW⟩)
        (fun i ↦ mfderiv I I (flowOf X' T) ⟨_, hxW⟩ (mfderiv I I (flowOf X (-T)) x (v i))) =
      α x v := by
  refine apply_mfderiv_mfderiv_of_mpullback_eq_smul hxW
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    (mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hX hα hdα hXα hxT)
    (mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hX' hα' hdα' hX'α' hyT) ?_ v
  rw [← hXα, ← hX'α']
  ext w
  exact (RoughForm.interior_apply _ _ _ _).trans <|
    ((congrArg (fun b ↦ b (Matrix.vecCons (X' ⟨_, hxW⟩) w)) hσσ').trans
      (congrArg (fun u ↦ σ (flowOf X (-T) x) (Matrix.vecCons u w)) hXX')).trans
    (RoughForm.interior_apply _ _ _ _).symm

end Forms

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization

/-!
# The derivative of a perturbation term and the vertical linearization are linear in the variation

For a perturbation term `η : SymplecticGeometry.StableMap.Perturbation C E J` of the
Cauchy–Riemann equation on the normalization `Σ i, C i`, the field
`Perturbation.exists_linearMap_sectionDeriv_eq` says that the derivative `sectionDeriv` of
`t ↦ η (u t) z (e t)` along the smooth families through `(u₀, e₀)` is a real-linear function of
the variation `ξ = ∂_t u t` and of `∂_t e t` at `t = 0`. This file states that linearity without
the existential:

* `SymplecticGeometry.StableMap.Perturbation.sectionDeriv_eq_smul_add_smul`: if the variation and
  `∂_t e t` of one smooth family are `a` times those of a second plus `b` times those of a third,
  all three through the same `(u₀, e₀)`, then the derivative of the perturbation term along the
  first is `a` times that along the second plus `b` times that along the third.

* `SymplecticGeometry.StableMap.linearization_eq_smul_add_smul`: the same for the vertical
  linearization `SymplecticGeometry.StableMap.linearization`. It adds the linearity of the
  derivative of `∂bar_J` (`SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_smul_add_smul`)
  to the first, and so needs a manifold `M` without boundary; the first holds on any manifold.

* `SymplecticGeometry.StableMap.Perturbation.sectionDeriv_const_eq_toFun_deriv`: along a constant
  family of maps, the derivative of the perturbation term is `η u₀ z (∂_t e t)`.

* `SymplecticGeometry.StableMap.Perturbation.sectionDeriv_eq_toFun_deriv_of_eq_zero`: along a
  smooth family with `e 0 = 0`, the derivative of the perturbation term is `η (u 0) z (∂_t e t)`.
  It follows from the first, applied to the families `t ↦ (u t, 0)` and `t ↦ (u 0, e t)`,
  and from the previous one.

* `SymplecticGeometry.StableMap.linearization_const_eq_toFun_deriv`: along a constant family of
  maps, the vertical linearization is `η u₀ z (∂_t e t)`.

* `SymplecticGeometry.StableMap.linearization_eq_linearization_const_add`: the vertical
  linearization along `t ↦ (u t, e t)` is that along `t ↦ (u t, e 0)` plus `η (u 0) z (∂_t e t)`.
  It follows from `linearization_eq_smul_add_smul`, applied to the families `t ↦ (u t, e 0)` and
  `t ↦ (u 0, e t)`, and from the previous one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 9.2.
-/

public section

open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : SmoothAlmostComplexStructure I M}
  {u u₁ u₂ : ℝ → (Σ i, C i) → M} {e e₁ e₂ : ℝ → E}

namespace Perturbation

/-- **The derivative of a perturbation term is linear in the variation.** Let `t ↦ (u t, e t)`,
`t ↦ (u₁ t, e₁ t)` and `t ↦ (u₂ t, e₂ t)` be smooth families with `u₁ 0 = u 0 = u₂ 0` and
`e₁ 0 = e 0 = e₂ 0`, such that the variation of `u` is `a` times that of `u₁` plus `b` times that
of `u₂` at every point, and `∂_t e t = a ∂_t e₁ t + b ∂_t e₂ t` at `t = 0`. Then the derivative of
`t ↦ η (u t) z (e t)` at `t = 0` is `a` times that of `t ↦ η (u₁ t) z (e₁ t)` plus `b` times that
of `t ↦ η (u₂ t) z (e₂ t)`. -/
theorem sectionDeriv_eq_smul_add_smul (η : Perturbation C E J) (a b : ℝ)
    (hu : IsSmoothFamily I u) (hu₁ : IsSmoothFamily I u₁) (hu₂ : IsSmoothFamily I u₂)
    (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁) (he₂ : ContDiff ℝ ∞ e₂) (h₁ : u₁ 0 = u 0)
    (h₂ : u₂ 0 = u 0) (he₁0 : e₁ 0 = e 0) (he₂0 : e₂ 0 = e 0)
    (hξ : ∀ z, variation I u z = HAdd.hAdd (α := TangentSpace I (u 0 z))
      (β := TangentSpace I (u 0 z)) (a • variation I u₁ z) (b • variation I u₂ z))
    (hė : deriv e 0 = a • deriv e₁ 0 + b • deriv e₂ 0) (z : Σ i, C i) :
    sectionDeriv u (fun t w ↦ η.toFun (u t) w (e t)) z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (a • sectionDeriv u₁ (fun t w ↦ η.toFun (u₁ t) w (e₁ t)) z)
        (b • sectionDeriv u₂ (fun t w ↦ η.toFun (u₂ t) w (e₂ t)) z) := by
  obtain ⟨L, hL⟩ := η.exists_linearMap_sectionDeriv_eq (u 0) (e 0) z
  have hp : ((variation I u, deriv e 0) : (∀ w, TangentSpace I (u 0 w)) × E) =
      a • ((variation I u₁, deriv e₁ 0) : (∀ w, TangentSpace I (u 0 w)) × E) +
        b • ((variation I u₂, deriv e₂ 0) : (∀ w, TangentSpace I (u 0 w)) × E) :=
    Prod.ext (funext hξ) hė
  rw [hL u e hu he rfl rfl, hL u₁ e₁ hu₁ he₁ h₁ he₁0, hL u₂ e₂ hu₂ he₂ h₂ he₂0, hp, map_add,
    map_smul, map_smul]
  -- The two sides differ only in the instances on `TangentSpace I (u₁ 0 z)` and
  -- `TangentSpace I (u₂ 0 z)` that the statement elaborates; all of them are those of `E'` by
  -- definition of the tangent spaces.
  rfl

/-- **The derivative of a perturbation term along a moving parameter.** Along the constant family
of maps `t ↦ u₀` and a family of parameters `e` differentiable at `0`, the derivative at `t = 0`
of `t ↦ η u₀ z (e t)` is `η u₀ z (∂_t e t)`, since `η u₀ z` is linear in the parameter. -/
theorem sectionDeriv_const_eq_toFun_deriv (η : Perturbation C E J) (u₀ : (Σ i, C i) → M)
    (he : DifferentiableAt ℝ e 0) (z : Σ i, C i) :
    sectionDeriv (fun _ ↦ u₀) (fun t w ↦ η.toFun u₀ w (e t)) z = η.toFun u₀ z (deriv e 0) := by
  rw [sectionDeriv_const]
  -- The derivative is computed in `ℂ →L[ℝ] E'`: Lean finds no norm on the maps between the
  -- tangent spaces, which are that space only by definition.
  exact (HasFDerivAt.comp_hasDerivAt (E := ℂ →L[ℝ] E') (0 : ℝ) (η.toFun u₀ z).hasFDerivAt
    he.hasDerivAt).deriv

/-- **The derivative of a perturbation term at the zero parameter.** Along a smooth family
`t ↦ (u t, e t)` with `e 0 = 0`, the derivative at `t = 0` of `t ↦ η (u t) z (e t)` is
`η (u 0) z (∂_t e t)`: since `η` is linear in the parameter, the variation of the map contributes
nothing. -/
theorem sectionDeriv_eq_toFun_deriv_of_eq_zero (η : Perturbation C E J)
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (he0 : e 0 = 0) (z : Σ i, C i) :
    sectionDeriv u (fun t w ↦ η.toFun (u t) w (e t)) z = η.toFun (u 0) z (deriv e 0) := by
  have hc : IsSmoothFamily I fun _ : ℝ ↦ u 0 := isSmoothFamily_const (hu.contMDiff_apply 0)
  -- Split the variation into that of `t ↦ (u t, 0)` and that of `t ↦ (u 0, e t)`.
  rw [η.sectionDeriv_eq_smul_add_smul 1 1 hu hu hc he contDiff_const he rfl rfl he0.symm rfl
    (fun z ↦ by simp [variation_apply]) (by simp)]
  simp only [map_zero, sectionDeriv_zero (hu.continuous z).continuousAt, smul_zero, zero_add,
    one_smul]
  exact η.sectionDeriv_const_eq_toFun_deriv (u 0) ((he.differentiable (by simp)) 0) z

end Perturbation

/-- **The vertical linearization is linear in the variation.** Let `t ↦ (u t, e t)`,
`t ↦ (u₁ t, e₁ t)` and `t ↦ (u₂ t, e₂ t)` be smooth families with `u₁ 0 = u 0 = u₂ 0` and
`e₁ 0 = e 0 = e₂ 0`, such that the variation of `u` is `a` times that of `u₁` plus `b` times that
of `u₂` at every point, and `∂_t e t = a ∂_t e₁ t + b ∂_t e₂ t` at `t = 0`. Then the vertical
linearization along the first is `a` times that along the second plus `b` times that along the
third. -/
theorem linearization_eq_smul_add_smul [I.Boundaryless] (η : Perturbation C E J) (a b : ℝ)
    (hu : IsSmoothFamily I u) (hu₁ : IsSmoothFamily I u₁) (hu₂ : IsSmoothFamily I u₂)
    (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁) (he₂ : ContDiff ℝ ∞ e₂) (h₁ : u₁ 0 = u 0)
    (h₂ : u₂ 0 = u 0) (he₁0 : e₁ 0 = e 0) (he₂0 : e₂ 0 = e 0)
    (hξ : ∀ z, variation I u z = HAdd.hAdd (α := TangentSpace I (u 0 z))
      (β := TangentSpace I (u 0 z)) (a • variation I u₁ z) (b • variation I u₂ z))
    (hė : deriv e 0 = a • deriv e₁ 0 + b • deriv e₂ 0) (z : Σ i, C i) :
    linearization η u e z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (a • linearization η u₁ e₁ z) (b • linearization η u₂ e₂ z) := by
  obtain ⟨i, x⟩ := z
  have hd := sectionDeriv_delbar_eq_smul_add_smul J a b (hu.contMDiffAt i (0, x))
    (hu₁.contMDiffAt i (0, x)) (hu₂.contMDiffAt i (0, x))
    (.of_forall fun y ↦ ⟨congrFun h₁ _, congrFun h₂ _, by
      simpa only [variation_apply] using hξ ⟨i, y⟩⟩)
  rw [linearization_eq_add η hu he, linearization_eq_add η hu₁ he₁,
    linearization_eq_add η hu₂ he₂, hd,
    η.sectionDeriv_eq_smul_add_smul a b hu hu₁ hu₂ he he₁ he₂ h₁ h₂ he₁0 he₂0 hξ hė]
  -- All the maps here are maps `ℂ →L[ℝ] E'` by definition of the tangent spaces.
  have key (D₁ D₂ N₁ N₂ : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u 0 ⟨i, x⟩)) :
      (a • D₁ + b • D₂) + (a • N₁ + b • N₂) = a • (D₁ + N₁) + b • (D₂ + N₂) := by
    module
  exact key _ _ _ _

/-- **The vertical linearization along a moving parameter.** Along the constant family of maps
`t ↦ u₀` and a smooth family of parameters `e`, the vertical linearization at `z` is
`η u₀ z (∂_t e t)`: the term `∂bar_J u₀` does not move, and `η u₀ z` is linear in the parameter. -/
theorem linearization_const_eq_toFun_deriv [I.Boundaryless] (η : Perturbation C E J)
    (u₀ : (Σ i, C i) → M) (hc : IsSmoothFamily I fun _ : ℝ ↦ u₀) (he : ContDiff ℝ ∞ e)
    (z : Σ i, C i) :
    linearization η (fun _ ↦ u₀) e z = η.toFun u₀ z (deriv e 0) := by
  rw [linearization_eq_add η hc he, η.sectionDeriv_const_eq_toFun_deriv u₀
    ((he.differentiable (by simp)) 0), sectionDeriv_const]
  -- The derivative of the constant `∂bar_J u₀` is taken in `ℂ →L[ℝ] E'`.
  exact (congrArg (· + η.toFun u₀ z (deriv e 0))
    (deriv_const (𝕜 := ℝ) (F := ℂ →L[ℝ] E') (0 : ℝ) _)).trans (zero_add _)

/-- **The vertical linearization splits into a part along the maps and one along the parameter.**
Along a smooth family `t ↦ (u t, e t)`, the vertical linearization at `z` is that along
`t ↦ (u t, e 0)`, with the parameter frozen, plus `η (u 0) z (∂_t e t)`. -/
theorem linearization_eq_linearization_const_add [I.Boundaryless] (η : Perturbation C E J)
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (z : Σ i, C i) :
    linearization η u e z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (linearization η u (fun _ ↦ e 0) z) (η.toFun (u 0) z (deriv e 0)) := by
  have hc : IsSmoothFamily I fun _ : ℝ ↦ u 0 := isSmoothFamily_const (hu.contMDiff_apply 0)
  -- Split the variation into that of `t ↦ (u t, e 0)` and that of `t ↦ (u 0, e t)`.
  rw [linearization_eq_smul_add_smul η 1 1 hu hu hc he contDiff_const he rfl rfl rfl rfl
    (fun z ↦ by simp [variation_apply]) (by simp), one_smul, one_smul,
    linearization_const_eq_toFun_deriv η (u 0) hc he]

end StableMap

end SymplecticGeometry

end

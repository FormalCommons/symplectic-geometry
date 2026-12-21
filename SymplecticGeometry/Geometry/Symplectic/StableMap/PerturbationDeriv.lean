/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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

* `SymplecticGeometry.StableMap.Perturbation.sectionDeriv_eq_toFun_deriv_of_eq_zero`: along a
  smooth family with `e 0 = 0`, the derivative of the perturbation term is `η (u 0) z (∂_t e t)`.
  It follows from the first, applied to the families `t ↦ (u t, 0)` and `t ↦ (u 0, e t)`.

The derivative of a perturbation term along an unfolding also changes through the parameter on
which the term depends, such as the positions of marks. For this:

* `SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`: for a family of the
  form `s t z = G (y t) (u t z)`, with `y t` a point of a manifold `P` moving differentiably and
  `G` differentiable in the trivialization of the tangent bundle at `u 0 z`, the derivative of
  `s` is that of the family with the parameter frozen at `y 0`, plus the derivative of
  `p ↦ G p (u 0 z)` on the velocity of `y`. Both sides are read in the chart at `u 0 z`
  (`SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`), where this is the chain rule
  through `t ↦ (y t, u t z)`, split into partial derivatives
  (`MDifferentiableAt.hasMFDerivAt_comp_prodMk`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 9.2.
-/

public section

open scoped Manifold ContDiff Topology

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

section Parameter

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold I 1 M]
  {s s₀ : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)} {z : Σ i, C i}

omit [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] in
/-- **The derivative of a family of sections through a moving parameter.** Let
`G p q : ℂ →L[ℝ] T_q M` depend on a point `p` of a manifold `P` and on `q : M`, and let
`q₀ = u 0 z`. Suppose that the reading `(p, q) ↦ τ_q ∘ G p q` of `G` in the trivialization `τ`
of the tangent bundle at `q₀` is differentiable at `(y 0, q₀)`, and that `t ↦ y t` and
`t ↦ u t z` are differentiable at `0`. If `s t z = G (y t) (u t z)` and
`s₀ t z = G (y 0) (u t z)` for `t` near `0`, then the derivative of `s` at `z` is that of `s₀`,
in which the parameter is frozen at `y 0`, plus the derivative of `p ↦ G p q₀` at `y 0` on the
velocity of `y` at `0`: the sum of the two partial derivatives. -/
theorem sectionDeriv_eq_sectionDeriv_add_mfderiv (G : P → ∀ q : M, ℂ →L[ℝ] TangentSpace I q)
    {y : ℝ → P}
    (hG : MDifferentiableAt (IP.prod I) 𝓘(ℝ, ℂ →L[ℝ] E')
      (fun x : P × M ↦ (trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ
        x.2 ∘L G x.1 x.2) (y 0, u 0 z))
    (hy : MDifferentiableAt 𝓘(ℝ) IP y 0) (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t z = G (y t) (u t z))
    (hs₀ : ∀ᶠ t in 𝓝 0, s₀ t z = G (y 0) (u t z)) :
    sectionDeriv u s z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (sectionDeriv u s₀ z)
        (mfderiv (M' := ℂ →L[ℝ] E') IP 𝓘(ℝ, ℂ →L[ℝ] E') (fun p ↦ G p (u 0 z)) (y 0)
          (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ))) := by
  set q₀ := u 0 z
  set Φ : P × M → ℂ →L[ℝ] E' := fun x ↦
    (trivializationAt E' (TangentSpace I) q₀).continuousLinearMapAt ℝ x.2 ∘L G x.1 x.2
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), u t z ∈ (chartAt H' q₀).source :=
    hu.continuousAt.preimage_mem_nhds ((chartAt H' q₀).open_source.mem_nhds
      (mem_chart_source H' q₀))
  -- In the chart at `q₀`, the two families read as `Φ` along `t ↦ (y t, u t z)` and
  -- `t ↦ (y 0, u t z)`.
  have h₁ : sectionInChart q₀ u s z =ᶠ[𝓝 0] fun t ↦ Φ (y t, u t z) := by
    filter_upwards [hsrc, hs] with t ht hst
    rw [sectionInChart_def, hst, ← TangentBundle.continuousLinearMapAt_trivializationAt ht]
    -- `Φ` is this composite by definition.
    rfl
  have h₂ : sectionInChart q₀ u s₀ z =ᶠ[𝓝 0] fun t ↦ Φ (y 0, u t z) := by
    filter_upwards [hsrc, hs₀] with t ht hst
    rw [sectionInChart_def, hst, ← TangentBundle.continuousLinearMapAt_trivializationAt ht]
    -- `Φ` is this composite by definition.
    rfl
  have hG₂ : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀ :=
    hG.comp q₀ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- The chain rule through `t ↦ (y t, u t z)`, split into the two partial derivatives.
  have hd₁ : deriv (fun t ↦ Φ (y t, u t z)) 0 =
      mfderiv IP 𝓘(ℝ, ℂ →L[ℝ] E') (fun p ↦ Φ (p, q₀)) (y 0) (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) +
        mfderiv I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀
          (mfderiv 𝓘(ℝ) I (fun t ↦ u t z) 0 (1 : ℝ)) := by
    rw [← mvfderiv_apply_one_eq_deriv]
    refine (congrArg (fun L ↦ L (1 : ℝ))
      (hG.hasMFDerivAt_comp_prodMk hy.hasMFDerivAt hu.hasMFDerivAt).mfderiv).trans ?_
    exact (IsAddApply.add_apply _ _ _).trans (congrArg₂ _ (ContinuousLinearMap.comp_apply _ _ _)
      (ContinuousLinearMap.comp_apply _ _ _))
  have hd₂ : deriv (fun t ↦ Φ (y 0, u t z)) 0 =
      mfderiv I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀
        (mfderiv 𝓘(ℝ) I (fun t ↦ u t z) 0 (1 : ℝ)) := by
    rw [← mvfderiv_apply_one_eq_deriv]
    exact (congrArg (fun L ↦ L (1 : ℝ))
      (hG₂.hasMFDerivAt.comp (0 : ℝ) hu.hasMFDerivAt).mfderiv).trans
        (ContinuousLinearMap.comp_apply _ _ _)
  have hself : (fun p ↦ Φ (p, q₀)) = fun p ↦ G p q₀ := by
    funext p
    ext v
    exact Manifold.continuousLinearMapAt_trivializationAt_self q₀ _
  rw [sectionDeriv_eq_deriv_self hu.continuousAt, sectionDeriv_eq_deriv_self hu.continuousAt,
    h₁.deriv_eq, h₂.deriv_eq, hd₁, hd₂, hself]
  exact add_comm _ _

end Parameter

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
  rw [sectionDeriv_const]
  -- The derivative is computed in `ℂ →L[ℝ] E'`: Lean finds no norm on the maps between the
  -- tangent spaces, which are that space only by definition.
  exact (HasFDerivAt.comp_hasDerivAt (E := ℂ →L[ℝ] E') (0 : ℝ) (η.toFun (u 0) z).hasFDerivAt
    ((he.differentiable (by simp)) 0).hasDerivAt).deriv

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

end StableMap

end SymplecticGeometry

end

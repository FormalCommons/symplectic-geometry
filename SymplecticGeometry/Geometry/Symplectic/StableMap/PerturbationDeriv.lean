/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization

/-!
# The derivative of a perturbation term is linear in the variation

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

It is the part for `η` of `SymplecticGeometry.StableMap.linearization_eq_smul_add_smul`, which
needs the linearity of the derivative of `∂bar_J` as well
(`SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_smul_add_smul`) and so a manifold `M`
without boundary; this statement holds on any manifold.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 9.2.
-/

public section

open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

namespace StableMap

namespace Perturbation

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : SmoothAlmostComplexStructure I M}
  {u u₁ u₂ : ℝ → (Σ i, C i) → M} {e e₁ e₂ : ℝ → E}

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

end Perturbation

end StableMap

end SymplecticGeometry

end

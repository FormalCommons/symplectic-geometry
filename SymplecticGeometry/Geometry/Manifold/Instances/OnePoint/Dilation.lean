/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Biholomorphisms of the Riemann sphere fixing `0` and `∞`

A biholomorphism of the Riemann sphere `OnePoint ℂ` that fixes `0` and `∞` is a dilation
`z ↦ a * z` by a unit `a : ℂˣ`. This is the specialization to `b = 0` of Tau Ceti's
`Diffeomorph.exists_apply_coe_eq_mul_add`, by which a biholomorphism fixing `∞` is affine; the
group-theoretic counterpart for Möbius transformations is Tau Ceti's
`OnePoint.pglFixingZeroInftyEquiv`.

## Main results

* `Diffeomorph.exists_apply_coe_eq_mul`: a biholomorphism of the Riemann sphere fixing `0` and
  `∞` is `z ↦ a * z` on `ℂ` for some `a : ℂˣ`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, for the Möbius transformations of the Riemann sphere.
-/

public section

open OnePoint
open scoped Manifold

namespace Diffeomorph

variable {n : WithTop ℕ∞}

/-- **A biholomorphism of the Riemann sphere fixing `0` and `∞` is a dilation**: it is
`z ↦ a * z` on `ℂ`, for some unit `a`. -/
theorem exists_apply_coe_eq_mul (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (hn : n ≠ 0)
    (h0 : f (0 : ℂ) = (0 : ℂ)) (hinf : f ∞ = ∞) :
    ∃ a : ℂˣ, ∀ z : ℂ, f z = ((a * z : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, b, ha, hab⟩ := f.exists_apply_coe_eq_mul_add hn hinf
  have hb : b = 0 := by simpa using (hab 0).symm.trans h0
  exact ⟨Units.mk0 a ha, fun z ↦ by simp [hab, hb]⟩

end Diffeomorph

end

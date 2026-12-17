/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
import SymplecticGeometry.Geometry.Symplectic.LinearMoser
import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Smooth paths of symplectic frames

A `Cⁿ⁺¹` path `t ↦ ω t` of nondegenerate skew forms on `StdSpace ι` that starts at the standard
form `ω₀ = stdForm ι` is trivialized by a `Cⁿ⁺¹` path of frames `P t`, that is,
`ω t (P t v) (P t w) = ω₀ v w`, which starts at the identity and ends at any prescribed frame `B`
of `ω 1`.

* `SymplecticGeometry.exists_contDiff_path_apply_eq_stdForm`: such a path `P` exists, of class
  `Cⁿ⁺¹`, with `P 0 = 1` and `P 1 = B`.

The linear Moser lemma `exists_contDiff_isUnit_apply_eq` gives a `Cⁿ⁺¹` path `Ψ` with
`Ψ 0 = 1` and `(Ψ t)^* (ω t) = ω₀`. The map `(Ψ 1)⁻¹ B` preserves `ω₀`, so Tau Ceti's
`TauCeti.SymplecticForm.exists_contDiff_symplectic_path` joins `1` to it by a smooth path `S` of
linear maps preserving `ω₀`. Then `P t = Ψ t ∘ S t`. This is the
linear algebra of the frames along a path of centres, for the case of radius zero of
McDuff–Salamon, Theorem 3.3.1.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- **Smooth symplectic frames along a path of forms.** A `Cⁿ⁺¹` path `t ↦ ω t` of nondegenerate
skew forms on `StdSpace ι` with `ω 0 = ω₀` is trivialized by a `Cⁿ⁺¹` path `P` of linear maps,
`ω t (P t v) (P t w) = ω₀ v w`, that starts at `P 0 = 1` and ends at any given `B` with
`B^* (ω 1) = ω₀`. The smooth case is `n = ⊤`. -/
theorem exists_contDiff_path_apply_eq_stdForm {n : ℕ∞}
    {ω : ℝ → StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℝ} (hω : ContDiff ℝ (n + 1) ω)
    (hskew : ∀ t v w, ω t v w = -ω t w v) (hnd : ∀ t, (ω t).toBilinForm.Nondegenerate)
    (h₀ : ∀ v w, ω 0 v w = stdForm ι v w)
    {B : StdSpace ι →L[ℝ] StdSpace ι} (hB : ∀ v w, ω 1 (B v) (B w) = stdForm ι v w) :
    ∃ P : ℝ → StdSpace ι →L[ℝ] StdSpace ι, ContDiff ℝ (n + 1) P ∧ P 0 = 1 ∧ P 1 = B ∧
      ∀ t v w, ω t (P t v) (P t w) = stdForm ι v w := by
  classical
  obtain ⟨Ψ, hΨ, hΨ0, hΨu, hΨω⟩ := exists_contDiff_isUnit_apply_eq hω hskew hnd
  obtain ⟨u, hu⟩ := hΨu 1
  set L : StdSpace ι →L[ℝ] StdSpace ι := ↑u⁻¹ * B
  have hΨL (v : StdSpace ι) : Ψ 1 (L v) = B v := by
    rw [← hu, mul_apply_eq_comp, ContinuousLinearMap.units_apply_inv_apply]
  have hL (v w : StdSpace ι) : stdForm ι (L v) (L w) = stdForm ι v w :=
    calc stdForm ι (L v) (L w) = ω 1 (Ψ 1 (L v)) (Ψ 1 (L w)) := by rw [hΨω, h₀]
      _ = stdForm ι v w := by rw [hΨL, hΨL, hB]
  obtain ⟨S, hS, hSω, hS0, hS1⟩ := (stdForm ι).exists_contDiff_symplectic_path L hL
  refine ⟨fun t ↦ Ψ t * S t, hΨ.mul (hS.of_le (mod_cast le_top)), ?_, ?_, fun t v w ↦ ?_⟩
  · dsimp only
    rw [hΨ0, hS0 0 le_rfl, one_mul]
  · ext1 v
    rw [mul_apply_eq_comp, hS1 1 le_rfl, hΨL]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨω, h₀, hSω]

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The energy of a cylinder from the limits of its rectangle terms

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold, `K = K_s ds + K_t dt` a `C¹`
perturbation with `K_t = H₀` for `s ≤ -c₀` and `K_t = H₁` for `s ≥ c₀`, and `u` a `C¹` map of the
plane whose energy density and curvature term are integrable over the strip `ℝ × [0, 1]`. On each
rectangle `[-T, T] × [0, 1]` with `T ≥ |c₀|` the energy of `u` is its symplectic area there plus
the Hamiltonian terms of the loops at `s = ±T` minus the curvature term
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`). So if the area over
`[-T, T] × [0, 1]` converges to `A`, and the Hamiltonian terms at `s = T` and `s = -T` to `L₁` and
`L₀`, then

`∫ E = A + L₁ - L₀ - ∫ R_K(u)`

over the strip. This is the step shared by the energy identities of a Floer cylinder at cap
classes (`Moduli/Limit/CapClassEnergy.lean`) and through its class of cylinders
(`Moduli/Limit/CylinderClassEnergy.lean`), which differ only in how they compute the three limits.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_of_tendsto`: the identity
  above.

The theorem is in Tau Ceti's namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, next to
`integral_floerEnergyDensity_Icc_prod`.

**The proof** follows the private step `tendsto_setIntegral_floerEnergyDensity_Icc_prod` of
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`
(`TauCeti/Geometry/Symplectic/Floer/CylinderAction/CapClass.lean`), with the limits of the area and
of the Hamiltonian terms taken as hypotheses.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 12.1 (the energy of Floer cylinders)
-/

public section

open Set Function MeasureTheory Filter Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M}

/-- **The energy of a cylinder from the limits of its rectangle terms.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold. Take a `C¹` perturbation
`K = K_s ds + K_t dt` whose `dt` part is `H₀` for `s ≤ -c₀` and `H₁` for `s ≥ c₀`. Let `u` be a
`C¹` map along whose two edges the `ds` components agree, whose energy density and curvature term
are integrable over the strip `ℝ × [0, 1]`. If, as `T → ∞`, the integral of `ω` over `u` on
`[-T, T] × [0, 1]` tends to `A`, `∫₀¹ H₁(t, u(T, t)) dt` to `L₁` and `∫₀¹ H₀(t, u(-T, t)) dt` to
`L₀`, then

`∫ E = A + L₁ - L₀ - ∫ R_K(u)`

over the strip. -/
theorem integral_floerEnergyDensity_eq_of_tendsto (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    {A L₀ L₁ : ℝ} (hA : Tendsto (fun T ↦ rectangleIntegral ω.val u (-T, 0) (T, 1)) atTop (𝓝 A))
    (hL₀ : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..1, H₀ t (u (-T, t))) atTop (𝓝 L₀))
    (hL₁ : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..1, H₁ t (u (T, t))) atTop (𝓝 L₁)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      A + L₁ - L₀ - ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  have hRT := tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hR
  refine tendsto_nhds_unique
    (tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hE)
    ((((hA.add hL₁).sub hL₀).sub hRT).congr' ?_)
  -- Far out on the ends, the energy identity holds on the rectangle `[-T, T] × [0, 1]`.
  filter_upwards [eventually_ge_atTop |c₀|] with T hT
  have hT₀ : 0 ≤ T := (abs_nonneg c₀).trans hT
  dsimp only [id]
  rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ hu (fun s _ ↦ hKsu s)
    (by linarith) (by linarith [le_abs_self c₀]) (by linarith [le_abs_self c₀])]
  simp only [eval₂_mfderiv_stdComplexLine ω]
  rw [← (ω.isSmoothForm.of_le (by norm_num)).setIntegral_eq_rectangleIntegral hu
    (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩), ← Icc_prod_Icc]

end TauCeti.SmoothTwoForm.IsNondegenerate

end

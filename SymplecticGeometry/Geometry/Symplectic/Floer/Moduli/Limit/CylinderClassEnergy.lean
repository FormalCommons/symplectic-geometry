/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderClassArea
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence
import TauCeti.Topology.Constructions.SumProd

/-!
# The energy of a Floer cylinder through its class of cylinders

Let `u : ℝ × ℝ → M` be smooth with `u (s, t + 1) = u (s, t)`, and let its loops tend in `C¹`, in
local charts, to smooth loops `x` as `s → -∞` and `y` as `s → +∞`
(`SymplecticGeometry.Floer.TendstoLoopC1`), with loops `x y : C(AddCircle (1 : ℝ), M)` and no
caps. For a closed nondegenerate two-form `ω` and a perturbation `K = K_s ds + K_t dt` equal to
`H₀ dt` far below and to `H₁ dt` far above, the energy of `u` over `ℝ × [0, 1]` is

`∫ E = a(β) + ∫₀¹ H₁(y t) dt - ∫₀¹ H₀(x t) dt - ∫ R_K(u)`,

where `β` is the class of cylinders `SymplecticGeometry.CylinderClass.ofAsymptotic` of `u` from
`x` to `y`, and `a(β)` its area `SymplecticGeometry.CylinderClass.area`. The area enters with the
sign `+`: it is the limit of the rectangle integrals `∫_{[-T, T] × [0, 1]} u^* ω`, oriented by
`s` first and `t` second.

## Main results

* `SymplecticGeometry.tendsto_intervalIntegral_of_tendsto_toLoop`: the Hamiltonian terms of the
  loops of a cylinder converge to the Hamiltonian term of their limit loop.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_area_ofAsymptotic`: the
  energy identity above.

The theorem is in Tau Ceti's namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, next to its
counterpart at cap classes, `integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`
(`Moduli/Limit/CapClassEnergy.lean`).

**The proof** adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` (with
its private step `tendsto_setIntegral_floerEnergyDensity_Icc_prod`), with the same steps, as
`Moduli/Limit/CapClassEnergy.lean` does: far out on the ends, the energy over
`[-T, T] × [0, 1]` is the area over that rectangle plus the Hamiltonian terms of the loops at
`±T` minus the curvature term
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`).
The limit of the area term is the area of the class of `u`
(`SymplecticGeometry.CylinderClass.tendsto_rectangleIntegral_ofAsymptotic`), in place of the
change of area of a cap class carried along `u`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 12.1 (the energy of Floer cylinders)
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Set Function MeasureTheory Filter Topology
open scoped Manifold

namespace SymplecticGeometry

/-- **The Hamiltonian terms of the loops of an asymptotic cylinder converge.** Let `w` be a
continuous cylinder whose values converge, near every `t ∈ [0, 1]` and along a countably
generated filter `l` in `s`, to the loop `x : C(AddCircle 1, X)` at `t`. Then for a continuous
time-dependent function `H`, the integrals `∫₀¹ H t (w (s, t)) dt` converge along `l` to
`∫₀¹ H t (x t) dt`. -/
theorem tendsto_intervalIntegral_of_tendsto_toLoop {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ → X → F} (hH : Continuous (uncurry H))
    {w : ℝ × ℝ → X} (hw : Continuous w) {l : Filter ℝ} [l.IsCountablyGenerated]
    {x : C(AddCircle (1 : ℝ), X)}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) :
    Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H t (w (s, t))) l
      (𝓝 (∫ t in (0 : ℝ)..1, H t (x t))) := by
  refine TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod (γ := fun s t ↦ w (s, t)) hH
    (Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ w (s, t)).continuousOn)
    fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simpa using (h ⟨t, ht⟩).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end SymplecticGeometry

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open SymplecticGeometry SymplecticGeometry.Floer

-- `ω` names the symplectic form here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [SigmaCompactSpace M] [T2Space M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {H₀ H₁ : ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M}

/-- **The energy identity of a cylinder through its class of cylinders.** Let `ω` be a closed
nondegenerate two-form on a σ-compact manifold `M`. Let `K = K_s ds + K_t dt` be a `C¹`
perturbation with `K_t = H₀` for `s ≤ -c₀` and `K_t = H₁` for `s ≥ c₀`, whose `ds` components
agree along the two edges of `u`. Let `u` be a smooth map of period one in its second coordinate
whose energy density and curvature term are integrable over the cylinder `ℝ × [0, 1]`, and whose
loops converge in `C¹`, in the charts at the points of the limit loop, to the smooth loop `x` as
`s → -∞` and to the smooth loop `y` as `s → ∞`. Then

`∫ E = a(β) + ∫₀¹ H₁(y t) dt - ∫₀¹ H₀(x t) dt - ∫ R_K(u)`,

where `β` is the class `SymplecticGeometry.CylinderClass.ofAsymptotic` of `u`, a class of
cylinders from `x` to `y`, and `a(β)` its area `SymplecticGeometry.CylinderClass.area` for `ω`:
the area is added.

This is `integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist` with the ends read as
loops without caps, and the area of the class of `u` in place of the capped actions and the
change of area of the cap class carried along `u`. -/
theorem integral_floerEnergyDensity_eq_area_ofAsymptotic (hω : ω.IsNondegenerate)
    (hωc : ω ∈ closedForms I M 2)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    {x y : C(AddCircle (1 : ℝ), M)}
    (hx : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ ↦ y t)
    (hconv₀ : TendstoLoopC1 I u (fun t ↦ x t) atBot)
    (hconv₁ : TendstoLoopC1 I u (fun t ↦ y t) atTop) {hw : Continuous u}
    {hloop : ∀ s, u (s, 0) = u (s, 1)}
    {h₀ : ∀ t : unitInterval, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁ : ∀ t : unitInterval, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      CylinderClass.area ⟨ω, hωc⟩ (CylinderClass.ofAsymptotic hw hloop h₀ h₁) +
        (∫ t in (0 : ℝ)..1, H₁ t (y t)) - (∫ t in (0 : ℝ)..1, H₀ t (x t)) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₀ (-c₀, t) le_rfl
  have hH₁c : Continuous (uncurry H₁) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₁ (c₀, t) le_rfl
  -- The symplectic area over `[-T, T] × [0, 1]` converges to the area of the class of `u`.
  have hA := CylinderClass.tendsto_rectangleIntegral_ofAsymptotic ⟨ω, hωc⟩ hu hper hx hy hconv₀
    hconv₁ (hw := hw) (hloop := hloop) (h₀ := h₀) (h₁ := h₁)
  -- The Hamiltonian terms at the two ends converge to those of the limit loops.
  have hh₁ := tendsto_intervalIntegral_of_tendsto_toLoop hH₁c hw h₁
  have hh₀ := (tendsto_intervalIntegral_of_tendsto_toLoop hH₀c hw h₀).comp
    tendsto_neg_atTop_atBot
  have hRT := tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hR
  refine tendsto_nhds_unique
    (tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hE)
    ((((hA.add hh₁).sub hh₀).sub hRT).congr' ?_)
  -- Far out on the ends, the energy identity holds on the rectangle `[-T, T] × [0, 1]`.
  filter_upwards [eventually_ge_atTop |c₀|] with T hT
  have hT₀ : 0 ≤ T := (abs_nonneg c₀).trans hT
  dsimp only [id]
  rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ (hu.of_le (by simp))
    (fun s _ ↦ hKsu s) (by linarith) (by linarith [le_abs_self c₀])
    (by linarith [le_abs_self c₀])]
  simp only [eval₂_mfderiv_stdComplexLine ω, comp_apply]
  rw [← (ω.isSmoothForm.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
    (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩), ← Icc_prod_Icc]

end TauCeti.SmoothTwoForm.IsNondegenerate

end

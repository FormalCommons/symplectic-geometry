/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CapClassEnergy
public import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity

/-!
# The energy identity of one cylinder at disc classes

Let `u : ℝ × ℝ → M` be a smooth cylinder, of period one in `t`, into a closed symplectic manifold,
whose loops converge to a contractible orbit `x` of the Hamiltonian `H₀` as `s → -∞` and to an
orbit `y` of `H₁` as `s → ∞`, in `C¹` through charts. This file writes the energy of `u`, for a
perturbation `K = K_s ds + K_t dt` which is `-H₀ dt` near `s = -∞` and `-H₁ dt` near `s = ∞`, in
terms of the action `SymplecticGeometry.Floer.DiscCappedOrbit.action` of the capped orbits and of
the transport of disc classes along `u`, `SymplecticGeometry.Floer.DiscClass.transportCylinder`:

`∫ E(u) = a⟨x, q⟩ - a⟨y, q ⊔ u⟩ - ∫ R_K(u)`

for every disc class `q` of `x`
(`SymplecticGeometry.Floer.DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action`).
That theorem asks for the convergence at each end in one partial diffeomorphism whose source
contains the whole orbit; its counterpart
`DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`
asks only for the convergence in the charts at the points of the orbit, in the form that
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot`
and `..._atTop` give at the ends of a Floer cylinder, and has the same proof, through the
cap-class identity of `Limit/CapClassEnergy.lean`.

**Signs.** The library's orbits of `H` are those of Tau Ceti's field
`ω.hamiltonianVectorField (-H)`, which satisfies `ι(X_H) ω = -dH` for nondegenerate `ω`, and its
action on the class of a disc `x̄` is `∫₀¹ H_t(x(t)) dt - ∫ x̄^* ω`
(`SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc`); so the perturbation is written with
Tau Ceti's sign, `K_t = -H`. For an `s`-dependent Hamiltonian, `K = -H_s dt`, Tau Ceti's curvature
is `R_K = -∂_s H_s` (`TauCeti.SmoothTwoForm.hamiltonianCurvature_zero_left`), and the identity reads
`∫ E(u) = a⟨x, q⟩ - a⟨y, q ⊔ u⟩ + ∫ ∂_s H_s(u)`. For `s`-independent data the energy is the drop of
the action from the end at `s = -∞` to the end at `s = ∞`, as for the negative gradient flow of
the action.

**The proof.** Every disc class is a translate of the class of a raw cap `D`, and both sides of
the identity move by the area of the translating class. For a raw cap `D`, the free homotopy
`TauCeti.cylinderLoopHomotopy` along which Tau Ceti carries caps of `y` back to caps of `x` is the
reverse of the homotopy `TauCeti.asymptoticLoopHomotopy` behind `transportCylinder`
(`TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy`), so the cap of `y` carried from
`D` goes back to `D`. Tau Ceti's energy identity at cap classes
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`), at the
cap classes of these two caps, then has no area term, and its actions are those of the raw caps
(`TauCeti.Floer.SphericalCapClass.action_mk`). This step, from an identity at all pairs of cap
classes to the identity at disc classes, is
`DiscCappedOrbit.eq_action_sub_action_transportCylinder_of_sphericalCapClass`,
from which both energy identities follow.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 12.1 (capped orbits and the energy of Floer cylinders)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1 (the capped orbits and their action)
-/

public section

open Set Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup TauCeti
  TauCeti.Floer
open scoped Topology Manifold

namespace SymplecticGeometry.Floer.DiscCappedOrbit

variable {E G V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {H₀ H₁ : ℝ → M → ℝ} {Ks Kt : ℝ × ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M}
  {x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H₀ t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H₁ t)) 1}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}

/-- **From cap classes to disc classes.** Let `u` be a continuous map of period one in its second
coordinate whose loops tend to the orbit `x` of `H₀` as `s → -∞` and to the orbit `y` of `H₁` as
`s → ∞`, and let `e` and `r` be real numbers. If for all cap classes `κ₀` of `x` and `κ₁` of `y`

`e = A_{-H₁}(y, κ₁) - A_{-H₀}(x, κ₀) + area(κ₁ ⊔_u -ᵥ κ₀) - r`,

where `A` is Tau Ceti's capped action `TauCeti.Floer.SphericalCapClass.action`, `κ₁ ⊔_u` is `κ₁`
carried back to `x` along `TauCeti.cylinderLoopHomotopy`, and `area` is evaluated on the class
of that difference (`TauCeti.Floer.PeriodGroup.area`), then for every disc class `q` of `x`,
carried along `u` to the disc class `q ⊔ u` of `y`,

`e = a⟨x, q⟩ - a⟨y, q ⊔ u⟩ - r`,

where `a` is the action `SymplecticGeometry.Floer.DiscCappedOrbit.action`. This is the step from
Tau Ceti's energy identities at cap classes to the library's at disc classes. -/
theorem eq_action_sub_action_transportCylinder_of_sphericalCapClass {e r : ℝ}
    (harea : ∀ z b, area (hurewiczIntHom M z 1 b) = sphereIntegralHom z hσ hdσ b)
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₀ p.1) p.2⟩ : TangentBundle I M)))
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₁ p.1) p.2⟩ : TangentBundle I M)))
    (hu : Continuous u) (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (h₀ : ∀ t : unitInterval, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (h₁ : ∀ t : unitInterval, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop y t)))
    (key : ∀ (κ₀ : SphericalCapClass area 0 (orbitLoop x))
      (κ₁ : SphericalCapClass area 0 (orbitLoop y)),
      e = SphericalCapClass.action hσ hdσ (harea _) (-H₁) (exists_isSmoothBasedCap_orbitLoop hX₁ y)
          κ₁ -
        SphericalCapClass.action hσ hdσ (harea _) (-H₀) (exists_isSmoothBasedCap_orbitLoop hX₀ x)
          κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu
          (apply_mk_zero_eq_apply_mk_one hup)
          (tendsto_cylinderLoops_of_forall_tendsto hu (γ := (orbitLoop x).toContinuousMap) h₀)
          (tendsto_cylinderLoops_of_forall_tendsto hu (γ := (orbitLoop y).toContinuousMap) h₁))
          κ₁ -ᵥ κ₀) - r)
    (q : DiscClass x) :
    e = action hX₀ hσ hdσ harea ⟨x, q⟩ -
      action hX₁ hσ hdσ harea
        ⟨y, DiscClass.transportCylinder hu (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁ q⟩ - r := by
  obtain ⟨h, D, rfl⟩ := DiscClass.exists_vadd_mk q
  rw [DiscClass.transportCylinder_vadd, action_vadd, action_vadd, DiscClass.transportCylinder_mk,
    action_discClass_mk, action_discClass_mk]
  -- The identity at the cap classes of `D` and of the cap of `y` carried from `D`.
  have key := key (SphericalCapClass.mk area 0 D)
    (SphericalCapClass.mk area 0 (RawCap.transportAlong
      (asymptoticLoopHomotopy hu (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) D))
  -- Carrying that cap back along `u` returns `D`, so the class of `u` relative to the two cap
  -- classes is zero.
  rw [SphericalCapClass.transportAlong_mk, cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy _ _
      _ _ h₀ h₁, RawCap.transportAlong_symm_transportAlong,
    SphericalCapClass.vsub_eq_zero_iff_eq.2 rfl, map_zero, add_zero, SphericalCapClass.action_mk,
    SphericalCapClass.action_mk] at key
  rw [key]
  ring

/-- **The energy identity of a cylinder at disc classes.** Let `ω` be a closed nondegenerate
two-form on a compact manifold `M`, and `area` a homomorphism on `H₂(M; ℤ)` which is the integral
of `ω` on spherical classes. Let `x` be a contractible one-periodic orbit of the Hamiltonian
`H₀`, and `y` one of `H₁`, for Hamiltonians with smooth vector fields. Let `K = K_s ds + K_t dt` be
a `C¹` perturbation with `K_t = -H₀` for `s ≤ -c₀` and `K_t = -H₁` for `s ≥ c₀`, whose `ds`
components agree along the two edges of `u`. Let `u` be a smooth map of period one in its second
coordinate, with integrable energy density and curvature term over the cylinder `ℝ × [0, 1]`, such
that `u (s, t')` tends to `x t` as `s → -∞` and to `y t` as `s → ∞` when `t' → t`, and whose loops
converge in `C¹` through the charts `Φ₀` and `Φ₁` to the loops `ξ₀` and `ξ₁`. Then for every disc
class `q` of `x`, carried along `u` to the disc class `q ⊔ u` of `y`
(`SymplecticGeometry.Floer.DiscClass.transportCylinder`),

`∫ E(u) = a⟨x, q⟩ - a⟨y, q ⊔ u⟩ - ∫ R_K(u)`,

where `a` is the action `SymplecticGeometry.Floer.DiscCappedOrbit.action`. For `K = -H_s dt`, the
last term is `+ ∫ ∂_s H_s(u)` (`TauCeti.SmoothTwoForm.hamiltonianCurvature_zero_left`).

This is Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` written
with the library's disc classes, a torsor under all spherical classes, in place of Tau Ceti's cap
classes, which divide by the spheres of zero area and zero Chern number, and with the library's
sign of the Hamiltonian and of the action. -/
theorem integral_floerEnergyDensity_eq_action_sub_action (hω : ω.IsNondegenerate)
    (harea : ∀ z b, area (hurewiczIntHom M z 1 b) = sphereIntegralHom z hσ hdσ b)
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₀ p.1) p.2⟩ : TangentBundle I M)))
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₁ p.1) p.2⟩ : TangentBundle I M)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = -H₀ z.2)
    (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = -H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : ∀ t : unitInterval, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (h₁ : ∀ t : unitInterval, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop y t)))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (q : DiscClass x) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      action hX₀ hσ hdσ harea ⟨x, q⟩ -
        action hX₁ hσ hdσ harea
          ⟨y, DiscClass.transportCylinder hu.continuous (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁
            q⟩ -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) :=
  eq_action_sub_action_transportCylinder_of_sphericalCapClass harea hX₀ hX₁ hu.continuous hup h₀ h₁
    (fun κ₀ κ₁ ↦ hω.integral_floerEnergyDensity_eq_action_sub_action (H₀ := -H₀) (H₁ := -H₁)
      (c := 0) hKs hKt hK₀ hK₁ hu hup hKsu hE hR _ _ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁
      hsrc₁ hconv₁ (harea _) (harea _) _ _ κ₀ κ₁) q

/-- **The energy identity of a cylinder at disc classes, with local-chart ends.** Under the
hypotheses of `integral_floerEnergyDensity_eq_action_sub_action`, with its hypotheses on the
charts `Φ₀` and `Φ₁` replaced by the `C¹` convergence of the loops of `u` in local charts: for
every `t₀` there is `ρ > 0` such that, with `e` the extended chart at `x t₀`, eventually as
`s → -∞` the points `u (s, t)` lie in the source of `e` for `t ∈ [t₀ - ρ, t₀ + ρ]` and
`loopC1Dist e u x` tends to `0` uniformly there, and the same with the chart at `y t₀` as
`s → ∞`. Then for every disc class `q` of `x`,

`∫ E(u) = a⟨x, q⟩ - a⟨y, q ⊔ u⟩ - ∫ R_K(u)`.

The end hypotheses are those that
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot`
and `..._atTop` give at the ends of a Floer cylinder, also where no chart contains a whole orbit.
It is Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` with
these end hypotheses
(`IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`
in Tau Ceti's namespace `TauCeti.SmoothTwoForm`), written with the library's disc classes and
signs. -/
theorem integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist (hω : ω.IsNondegenerate)
    (harea : ∀ z b, area (hurewiczIntHom M z 1 b) = sphereIntegralHom z hσ hdσ b)
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₀ p.1) p.2⟩ : TangentBundle I M)))
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H₁ p.1) p.2⟩ : TangentBundle I M)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = -H₀ z.2)
    (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = -H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : ∀ t : unitInterval, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (h₁ : ∀ t : unitInterval, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop y t)))
    (hconv₀ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x.val t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x.val t₀)) u x.val) 0 atBot
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hconv₁ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (y.val t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (y.val t₀)) u y.val) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (q : DiscClass x) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      action hX₀ hσ hdσ harea ⟨x, q⟩ -
        action hX₁ hσ hdσ harea
          ⟨y, DiscClass.transportCylinder hu.continuous (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁
            q⟩ -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The orbits are smooth loops of period one.
  have hx := contractiblePeriodicSolutions_subset x.property
  have hy := contractiblePeriodicSolutions_subset y.property
  exact eq_action_sub_action_transportCylinder_of_sphericalCapClass harea hX₀ hX₁ hu.continuous
    hup h₀ h₁ (fun κ₀ κ₁ ↦ hω.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist
      (H₀ := -H₀) (H₁ := -H₁) (c := 0) hKs hKt hK₀ hK₁ hu hup hKsu hE hR _ _
      (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX₀
        (mem_periodicSolutions.1 hx).1) (periodic_of_mem_periodicSolutions hx) (orbitLoop_apply x)
      hconv₀
      (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX₁
        (mem_periodicSolutions.1 hy).1) (periodic_of_mem_periodicSolutions hy) (orbitLoop_apply y)
      hconv₁ (harea _) (harea _) _ _ κ₀ κ₁) q

end SymplecticGeometry.Floer.DiscCappedOrbit

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.CapClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndArea
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homotopy.CylinderLoops.Integral

/-!
# The energy of a cylinder at cap classes, with ends that converge in local charts

Let `u : ℝ × ℝ → M` be a smooth cylinder, of period one in `t`, into a compact manifold, whose
loops converge to smooth loops `x₀` as `s → -∞` and `x₁` as `s → ∞` in `C¹` in local charts: for
every `t₀` there is an interval `[t₀ - ρ, t₀ + ρ]` on which eventually `u (s, t)` lies in the
source of the extended chart at `x₀ t₀` (or `x₁ t₀`), and `loopC1Dist` there tends to `0`
uniformly. This is the form of the conclusions of
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atBot`
and `..._atTop`, which hold at every end of a Floer trajectory. Tau Ceti states the area of a cap
class carried along the whole cylinder, and the energy identity of the cylinder at cap classes,
under the `C¹` convergence in one partial diffeomorphism whose source contains the whole limit
loop. Such a chart need not exist around an orbit; this file states both results under the
local-chart convergence.

## Main results

* `SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area_of_loopC1Dist`:
  the integrals of a closed two-form `σ` over `u` on `[-T, T] × [0, 1]` converge to the area of a
  cap class carried along `u` minus its own area. This is Tau Ceti's
  `TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area` with
  local-chart ends.
* `IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`:
  the energy identity at cap classes,
  `∫ E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`. This is Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` with
  local-chart ends.

The theorems are in Tau Ceti's namespaces `TauCeti.Floer.SphericalCapClass` and
`TauCeti.SmoothTwoForm.IsNondegenerate`, next to their single-chart counterparts.

**The proofs** adapt those of Tau Ceti's
`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area` (with its
private step `tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub`), and of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` (with its
private step `tendsto_setIntegral_floerEnergyDensity_Icc_prod`), with the same steps. Only the
area of each half-cylinder used the single chart. For the upper half, this file uses
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist`. For
the lower half, the local-chart convergence of `u` as `s → -∞` gives the convergence of its loops
with their velocities in the tangent bundle
(`SymplecticGeometry.Floer.tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`), hence that
of the reflected cylinder `(s, t) ↦ u (-s, t)` as `s → ∞`, and this file applies
`RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_tendsto_tangentBundle`
to the reflection. The Hamiltonian terms of the energy need only `C⁰` convergence
(`TauCeti.tendsto_intervalIntegral_of_tendsto_cylinderLoops`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 12.1 (capped orbits and the energy of Floer cylinders)
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

open TauCeti.Manifold SymplecticGeometry.Floer

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {x₀ x₁ : ℝ → M}
  {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **The area of a cap lifted along a cylinder with local-chart ends, from two half-cylinders.**
Let `F₁` be a free homotopy of loops from `γ₁` to the loop `γ` of `u` at height `0` whose reverse
is traced by `u` along `[0, ∞)`, and `F₀` one from `γ` to `γ₀` traced by the reflected cylinder
`(s, t) ↦ u (-s, t)` along `[0, ∞)`. Then the integrals of `σ` over `u` on `[-T, T] × [0, 1]`
converge to the area of a raw cap of `γ₁` lifted along `F₁` and then `F₀`, minus its own area. -/
private theorem tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub_of_loopC1Dist
    (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hx₀ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₀) (hxp₀ : Periodic x₀ 1)
    (hconv₀ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₀ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₀ t₀)) u x₀) 0 atBot
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hx₁ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₁) (hxp₁ : Periodic x₁ 1)
    (hconv₁ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₁ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₁ t₀)) u x₁) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hγ₀ : ∀ t : unitInterval, γ₀ t = x₀ t) (hγ₁ : ∀ t : unitInterval, γ₁ t = x₁ t)
    (F₁ : ContinuousMap.HomotopyWith γ₁.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (hF₁ : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F₁.symm (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (F₀ : ContinuousMap.HomotopyWith γ.toContinuousMap γ₀.toContinuousMap fun g ↦ g 0 = g 1)
    (hF₀ : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F₀ (r, t) = u (-max (Real.log (r / (1 - r))) 0, t))
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (RawCap.area σ hc₀ (RawCap.transportAlong F₀ (RawCap.transportAlong F₁ D)) -
        RawCap.area σ hc₁ D)) := by
  -- The loop `γ` is smooth, and capped by `D` lifted along `F₁`, so it has a smooth based cap.
  have hc : ∃ v, IsSmoothBasedCap I γ v :=
    exists_isSmoothBasedCap_iff.2 ⟨RawCap.nonempty_iff.1 ⟨RawCap.transportAlong F₁ D⟩,
      fun t ↦ u (0, t), hu.comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun t ↦ hup (0, t), fun t ↦ (hγ t).symm⟩
  -- The upper half: lifting back along the reverse of `F₁` returns `D`.
  have h₁ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_loopC1Dist hσ hdσ hu
    hup hx₁ hxp₁ hconv₁ hγ₁ F₁.symm hF₁ hc hc₁ (RawCap.transportAlong F₁ D)
  rw [RawCap.transportAlong_symm_transportAlong] at h₁
  -- The lower half, traced by the reflected cylinder, whose loops converge with their velocities
  -- in the tangent bundle as `s → ∞`.
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ Prod.map Neg.neg id) :=
    hu.comp (contDiff_neg.prodMap contDiff_id).contMDiff
  have hlimv (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : Tendsto (fun p : ℝ × ℝ ↦
      (⟨(u ∘ Prod.map Neg.neg id) p,
        curveVelocity I (fun t ↦ (u ∘ Prod.map Neg.neg id) (p.1, t)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, curveVelocity I x₀ t⟩) := by
    obtain ⟨ρ, hρ, hsrc, hconv⟩ := hconv₀ t
    exact ((tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist hρ (hu.of_le (by simp))
      (hx₀.of_le (by simp)) hsrc hconv).comp
      (tendsto_neg_atTop_atBot.prodMap tendsto_id)).mono_left
      (prod_mono le_rfl nhdsWithin_le_nhds)
  have h₀ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_tendsto_tangentBundle
    hσ hdσ hv (fun z ↦ hup (-z.1, z.2)) hx₀ hxp₀ hlimv hγ₀ F₀ hF₀ hc hc₀
    (RawCap.transportAlong F₁ D)
  -- Reflecting the lower half reverses its rectangles, and the two halves add up.
  have h := h₁.sub h₀
  rw [sub_sub_sub_cancel_left] at h
  refine h.congr' (Eventually.of_forall fun T ↦ ?_)
  have hrefl := rectangleIntegral_comp_prodMap_neg_id σ (hu.mdifferentiable (by simp)) (0, 0) (T, 1)
  have hadd := rectangleIntegral_add_adjacent_fst (hσ.of_le (by norm_num)) (hu.of_le (by simp))
    (-T, 0) (T, 1) 0
  dsimp only at hrefl hadd ⊢
  rw [neg_zero] at hrefl
  rw [hrefl, ← hadd, rectangleIntegral_symm_fst σ u (-T) 0 0 1]
  abel

/-- **The area of a cap class lifted along a cylinder with local-chart ends, as a limit.** Let `u`
be a smooth map of the plane of period one in its second coordinate into a compact manifold, whose
loops converge in `C(I, M)` to `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, where `γ₀` and `γ₁` are the
loops of smooth loops `x₀` and `x₁` of period one. Suppose that the loops of `u` converge to `x₀`
and `x₁` in `C¹` in local charts: for every `t₀` there is `ρ > 0` such that, with `e` the extended
chart at `x₀ t₀`, eventually as `s → -∞` the points `u (s, t)` lie in the source of `e` for
`t ∈ [t₀ - ρ, t₀ + ρ]` and `loopC1Dist e u x₀` tends to `0` uniformly there, and the same at
`x₁ t₀` as `s → ∞`. Let `σ` be a closed `C¹` two-form and `ω` a homomorphism on `H₂(M; ℤ)` which
is the integral of `σ` on spherical classes based at the base points of `γ₀` and `γ₁`. If `γ₀`
and `γ₁` have smooth based caps, then for every cap class `q` of `γ₁` the integrals of `σ` over `u`
on `[-T, T] × [0, 1]` converge to the area of the cap class of `γ₀` lifted from `q` along `u` minus
the area of `q`.

This is Tau Ceti's
`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area` with the
convergence at each end read in the charts at the points of the limit loop, in place of one
partial diffeomorphism whose source contains the whole limit loop. -/
theorem tendsto_rectangleIntegral_area_transportAlong_sub_area_of_loopC1Dist
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hx₀ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₀) (hxp₀ : Periodic x₀ 1)
    (hγ₀ : ∀ t : unitInterval, γ₀ t = x₀ t)
    (hconv₀ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₀ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₀ t₀)) u x₀) 0 atBot
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hx₁ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₁) (hxp₁ : Periodic x₁ 1)
    (hγ₁ : ∀ t : unitInterval, γ₁ t = x₁ t)
    (hconv₁ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₁ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₁ t₀)) u x₁) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (area hσ hdσ hω₀ hc₀ (transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) q) - area hσ hdσ hω₁ hc₁ q)) := by
  induction q using induction_on with | h D => ?_
  -- Cut the cylinder at the height `0`, whose loop is `γ`.
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (u (0, 0)) (u (0, 0)), ∀ t : unitInterval, γ t = u (0, t) :=
    ⟨⟨⟨fun t ↦ u (0, t), hu.continuous.comp (by fun_prop)⟩, by simp,
      by simp [apply_mk_zero_eq_apply_mk_one hup]⟩, fun _ ↦ rfl⟩
  rw [← transportAlong_cylinderLoopHomotopy_min_transportAlong_max hu.continuous
      (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁ 0 hγ,
    transportAlong_mk, transportAlong_mk, area_mk, area_mk]
  refine tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub_of_loopC1Dist hσ hdσ hu
    hup hx₀ hxp₀ hconv₀ hx₁ hxp₁ hconv₁ hγ₀ hγ₁ _ (fun r t hr ↦ ?_) _ (fun r t hr ↦ ?_) hγ hc₀ hc₁
    D
  · -- The reversed upper half is traced by `u` along `[0, ∞)`.
    rw [ContinuousMap.HomotopyWith.symm_apply]
    conv_lhs => rw [← unitInterval.sigmoid_log_div_one_sub hr.1 hr.2]
    rw [cylinderLoopHomotopy_apply_symm_sigmoid]
  · -- The lower half is traced by the reflected cylinder along `[0, ∞)`.
    have hr' : r = unitInterval.symm (unitInterval.sigmoid (-Real.log (r / (1 - r)))) := by
      rw [unitInterval.sigmoid_neg, unitInterval.symm_symm,
        unitInterval.sigmoid_log_div_one_sub hr.1 hr.2]
    conv_lhs => rw [hr']
    rw [cylinderLoopHomotopy_apply_symm_sigmoid]
    simp only [← min_neg_neg, neg_zero]

end TauCeti.Floer.SphericalCapClass

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer SymplecticGeometry.Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Ks Kt : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M} {x₀ x₁ : ℝ → M}
  {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- **The energies over growing rectangles, with local-chart ends.** Under the hypotheses of
`integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`, without integrability of the
energy density, the energies of `u` over the rectangles `[-T, T] × [0, 1]` converge to
`A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`. -/
private theorem tendsto_setIntegral_floerEnergyDensity_Icc_prod_of_loopC1Dist
    (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hx₀ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₀) (hxp₀ : Periodic x₀ 1)
    (hγ₀ : ∀ t : unitInterval, γ₀ t = x₀ t)
    (hconv₀ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₀ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₀ t₀)) u x₀) 0 atBot
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hx₁ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₁) (hxp₁ : Periodic x₁ 1)
    (hγ₁ : ∀ t : unitInterval, γ₁ t = x₁ t)
    (hconv₁ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₁ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₁ t₀)) u x₁) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    Tendsto (fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) atTop
      (𝓝 (SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₀ (-c₀, t) le_rfl
  have hH₁c : Continuous (uncurry H₁) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₁ (c₀, t) le_rfl
  -- The symplectic area over `[-T, T] × [0, 1]` converges to the change of area along `u`.
  have hA := SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area_of_loopC1Dist
    hu hup h₀ h₁ hx₀ hxp₀ hγ₀ hconv₀ hx₁ hxp₁ hγ₁ hconv₁ ha₀ ha₁ hc₀ hc₁ κ₁
  -- The Hamiltonian terms at the two ends converge to those of the asymptotic loops.
  have hh₁ := tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₁c hu.continuous h₁
  have hh₀ := (tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₀c hu.continuous h₀).comp
    tendsto_neg_atTop_atBot
  have hRT := tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hR
  have hT := (((hA.add hh₁).sub hh₀).sub hRT).congr'
    (f₂ := fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) ?_
  · -- The limit is the combination of capped actions and the area of the class.
    convert hT using 2
    rw [SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
      ← SphericalCapClass.area_sub_area ha₀ hc₀]
    ring
  · -- Far out on the ends, the energy identity holds on the rectangle `[-T, T] × [0, 1]`.
    filter_upwards [eventually_ge_atTop |c₀|] with T hT
    have hT₀ : 0 ≤ T := (abs_nonneg c₀).trans hT
    rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ (hu.of_le (by simp))
      (fun s _ ↦ hKsu s) (by linarith) (by linarith [le_abs_self c₀])
      (by linarith [le_abs_self c₀])]
    simp only [eval₂_mfderiv_stdComplexLine ω, id, comp_apply]
    rw [← (hσ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩), ← Icc_prod_Icc]

/-- **The energy identity of a cylinder at cap classes, with local-chart ends.** Let `ω` be a
closed nondegenerate two-form on a compact manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)`
which is the integral of `ω` on spherical classes based at the base points of the loops `γ₀` and
`γ₁` below. Let `K = K_s ds + K_t dt` be a `C¹` perturbation with `K_t = H₀` for `s ≤ -c₀` and
`K_t = H₁` for `s ≥ c₀`, whose `ds` components agree along the two edges of `u`. Let `u` be a
smooth map of period one in its second coordinate whose energy density and curvature term are
integrable over the cylinder `ℝ × [0, 1]`, and whose loops converge in `C(I, M)` to `γ₀` as
`s → -∞` and `γ₁` as `s → ∞`. Let `γ₀` and `γ₁` be the loops of smooth loops `x₀` and `x₁` of
period one, to which the loops of `u` converge in `C¹` in the charts at their points, as in
`SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area_of_loopC1Dist`.
Then for cap classes `κ₀`, `κ₁` of these loops

`∫ E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action`, `κ₁ ⊔_u` the cap class
of `γ₀` lifted from `κ₁` along `u`, and `a(κ₁ ⊔_u -ᵥ κ₀)` the area `TauCeti.Floer.PeriodGroup.area`
of the class of `u` relative to the two cap classes.

This is Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` with the
convergence at each end read in the charts at the points of the limit loop, in place of one
partial diffeomorphism whose source contains the whole limit loop. -/
theorem integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hx₀ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₀) (hxp₀ : Periodic x₀ 1)
    (hγ₀ : ∀ t : unitInterval, γ₀ t = x₀ t)
    (hconv₀ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₀ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₀ t₀)) u x₀) 0 atBot
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (hx₁ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x₁) (hxp₁ : Periodic x₁ 1)
    (hγ₁ : ∀ t : unitInterval, γ₁ t = x₁ t)
    (hconv₁ : ∀ t₀, ∃ ρ > 0,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), u (s, t) ∈ (extChartAt I (x₁ t₀)).source) ∧
        TendstoUniformlyOn (loopC1Dist (extChartAt I (x₁ t₀)) u x₁) 0 atTop
          (Icc (t₀ - ρ) (t₀ + ρ)))
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) :=
  tendsto_nhds_unique
    (tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hE)
    (tendsto_setIntegral_floerEnergyDensity_Icc_prod_of_loopC1Dist hω hKs hKt hK₀ hK₁ hu hup hKsu
      hR h₀ h₁ hx₀ hxp₀ hγ₀ hconv₀ hx₁ hxp₁ hγ₁ hconv₁ ha₀ ha₁ hc₀ hc₁ κ₀ κ₁)

end TauCeti.SmoothTwoForm.IsNondegenerate

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# The complex-linear part dominates at the zeros of transverse pairs

Let `s` be a sequence of pairs `s k = (s⁰_k, s¹_k)` of sections of `PowerBundle P k`, seen as
sections of `PowerBundle P k ×ᵇ PowerBundle P k`, whose two component sequences are
asymptotically holomorphic and which is uniformly transverse with a constant `η > 0`
(`SymplecticGeometry.IsUniformlyTransversePair`). This file shows that, for `k` large, `s k` is
smooth and, at every zero `x` of `s k`, the complex-linear part of the linearization of `s k`
at `x` has a right inverse `g` with `‖∂̄‖ * ‖g‖ < 1`, where `∂̄` is the complex-antilinear part
of that linearization, for `J x` on `T_x M` and multiplication by `i` on the fibre
(`SymplecticGeometry.IsUniformlyTransversePair.eventually_exists_rightInverse_complexLinearPart`).
This is the domination hypothesis under which the zeros of a section of a complex vector bundle
are isolated and positive.

At a zero `x` the linearization of `s k` is the pair of the covariant derivatives
`powerConnection α k sⁱ_k x` (`CovariantDerivative.apply_eq_sectionLinearization` for each
component, and `TauCeti.sectionLinearization_prod`). Its complex-linear part is the
`(1,0)`-part `SymplecticGeometry.pairOneZeroPart J α k (s k) x`
(`SymplecticGeometry.pairOneZeroPart_eq_complexLinearPart_sectionLinearization`), and its
complex-antilinear part is the pair of the `(0,1)`-parts of the components
(`SymplecticGeometry.complexAntilinearPart_sectionLinearization_pair`). At a zero the norm of
`s k` vanishes, so uniform transversality gives a right inverse of the `(1,0)`-part of norm at
most `(2π k)^(-1/2) η⁻¹` (`SymplecticGeometry.le_pairTransversalityQuantity_iff`), while
asymptotic holomorphicity makes `(2π k)^(-1/2)` times the norm of each `(0,1)`-part smaller
than `η` for `k` large
(`RescaledUnitaryCharts.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt`).
The argument is that of
`SymplecticGeometry.IsUniformlyTransverse.eventually_norm_zeroOnePart_lt_norm_oneZeroPart` for a
single section, with the operator norm of the `(1,0)`-part replaced by the norm of a right
inverse.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle

namespace SymplecticGeometry

section Linearization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℕ}
  {s : Π y, PowerBundle P k y × PowerBundle P k y} {x : M}

/-- At a zero `x` of a pair `s` whose components are differentiable at `x`, the linearization of
`s` as a section of `PowerBundle P k ×ᵇ PowerBundle P k` is the pair of the covariant derivatives
`powerConnection α k` of its components. -/
theorem sectionLinearization_pair_eq_prod
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) x) (hx : s x = 0) :
    sectionLinearization (F := PowerModel k × PowerModel k)
        (E := PowerBundle P k ×ᵇ PowerBundle P k) I id s x =
      (powerConnection α k (fun y ↦ (s y).1) x).prod
        (powerConnection α k (fun y ↦ (s y).2) x) := by
  rw [sectionLinearization_prod (b := id) ((mdifferentiableAt_section _ _).1 h₁)
      ((mdifferentiableAt_section _ _).1 h₂),
    (powerConnection α k).apply_eq_sectionLinearization h₁ (by rw [hx, Prod.fst_zero]),
    (powerConnection α k).apply_eq_sectionLinearization h₂ (by rw [hx, Prod.snd_zero])]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- At a zero `x` of a pair `s` whose components are differentiable at `x`, the `(1,0)`-part
`SymplecticGeometry.pairOneZeroPart J α k s x` is the complex-linear part of the linearization of
`s`, for `J x` on `T_x M` and multiplication by `i` on the fibre. -/
theorem pairOneZeroPart_eq_complexLinearPart_sectionLinearization
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) x) (hx : s x = 0) :
    pairOneZeroPart J α k s x =
      complexLinearPartContinuousLinearMap (J.toEndomorphism x)
        (Complex.smulIEquiv (PowerBundle P k x × PowerBundle P k x) :
          PowerBundle P k x × PowerBundle P k x →L[ℝ] PowerBundle P k x × PowerBundle P k x)
        (sectionLinearization (F := PowerModel k × PowerModel k)
          (E := PowerBundle P k ×ᵇ PowerBundle P k) I id s x) := by
  rw [sectionLinearization_pair_eq_prod (α := α) h₁ h₂ hx,
    ← J.oneZeroPart_eq_complexLinearPartContinuousLinearMap
      (W := fun y ↦ PowerBundle P k y × PowerBundle P k y), J.oneZeroPart_prod,
    pairOneZeroPart_def]

/-- At a zero `x` of a pair `s` whose components are differentiable at `x`, the
complex-antilinear part of the linearization of `s`, for `J x` on `T_x M` and multiplication by
`i` on the fibre, is the pair of the `(0,1)`-parts of the covariant derivatives
`powerConnection α k` of its components. -/
theorem complexAntilinearPart_sectionLinearization_pair
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) x) (hx : s x = 0) :
    complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
        (Complex.smulIEquiv (PowerBundle P k x × PowerBundle P k x) :
          PowerBundle P k x × PowerBundle P k x →L[ℝ] PowerBundle P k x × PowerBundle P k x)
        (sectionLinearization (F := PowerModel k × PowerModel k)
          (E := PowerBundle P k ×ᵇ PowerBundle P k) I id s x) =
      (J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) x)).prod
        (J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) x)) := by
  rw [sectionLinearization_pair_eq_prod (α := α) h₁ h₂ hx,
    ← J.zeroOnePart_eq_complexAntilinearPartContinuousLinearMap
      (W := fun y ↦ PowerBundle P k y × PowerBundle P k y), J.zeroOnePart_prod]

end Linearization

section Dominant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- **The complex-linear part dominates at the zeros of uniformly transverse pairs.** Let `M`
be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form,
and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s` be a sequence of pairs of sections of
`PowerBundle P k` whose two component sequences are asymptotically holomorphic for `D`, and which
is uniformly transverse with constant `η > 0`. Then for `k` large:

* `s k` is smooth, as a section of `PowerBundle P k ×ᵇ PowerBundle P k`;
* at every zero `x` of `s k`, let `L` be the linearization of `s k` at `x`, and `∂ L` and `∂̄ L`
  its complex-linear and complex-antilinear parts, for `J x` on `T_x M` and multiplication by `i`
  on the fibre. Then `∂ L` has a right inverse `g` with `‖∂̄ L‖ * ‖g‖ < 1`. -/
theorem IsUniformlyTransversePair.eventually_exists_rightInverse_complexLinearPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).2)
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ContMDiff I (I.prod 𝓘(ℝ, PowerModel k × PowerModel k)) ∞
          (fun y ↦ TotalSpace.mk' (PowerModel k × PowerModel k)
            (E := PowerBundle P k ×ᵇ PowerBundle P k) y (s k y)) ∧
        ∀ x, s k x = 0 →
          ∃ g : PowerBundle P k x × PowerBundle P k x →L[ℝ] TangentSpace I x,
            complexLinearPartContinuousLinearMap (J.toEndomorphism x)
                (Complex.smulIEquiv (PowerBundle P k x × PowerBundle P k x) :
                  PowerBundle P k x × PowerBundle P k x →L[ℝ]
                    PowerBundle P k x × PowerBundle P k x)
                (sectionLinearization (F := PowerModel k × PowerModel k)
                  (E := PowerBundle P k ×ᵇ PowerBundle P k) I id (s k) x) ∘L g =
              ContinuousLinearMap.id ℝ _ ∧
            ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
                (Complex.smulIEquiv (PowerBundle P k x × PowerBundle P k x) :
                  PowerBundle P k x × PowerBundle P k x →L[ℝ]
                    PowerBundle P k x × PowerBundle P k x)
                (sectionLinearization (F := PowerModel k × PowerModel k)
                  (E := PowerBundle P k ×ᵇ PowerBundle P k) I id (s k) x)‖ * ‖g‖ < 1 := by
  filter_upwards [RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff D hρ₀ hs₁,
    RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff D hρ₀ hs₂,
    isUniformlyTransversePair_def.1 ht,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs₁ hη,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs₂ hη,
    Filter.eventually_ne_atTop 0] with k hsm₁ hsm₂ hk hd₁ hd₂ hk0
  refine ⟨fun y ↦ contMDiffAt_section_prod_iff.2 ⟨hsm₁ y, hsm₂ y⟩, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := (le_pairTransversalityQuantity_iff hk0 hη (s k) x).1 (hk x)
    (by rw [hx, norm_zero]; exact hη)
  have h₁ := (hsm₁ x).mdifferentiableAt (by simp)
  have h₂ := (hsm₂ x).mdifferentiableAt (by simp)
  refine ⟨g, ?_, ?_⟩
  · rwa [← pairOneZeroPart_eq_complexLinearPart_sectionLinearization h₁ h₂ hx]
  rw [complexAntilinearPart_sectionLinearization_pair (α := α) h₁ h₂ hx,
    ContinuousLinearMap.opNorm_prod,
    Prod.norm_mk]
  have hpos : 0 < (2 * Real.pi * k) ^ (-1 / 2 : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  have hlt : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      max ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).1) x)‖
        ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).2) x)‖ < η := by
    rw [mul_max_of_nonneg _ _ hpos.le]
    exact max_lt (hd₁ x) (hd₂ x)
  calc max ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).1) x)‖
          ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).2) x)‖ * ‖g‖
      ≤ max ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).1) x)‖
          ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).2) x)‖ *
          ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) * η⁻¹) := by gcongr
    _ = (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
          max ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).1) x)‖
            ‖J.zeroOnePart (powerConnection α k (fun y ↦ (s k y).2) x)‖ * η⁻¹ := by ring
    _ < η * η⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hη.ne'

end Dominant

end SymplecticGeometry

end

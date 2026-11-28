/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Analysis.Normed.Operator.RightInverse

/-!
# Uniform transversality of pairs of sections

A section of `L^{⊗k} ⊗ ℂ²` is a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`; here it is a
section `s` of the bundle with fibres `PowerBundle P k y × PowerBundle P k y`, whose norm is the
maximum of the norms of its components. This file gives the quantitative transversality of such
pairs that Donaldson's construction of Lefschetz pencils uses, in the setting and with the
conventions of `SymplecticGeometry.transversalityQuantity` and
`SymplecticGeometry.IsUniformlyTransverse` (`AsymptoticallyHolomorphic/Basic.lean`).

The `(1,0)`-part of the covariant derivative of `s` at `x` is the real-linear map
`SymplecticGeometry.pairOneZeroPart J α k s x : T_x M → L^{⊗k}_x × L^{⊗k}_x` whose components
are the `(1,0)`-parts `J.oneZeroPart (powerConnection α k sⁱ x)`. How surjective it is is
measured by the reciprocal of the least norm of its right inverses,
`(ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹`, which is `0` when it is
not onto. The **transversality quantity of the pair**,
`SymplecticGeometry.pairTransversalityQuantity J α k s x`, is the maximum of `‖s x‖` and
`(2π k)^(-1/2)` times that reciprocal.

For `k ≠ 0` and `η > 0`, `η` is at most this quantity exactly when, if `‖s x‖ < η`, the map
`pairOneZeroPart J α k s x` has a right inverse of norm at most `(2π k)^(-1/2) η⁻¹`
(`SymplecticGeometry.le_pairTransversalityQuantity_iff`). In the metric `2π k` times that of `M`,
this is a right inverse of norm at most `η⁻¹`.

A sequence `s k` of pairs is **uniformly transverse** with constant `η`
(`SymplecticGeometry.IsUniformlyTransversePair`) when, for `k` large, its transversality quantity
is at least `η` everywhere. As for one section, a pair whose norm is at least `η` is uniformly
transverse (`SymplecticGeometry.IsUniformlyTransversePair.of_le_norm`), the notion is monotone in
`η` and depends only on large `k`. Adding a pair whose components have `1`-jet norms at most `ε`
keeps a uniformly transverse pair uniformly transverse with constant `η - ε`
(`SymplecticGeometry.IsUniformlyTransversePair.add_of_jetNorm_le`): the covariant derivative is
additive on differentiable sections, the reciprocal of the least norm of a right inverse is
`1`-Lipschitz (`ContinuousLinearMap.abs_inv_rightInverseNorm_add_sub_le`), and the `1`-jet norm
bounds the rescaled `(1,0)`-part of each component, as in the proof of
`SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`, which
`SymplecticGeometry.RescaledUnitaryCharts.abs_pairTransversalityQuantity_add_sub_le_jetNorm`
follows for pairs.

Uniform transversality of each component of a pair is
`SymplecticGeometry.IsUniformlyTransverse` for the sequences of components; it needs no
predicate of its own.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Metric
open scoped Topology

namespace SymplecticGeometry

/-! ### The transversality quantity of a pair -/

section PairTransversalityQuantity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

/-- The **`(1,0)`-part of the covariant derivative of a pair** `s = (s⁰, s¹)` of sections of
`PowerBundle P k` at `x`: the real-linear map `T_x M → L^{⊗k}_x × L^{⊗k}_x` whose components are
the `(1,0)`-parts `J.oneZeroPart (powerConnection α k sⁱ x)` of the components. -/
noncomputable def pairOneZeroPart (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    TangentSpace I x →L[ℝ] PowerBundle P k x × PowerBundle P k x :=
  (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)).prod
    (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x))

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

theorem pairOneZeroPart_def (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    pairOneZeroPart J α k s x =
      (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)).prod
        (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x)) :=
  (rfl)

@[simp]
theorem pairOneZeroPart_apply (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M)
    (v : TangentSpace I x) :
    pairOneZeroPart J α k s x v =
      (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x) v,
        J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x) v) := by
  rw [pairOneZeroPart_def, ContinuousLinearMap.prod_apply]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The operator norm of the `(1,0)`-part of a pair is the larger of those of its components. -/
theorem norm_pairOneZeroPart (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖pairOneZeroPart J α k s x‖ =
      max ‖J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)‖
        ‖J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x)‖ := by
  rw [pairOneZeroPart_def, ContinuousLinearMap.opNorm_prod, Prod.norm_mk]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The `(1,0)`-part of a pair is additive on pairs whose components are differentiable at `x`,
as maps into the total space. -/
theorem pairOneZeroPart_add {k : ℕ} {s t : Π y, PowerBundle P k y × PowerBundle P k y} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) x)
    (ht₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (t y).1) x)
    (ht₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (t y).2) x) :
    pairOneZeroPart J α k (s + t) x = pairOneZeroPart J α k s x + pairOneZeroPart J α k t x := by
  have h₁ : (fun y ↦ ((s + t) y).1) = (fun y ↦ (s y).1) + fun y ↦ (t y).1 := by
    funext y
    rw [Pi.add_apply, Pi.add_apply, Prod.fst_add]
  have h₂ : (fun y ↦ ((s + t) y).2) = (fun y ↦ (s y).2) + fun y ↦ (t y).2 := by
    funext y
    rw [Pi.add_apply, Pi.add_apply, Prod.snd_add]
  rw [pairOneZeroPart_def, pairOneZeroPart_def, pairOneZeroPart_def, h₁, h₂,
    (powerConnection α k).isCovariantDerivativeOnUniv.add hs₁ ht₁,
    (powerConnection α k).isCovariantDerivativeOnUniv.add hs₂ ht₂, J.oneZeroPart_add,
    J.oneZeroPart_add]
  ext v <;> simp

/-- The **transversality quantity of a pair** `s` of sections of `PowerBundle P k` at `x`:
`max ‖s x‖ ((2π k)^(-1/2) / ρ)`, where `ρ` is the least norm of a right inverse of the
`(1,0)`-part `SymplecticGeometry.pairOneZeroPart J α k s x`
(`ContinuousLinearMap.rightInverseNorm`), and `1 / ρ` is read as `0` when that map is not
onto. -/
noncomputable def pairTransversalityQuantity (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) : ℝ :=
  max ‖s x‖ ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
    (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹)

theorem pairTransversalityQuantity_def (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (x : M) :
    pairTransversalityQuantity J α k s x =
      max ‖s x‖ ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
        (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹) :=
  (rfl)

/-- The norm of a pair at `x` is at most its transversality quantity there. -/
theorem norm_le_pairTransversalityQuantity (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖s x‖ ≤ pairTransversalityQuantity J α k s x := by
  rw [pairTransversalityQuantity_def]
  exact le_max_left _ _

theorem pairTransversalityQuantity_nonneg (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    0 ≤ pairTransversalityQuantity J α k s x :=
  (norm_nonneg _).trans (norm_le_pairTransversalityQuantity k s x)

/-- **The transversality quantity of a pair and right inverses.** Let `E` be finite-dimensional,
`k ≠ 0` and `η > 0`. Then `η` is at most the transversality quantity of the pair `s` at `x`
exactly when, if `‖s x‖ < η`, the `(1,0)`-part `SymplecticGeometry.pairOneZeroPart J α k s x`
has a right inverse of norm at most `(2π k)^(-1/2) η⁻¹`. -/
theorem le_pairTransversalityQuantity_iff [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≠ 0)
    {η : ℝ} (hη : 0 < η) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    η ≤ pairTransversalityQuantity J α k s x ↔
      (‖s x‖ < η → ∃ g : PowerBundle P k x × PowerBundle P k x →L[ℝ] TangentSpace I x,
        pairOneZeroPart J α k s x ∘L g = ContinuousLinearMap.id ℝ _ ∧
          ‖g‖ ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * η⁻¹) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Nontrivial (PowerBundle P k x) :=
    Module.nontrivial_of_finrank_eq_succ (PowerBundle.finrank_eq_one P (k : ℤ) x)
  have ha : 0 < (2 * Real.pi * k) ^ (-1 / 2 : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    positivity
  have key : η ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹ ↔
      ∃ g : PowerBundle P k x × PowerBundle P k x →L[ℝ] TangentSpace I x,
        pairOneZeroPart J α k s x ∘L g = ContinuousLinearMap.id ℝ _ ∧
          ‖g‖ ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * η⁻¹ := by
    rw [← div_le_iff₀' ha, ContinuousLinearMap.le_inv_rightInverseNorm_iff (div_pos hη ha),
      inv_div, div_eq_mul_inv]
  rw [pairTransversalityQuantity_def, le_max_iff, key, ← not_le, or_iff_not_imp_left]

end PairTransversalityQuantity

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ y, Nonempty (P y)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The `1`-jet norm bounds the rescaled `∂ s` at the centre of a chart.** Let the metric of
`M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. If the reading of `s` in the
chart centred at `x` is differentiable at `0`, then `(2π k)^(-1/2)` times the operator norm of
the `(1,0)`-part of `D_k s` at `x` is at most the `1`-jet norm `D.jetNorm k 1 s x`. -/
theorem rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ ≤
      D.jetNorm k 1 s x := by
  rw [D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs, jetNorm_def]
  refine (norm_modelDel_le _ _).trans ?_
  rw [modelConnection_zero_eq_fderiv]
  exact norm_fderiv_le_jetNormAt le_rfl _ _

/-- **Stability of the transversality quantity of a pair.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `E` finite-dimensional, `k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. Let `s` and
`t` be pairs of sections of `PowerBundle P k` whose components are differentiable at `y`, as maps
into the total space, and let the readings of the components of `t` in the chart centred at `y`
be differentiable at `0`. Then the transversality quantity of the pair at `y` changes by at most
the larger of the `1`-jet norms of the components of `t` when `t` is added to `s`. -/
theorem abs_pairTransversalityQuantity_add_sub_le_jetNorm [FiniteDimensional ℝ E]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {y : M}
    {s t : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) y)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) y)
    (ht₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (t y).1) y)
    (ht₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (t y).2) y)
    (htd₁ : DifferentiableAt ℝ (D.reading k y fun y ↦ (t y).1) 0)
    (htd₂ : DifferentiableAt ℝ (D.reading k y fun y ↦ (t y).2) 0) :
    |pairTransversalityQuantity J α k (s + t) y - pairTransversalityQuantity J α k s y| ≤
      max (D.jetNorm k 1 (fun y ↦ (t y).1) y) (D.jetNorm k 1 (fun y ↦ (t y).2) y) := by
  have : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Nontrivial (PowerBundle P k y) :=
    Module.nontrivial_of_finrank_eq_succ (PowerBundle.finrank_eq_one P (k : ℤ) y)
  rw [pairTransversalityQuantity_def, pairTransversalityQuantity_def,
    pairOneZeroPart_add hs₁ hs₂ ht₁ ht₂]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [Pi.add_apply]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left, Prod.norm_def]
    exact max_le_max
      ((D.jetNorm_zero hk (fun y ↦ (t y).1) y).ge.trans (D.jetNorm_mono k _ y zero_le_one))
      ((D.jetNorm_zero hk (fun y ↦ (t y).2) y).ge.trans (D.jetNorm_mono k _ y zero_le_one))
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.abs_inv_rightInverseNorm_add_sub_le _ _) (by positivity)).trans ?_
    rw [norm_pairOneZeroPart, mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max (D.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0 htd₁)
      (D.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0 htd₂)

end RescaledUnitaryCharts

/-! ### Uniformly transverse sequences of pairs -/

section Transverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A sequence `s` of pairs of sections, `s k` of `PowerBundle P k`, is **uniformly transverse**
with constant `η` for the almost complex structure `J` and the connection form `α` when, for `k`
large and every point `x`, `η` is at most the transversality quantity of the pair
`SymplecticGeometry.pairTransversalityQuantity J α k (s k) x`. For `η > 0`, `k ≠ 0` and `E`
finite-dimensional, this says that either
`η ≤ ‖s k x‖`, or the `(1,0)`-part of the covariant derivative of `s k` at `x` has a right inverse
of norm at most `(2π k)^(-1/2) η⁻¹` (`SymplecticGeometry.le_pairTransversalityQuantity_iff`). -/
def IsUniformlyTransversePair (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (η : ℝ)
    (s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y) : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ pairTransversalityQuantity J α k (s k) x

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

theorem isUniformlyTransversePair_def {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y} :
    IsUniformlyTransversePair J α η s ↔
      ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ pairTransversalityQuantity J α k (s k) x :=
  Iff.rfl

/-- A sequence of pairs whose norm is at least `η` everywhere, for `k` large, is uniformly
transverse with constant `η`. -/
theorem IsUniformlyTransversePair.of_le_norm {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ ‖s k x‖) : IsUniformlyTransversePair J α η s :=
  hs.mono fun k hk x ↦ (hk x).trans (norm_le_pairTransversalityQuantity k (s k) x)

/-- Uniform transversality of pairs depends only on the pairs for `k` large. -/
theorem IsUniformlyTransversePair.congr {η : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    IsUniformlyTransversePair J α η t := by
  rw [isUniformlyTransversePair_def] at hs ⊢
  exact (hs.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk

/-- Uniform transversality of pairs with a constant `η` gives it with every smaller constant. -/
theorem IsUniformlyTransversePair.mono {η η' : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s) (hη : η' ≤ η) : IsUniformlyTransversePair J α η' s :=
  Filter.Eventually.mono hs fun _ hk x ↦ hη.trans (hk x)

/-- **Adding a small pair keeps uniform transversality.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `E` finite-dimensional, `α` a connection form and `D` rescaled unitary
charts of radius `ρ₀ > 0`. Let `s` be uniformly transverse with constant `η`, and suppose that,
for `k` large, the components of `s k` and `t k` are differentiable, as maps into the total space,
and, for every `x`, the readings of the components of `t k` in the chart centred at `x` are
differentiable at `0` and their `1`-jet norms at `x` are at most `ε`. Then `s + t` is uniformly
transverse with constant `η - ε`. -/
theorem IsUniformlyTransversePair.add_of_jetNorm_le [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} {ι : Type*} [Fintype ι]
    {k₀ : ℕ} {ρ₀ : ℝ} (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η ε : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s)
    (hsd : ∀ᶠ k : ℕ in Filter.atTop,
      MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y).1) ∧
        MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y).2))
    (htd : ∀ᶠ k : ℕ in Filter.atTop,
      MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (t k y).1) ∧
        MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (t k y).2))
    (htr : ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      DifferentiableAt ℝ (D.reading k x fun y ↦ (t k y).1) 0 ∧
        DifferentiableAt ℝ (D.reading k x fun y ↦ (t k y).2) 0)
    (hε : ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      D.jetNorm k 1 (fun y ↦ (t k y).1) x ≤ ε ∧ D.jetNorm k 1 (fun y ↦ (t k y).2) x ≤ ε) :
    IsUniformlyTransversePair J α (η - ε) (s + t) := by
  filter_upwards [hs, hsd, htd, htr, hε, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k hk hsk htk htrk hεk hk₀ hk0 x
  have h := D.abs_pairTransversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk₀ hk0
    (hsk.1 x) (hsk.2 x) (htk.1 x) (htk.2 x) (htrk x).1 (htrk x).2
  rw [Pi.add_apply]
  linarith [(abs_le.1 h).1, hk x, max_le (hεk x).1 (hεk x).2]

end Transverse

end SymplecticGeometry

end

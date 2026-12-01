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
`(2π k)^(-1/2)` times that reciprocal. It is defined as the shared quantity
`ContinuousLinearMap.maxNormInvRightInverseNorm` of `s x` and the rescaled map
`(2π k)^(-1/2) • pairOneZeroPart J α k s x`, by `ContinuousLinearMap.inv_rightInverseNorm_smul`
(`SymplecticGeometry.pairTransversalityQuantity_eq_max`). Exchanging the two components composes
the `(1,0)`-part with the isometry `LinearIsometryEquiv.prodComm`, which changes neither the norm
of the pair nor the least norm of a right inverse
(`ContinuousLinearMap.rightInverseNorm_linearIsometryEquiv_comp`), so the quantity does not change
(`SymplecticGeometry.pairTransversalityQuantity_swap`), and neither does uniform transversality
(`SymplecticGeometry.IsUniformlyTransversePair.swap`).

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
additive on differentiable sections, the shared quantity moves by at most the larger of the
changes of its two arguments (`ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le`),
and the `1`-jet norm bounds the rescaled `(1,0)`-part of each component
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm`).
`SymplecticGeometry.RescaledUnitaryCharts.abs_pairTransversalityQuantity_add_sub_le_jetNorm`
follows the proof of
`SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm` for
pairs. Subtracting such a pair does the same
(`SymplecticGeometry.IsUniformlyTransversePair.sub_of_jetNorm_le`).

Read in a rescaled chart, the `(1,0)`-part of a pair is compared with the pair of model `∂`s
`SymplecticGeometry.modelDel` of the readings of its components
(`SymplecticGeometry.RescaledUnitaryCharts.inv_rightInverseNorm_prod_modelDel_sub_le`): a right
inverse of the map read in the chart, composed with the derivative of the inverse chart and with
the coordinates of pairs in the frame, the real linear isometry
`SymplecticGeometry.PowerBundle.pairFrameEquiv` onto `ℂ × ℂ`, is a right inverse of the
`(1,0)`-part (`ContinuousLinearMap.inv_rightInverseNorm_comp_le`), and replacing the structure
pushed forward by the chart by the standard one costs at most `½ C ‖z‖ / √k max ‖∇ᵢ‖`, for the
connection readings `∇ᵢ` and `C = max (D.bound 1) 0`, by the stability of right inverses
(`ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le`). The proof follows that of
`SymplecticGeometry.RescaledUnitaryCharts.norm_modelDel_reading_le` for one section, and shares
its steps: `SymplecticGeometry.RescaledUnitaryCharts.sqrt_eval₂_mfderiv_chart_symm_apply_le`
bounds the derivative of the inverse chart, and
`SymplecticGeometry.RescaledUnitaryCharts.norm_complexLinearPart_sub_modelDel_apply_le`
compares each component with its model `∂`.
At the centre of the chart the comparison also goes the other way
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_inv_rightInverseNorm_pairOneZeroPart_le`):
there the chart reads `J` as `J₀`, so the `(1,0)`-part is the pair of model `∂`s composed with
the derivative of the chart, of norm `√(2π k)`, and with the frame.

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

omit [∀ x, Nonempty (P x)] in
theorem pairOneZeroPart_def (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    pairOneZeroPart J α k s x =
      (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)).prod
        (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x)) :=
  (rfl)

omit [∀ x, Nonempty (P x)] in
@[simp]
theorem pairOneZeroPart_apply (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M)
    (v : TangentSpace I x) :
    pairOneZeroPart J α k s x v =
      (J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x) v,
        J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x) v) := by
  rw [pairOneZeroPart_def, ContinuousLinearMap.prod_apply]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [∀ x, Nonempty (P x)] in
/-- The operator norm of the `(1,0)`-part of a pair is the larger of those of its components. -/
theorem norm_pairOneZeroPart (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖pairOneZeroPart J α k s x‖ =
      max ‖J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)‖
        ‖J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x)‖ := by
  rw [pairOneZeroPart_def, ContinuousLinearMap.opNorm_prod, Prod.norm_mk]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x, Nonempty (P x)] in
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

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x, Nonempty (P x)] in
/-- The `(1,0)`-part of the swapped pair `y ↦ (s y).swap` is that of `s` followed by the swap of
the two factors, `LinearIsometryEquiv.prodComm`. -/
theorem pairOneZeroPart_swap (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    pairOneZeroPart J α k (fun y ↦ (s y).swap) x =
      ((LinearIsometryEquiv.prodComm ℝ (PowerBundle P k x) (PowerBundle P k x)
        ).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L pairOneZeroPart J α k s x := by
  ext v <;> simp

/-- The **transversality quantity of a pair** `s` of sections of `PowerBundle P k` at `x`:
`max ‖s x‖ (1 / ρ)` (`ContinuousLinearMap.maxNormInvRightInverseNorm`), where `ρ` is the least
norm of a right inverse of the rescaled `(1,0)`-part
`(2π k)^(-1/2) • SymplecticGeometry.pairOneZeroPart J α k s x`
(`ContinuousLinearMap.rightInverseNorm`), and `1 / ρ` is read as `0` when that map is not
onto. Then `1 / ρ` is `(2π k)^(-1/2)` times the reciprocal of the least norm of a right inverse
of the `(1,0)`-part itself (`SymplecticGeometry.pairTransversalityQuantity_eq_max`). -/
noncomputable def pairTransversalityQuantity (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) : ℝ :=
  ContinuousLinearMap.maxNormInvRightInverseNorm (s x)
    ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) • pairOneZeroPart J α k s x)

omit [∀ x, Nonempty (P x)] in
theorem pairTransversalityQuantity_def (k : ℕ) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (x : M) :
    pairTransversalityQuantity J α k s x =
      ContinuousLinearMap.maxNormInvRightInverseNorm (s x)
        ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) • pairOneZeroPart J α k s x) :=
  (rfl)

omit [∀ x, Nonempty (P x)] in
/-- The transversality quantity of a pair at `x` is the larger of `‖s x‖` and `(2π k)^(-1/2)`
times the reciprocal of the least norm of a right inverse of
`SymplecticGeometry.pairOneZeroPart J α k s x`. -/
theorem pairTransversalityQuantity_eq_max (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    pairTransversalityQuantity J α k s x =
      max ‖s x‖ ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
        (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹) := by
  rw [pairTransversalityQuantity_def, ContinuousLinearMap.maxNormInvRightInverseNorm_def,
    ContinuousLinearMap.inv_rightInverseNorm_smul, Real.norm_of_nonneg (by positivity)]

omit [∀ x, Nonempty (P x)] in
/-- The norm of a pair at `x` is at most its transversality quantity there. -/
theorem norm_le_pairTransversalityQuantity (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖s x‖ ≤ pairTransversalityQuantity J α k s x :=
  ContinuousLinearMap.norm_le_maxNormInvRightInverseNorm _ _

omit [∀ x, Nonempty (P x)] in
theorem pairTransversalityQuantity_nonneg (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    0 ≤ pairTransversalityQuantity J α k s x :=
  ContinuousLinearMap.maxNormInvRightInverseNorm_nonneg _ _

omit [∀ x, Nonempty (P x)] in
/-- The transversality quantity of a pair does not change when its two components are
exchanged. -/
theorem pairTransversalityQuantity_swap (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    pairTransversalityQuantity J α k (fun y ↦ (s y).swap) x =
      pairTransversalityQuantity J α k s x := by
  rw [pairTransversalityQuantity_eq_max, pairTransversalityQuantity_eq_max, pairOneZeroPart_swap,
    ContinuousLinearMap.rightInverseNorm_linearIsometryEquiv_comp,
    ← LinearIsometryEquiv.prodComm_apply ℝ,
    LinearIsometryEquiv.norm_map]

omit [∀ x, Nonempty (P x)] in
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
  rw [pairTransversalityQuantity_eq_max, le_max_iff, key, ← not_le, or_iff_not_imp_left]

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
  rw [pairTransversalityQuantity_def, pairTransversalityQuantity_def,
    pairOneZeroPart_add hs₁ hs₂ ht₁ ht₂, smul_add, Pi.add_apply]
  refine (ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le _ _ _ _).trans
    (max_le ?_ ?_)
  · exact D.norm_le_max_jetNorm hk 1 t y
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_pairOneZeroPart,
      mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max (D.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0 htd₁)
      (D.rpow_mul_norm_oneZeroPart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0 htd₂)

/-- **Right inverses of the `(1,0)`-part of a pair, read in a chart.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k` where the readings
`rᵢ` of both components of the pair `s` are differentiable, `y = (D.chart k x).symm z`,
`∇ᵢ` the connection readings of the components at `z`, and `t = C ‖z‖ / √k` with
`C = max (D.bound 1) 0`. Let `T` be the pair of model `∂`s `SymplecticGeometry.modelDel rᵢ z`.
Then `(rightInverseNorm T)⁻¹ - ½ t max ‖∇₁‖ ‖∇₂‖` is at most `(1 + t) (2π k)^(-1/2)` times the
reciprocal of the least norm of a right inverse of `SymplecticGeometry.pairOneZeroPart J α k s y`.
-/
theorem inv_rightInverseNorm_prod_modelDel_sub_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (hs₁ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).1) z)
    (hs₂ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).2) z) :
    (ContinuousLinearMap.rightInverseNorm ((modelDel (D.reading k x fun y ↦ (s y).1) z).prod
        (modelDel (D.reading k x fun y ↦ (s y).2) z)))⁻¹ -
        2⁻¹ * (max (D.bound 1) 0 * ‖z‖ / √k) *
          max ‖D.connectionReading k x (fun y ↦ (s y).1) z‖
            ‖D.connectionReading k x (fun y ↦ (s y).2) z‖ ≤
      (1 + max (D.bound 1) 0 * ‖z‖ / √k) * ((2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
        (ContinuousLinearMap.rightInverseNorm
          (pairOneZeroPart J α k s ((D.chart k x).symm z)))⁻¹) := by
  set y := (D.chart k x).symm z
  set t := max (D.bound 1) 0 * ‖z‖ / √k
  set p := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  -- The fibre at `y` is identified with `ℂ` by the frame, isometrically.
  set C := (PowerBundle.pairFrameEquiv (k := k) (D.frame k x y)).toContinuousLinearEquiv
  have hC : ‖(C : PowerBundle P k y × PowerBundle P k y →L[ℝ] ℂ × ℂ)‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  set Φ : StdSpace ι →L[ℝ] TangentSpace I y := mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z
  -- The derivative of the inverse chart has norm at most `(2π k)^(-1/2) (1 + t)`.
  have hΦ : ‖Φ‖ ≤ (1 + t) * p := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [norm_eq_sqrt_real_inner, hg]
    exact (D.sqrt_eval₂_mfderiv_chart_symm_apply_le hk x hz u).trans_eq (by ring)
  -- The `(1,0)`-part of the pair, read in the chart and the frame.
  set Tz := (C : PowerBundle P k y × PowerBundle P k y →L[ℝ] ℂ × ℂ) ∘L
    pairOneZeroPart J α k s y ∘L Φ
  set T := (modelDel (D.reading k x fun y ↦ (s y).1) z).prod
    (modelDel (D.reading k x fun y ↦ (s y).2) z)
  have hTz : (ContinuousLinearMap.rightInverseNorm Tz)⁻¹ ≤
      (1 + t) * (p * (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s y))⁻¹) := by
    refine (ContinuousLinearMap.inv_rightInverseNorm_comp_le C _ Φ).trans ?_
    have := inv_nonneg.2 (ContinuousLinearMap.rightInverseNorm_nonneg
      (pairOneZeroPart J α k s y))
    calc _ ≤ (1 + t) * p * 1 * (ContinuousLinearMap.rightInverseNorm
          (pairOneZeroPart J α k s y))⁻¹ := by gcongr
      _ = _ := by ring
  -- In each component, replacing `J_z` by `J₀` costs at most `½ t ‖∇ᵢ‖`.
  have key {r : Π y, PowerBundle P k y} (hr : DifferentiableAt ℝ (D.reading k x r) z)
      (u : StdSpace ι) :
      ‖PowerBundle.frameEquiv (D.frame k x y)
          (J.oneZeroPart (powerConnection α k r ((D.chart k x).symm z))
            (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u)) -
        modelDel (D.reading k x r) z u‖ ≤ 2⁻¹ * t * ‖D.connectionReading k x r z‖ * ‖u‖ := by
    rw [D.oneZeroPart_powerConnection_chart_symm_apply hα hk hz hr u, PowerBundle.frameEquiv_mk,
      LinearIsometryEquiv.apply_symm_apply]
    exact D.norm_complexLinearPart_sub_modelDel_apply_le hk x r hz u
  have hd : ‖Tz - T‖ ≤ 2⁻¹ * t * max ‖D.connectionReading k x (fun y ↦ (s y).1) z‖
      ‖D.connectionReading k x (fun y ↦ (s y).2) z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    simp only [sub_apply, Tz, T, ContinuousLinearMap.comp_apply,
      pairOneZeroPart_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, C,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, PowerBundle.pairFrameEquiv_apply,
      Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ((key hs₁ u).trans ?_) ((key hs₂ u).trans ?_) <;> gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  have h := ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le T (Tz - T)
  rw [add_sub_cancel] at h
  linarith

/-- **Right inverses of the `(1,0)`-part of a pair at the centre of a chart.** Let the metric of
`M` be `g(u, w) = σ(u, J w)`, `k₀ ≤ k` and `ρ₀ > 0`, and let the readings `rᵢ` of both
components of the pair `s` in the chart centred at `x` be differentiable at `0`. Then
`(2π k)^(-1/2)` times the reciprocal of the least norm of a right inverse of
`SymplecticGeometry.pairOneZeroPart J α k s x` is at most that of the pair of model `∂`s
`SymplecticGeometry.modelDel rᵢ 0`. For `k = 0` the left side is `0`. Otherwise, at the centre
the chart reads `J` as `J₀`, so the `(1,0)`-part is that pair read through the derivative of the
chart, of norm `√(2π k)`, and the frame; this is the reverse of
`SymplecticGeometry.RescaledUnitaryCharts.inv_rightInverseNorm_prod_modelDel_sub_le` at `z = 0`. -/
theorem rpow_mul_inv_rightInverseNorm_pairOneZeroPart_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    {x : M} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).1) 0)
    (hs₂ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).2) 0) :
    (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
        (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s x))⁻¹ ≤
      (ContinuousLinearMap.rightInverseNorm ((modelDel (D.reading k x fun y ↦ (s y).1) 0).prod
        (modelDel (D.reading k x fun y ↦ (s y).2) 0)))⁻¹ := by
  set T := (modelDel (D.reading k x fun y ↦ (s y).1) 0).prod
    (modelDel (D.reading k x fun y ↦ (s y).2) 0)
  have hT := inv_nonneg.2 (ContinuousLinearMap.rightInverseNorm_nonneg T)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, mul_zero, Real.zero_rpow (by norm_num), zero_mul]
    exact hT
  have hkpos : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  -- The fibre at `x` is identified with `ℂ` by the frame, isometrically.
  set C := (PowerBundle.pairFrameEquiv (k := k) (D.frame k x x)).symm.toContinuousLinearEquiv
  have hC : ‖(C : ℂ × ℂ →L[ℝ] PowerBundle P k x × PowerBundle P k x)‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  have hd : ‖mvfderiv I (D.chart k x) x‖ ≤ √(2 * Real.pi * k) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (D.norm_mvfderiv_chart_apply_self hg hk x v).le
  -- At the centre, each component of the `(1,0)`-part is its model `∂` read through the chart
  -- and the frame.
  have key {r : Π y, PowerBundle P k y} (hr : DifferentiableAt ℝ (D.reading k x r) 0)
      (v : TangentSpace I x) :
      J.oneZeroPart (powerConnection α k r x) v =
        (PowerBundle.frameEquiv (D.frame k x x)).symm
          (modelDel (D.reading k x r) 0 (mvfderiv I (D.chart k x) x v)) := by
    rw [LinearIsometryEquiv.eq_symm_apply,
      D.frameEquiv_oneZeroPart_powerConnection_apply hα hρ₀ hk hk0 hr v]
  have hA : pairOneZeroPart J α k s x =
      (C : ℂ × ℂ →L[ℝ] _) ∘L T ∘L mvfderiv I (D.chart k x) x := by
    ext v <;> simp [C, T, key hs₁, key hs₂, -mvfderiv_apply_eq_mfderiv_apply]
  have h := ContinuousLinearMap.inv_rightInverseNorm_comp_le C T (mvfderiv I (D.chart k x) x)
  rw [← hA] at h
  have hp : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * √(2 * Real.pi * k) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hkpos]
    norm_num
  calc _ ≤ (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * (√(2 * Real.pi * k) * 1 *
        (ContinuousLinearMap.rightInverseNorm T)⁻¹) := by
          gcongr
          exact h.trans (by gcongr)
    _ = _ := by rw [mul_one, ← mul_assoc, hp, one_mul]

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

omit [∀ x, Nonempty (P x)] in
theorem isUniformlyTransversePair_def {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y} :
    IsUniformlyTransversePair J α η s ↔
      ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ pairTransversalityQuantity J α k (s k) x :=
  Iff.rfl

omit [∀ x, Nonempty (P x)] in
/-- A sequence of pairs whose norm is at least `η` everywhere, for `k` large, is uniformly
transverse with constant `η`. -/
theorem IsUniformlyTransversePair.of_le_norm {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ ‖s k x‖) : IsUniformlyTransversePair J α η s :=
  hs.mono fun k hk x ↦ (hk x).trans (norm_le_pairTransversalityQuantity k (s k) x)

omit [∀ x, Nonempty (P x)] in
/-- Uniform transversality of pairs depends only on the pairs for `k` large. -/
theorem IsUniformlyTransversePair.congr {η : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    IsUniformlyTransversePair J α η t := by
  rw [isUniformlyTransversePair_def] at hs ⊢
  exact (hs.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk

omit [∀ x, Nonempty (P x)] in
/-- Uniform transversality of pairs with a constant `η` gives it with every smaller constant. -/
theorem IsUniformlyTransversePair.mono {η η' : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s) (hη : η' ≤ η) : IsUniformlyTransversePair J α η' s :=
  Filter.Eventually.mono hs fun _ hk x ↦ hη.trans (hk x)

omit [∀ x, Nonempty (P x)] in
/-- Uniform transversality of a sequence of pairs is kept when the two components of each pair
are exchanged. -/
theorem IsUniformlyTransversePair.swap {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : IsUniformlyTransversePair J α η s) :
    IsUniformlyTransversePair J α η fun k y ↦ (s k y).swap :=
  Filter.Eventually.mono hs fun k hk x ↦
    (hk x).trans_eq (pairTransversalityQuantity_swap k (s k) x).symm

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

/-- **Subtracting a small pair keeps uniform transversality.** Under the hypotheses of
`SymplecticGeometry.IsUniformlyTransversePair.add_of_jetNorm_le`, `s - t` is uniformly transverse
with constant `η - ε`. -/
theorem IsUniformlyTransversePair.sub_of_jetNorm_le [FiniteDimensional ℝ E]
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
    IsUniformlyTransversePair J α (η - ε) (s - t) := by
  have h₁ (k : ℕ) : (fun y ↦ ((-t) k y).1) = -fun y ↦ (t k y).1 := funext fun y ↦ by simp
  have h₂ (k : ℕ) : (fun y ↦ ((-t) k y).2) = -fun y ↦ (t k y).2 := funext fun y ↦ by simp
  rw [sub_eq_add_neg s t]
  refine hs.add_of_jetNorm_le D hg hα hρ₀ hsd (htd.mono fun k hk ↦ ?_)
    (htr.mono fun k hk x ↦ ?_) (hε.mono fun k hk x ↦ ?_)
  · simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
    exact ⟨mdifferentiable_neg_section hk.1, mdifferentiable_neg_section hk.2⟩
  · rw [h₁, h₂, D.reading_neg, D.reading_neg]
    exact ⟨(hk x).1.neg, (hk x).2.neg⟩
  · rw [h₁, h₂, D.jetNorm_neg, D.jetNorm_neg]
    exact hk x

end Transverse

end SymplecticGeometry

end

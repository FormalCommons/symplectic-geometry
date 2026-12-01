/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.CriticalPoints
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Fibre closures of a pencil map as zero sets

Let `s = (s⁰, s¹)` be a pair of sections of `PowerBundle P k` whose common zero set is a finite
set `B`, and consider its pencil map on the complement of `B`. This file shows:

* `SymplecticGeometry.fiberClosure_pencilMap_mk_eq`: the closure of the fibre over `[α : β]`,
  the fibre together with `B`, is the zero set of the section `β • s⁰ - α • s¹`;
* `SymplecticGeometry.RescaledUnitaryCharts.contMDiff_smul_sub_smul_of_contDiffAt_reading`: if
  the readings of `s⁰` and `s¹` in rescaled unitary charts are `C^n` at the centre of each chart,
  then `β • s⁰ - α • s¹` is `C^n` as a map into the total space of the bundle;
* `norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_isRegularValue`:
  over a regular value `[α : β]`, at each zero of `β • s⁰ - α • s¹` the `(0,1)`-part of its
  covariant derivative is smaller than its `(1,0)`-part, given the inequality `‖∂̄f‖ < ‖∂f‖` for
  the pencil quotient (or that of the swapped pair) at the regular points off `B`, and
  holomorphic first derivatives with injective `(1,0)`-part of the pair at the points of `B`
  (`norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_injective`);
* `norm_complexAntilinearPart_smul_sub_smul_lt_norm_complexLinearPart_of_isRegularValue`, in
  `RescaledUnitaryCharts`: the same inequality in the form that the zero-set criterion takes,
  for the metric of a compatible pair;
* `exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue`, in
  `RescaledUnitaryCharts`: on a closed manifold of dimension `2 (j + 2)`, the fibre closure over
  a regular value is the image of a symplectic submanifold embedding of a compact manifold `Z`
  whose fundamental class is pushed forward to the cap product of the Euler class of
  `PowerBundle P k` with `[M]`, by the zero-set criterion of `AsymptoticallyHolomorphic/ZeroSet`.
  Its statement follows `SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding`.

The first four put each fibre closure over a regular value of the pencils of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap` in the form of the
zero set of a smooth section that satisfies the hypotheses of the zero-set criterion
`SymplecticGeometry.dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`. Off `B` the
inequality comes from `∂(β s⁰ - α s¹) = -α s⁰ ∂f` at a zero; where the second component
dominates, the swapped pair is used. At the points of `B`, the `(0,1)`-part vanishes, and the
`(1,0)`-part of a nonzero combination is nonzero as soon as `M` has real dimension greater
than `2`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle Projectivization TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

section FiberClosure

variable {M : Type*} [TopologicalSpace M] [T1Space M] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)] [FiberBundle Circle P]
  [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]
  {k : ℤ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {B : Finset M}

/-- **Fibre closures of a pencil map.** If the pair `s = (s⁰, s¹)` vanishes exactly on the
finite set `B`, the closure of the fibre over `[α : β]` of its pencil map on the complement of
`B` is the zero set of `β • s⁰ - α • s¹`. -/
theorem fiberClosure_pencilMap_mk_eq (hB : (B : Set M) = {y | s y = 0}) {α β : ℂ}
    (h : ![α, β] ≠ 0) :
    fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y) (mk ℂ ![α, β] h) =
      {y | β • (s y).1 - α • (s y).2 = 0} := by
  ext y
  rw [mem_fiberClosure_iff, Set.mem_ofPred_eq]
  by_cases hy : y ∈ B
  · have hs : s y = 0 := by simpa [hy] using (Set.ext_iff.1 hB y).1
    simp [hy, hs]
  · have hs : s y ≠ 0 := fun h' ↦ hy (by simpa [h'] using (Set.ext_iff.1 hB y).2)
    simp only [hy, false_or, Finset.mem_complOpens, not_false_eq_true, exists_true_left]
    exact pencilMap_eq_mk_iff hs h

end FiberClosure

section Transverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {a b : ℂ}

/-- **Members of the pencil at a holomorphic base point.** Let `M` have real dimension greater
than `2`, and let `x` be a point where both components of the pair `s = (s⁰, s¹)` are
differentiable, the `(0,1)`-parts of their derivatives for `powerConnection α k` vanish, and the
`(1,0)`-part `pairOneZeroPart J α k s x` of the pair is injective. Then for `![a, b] ≠ 0` the
`(0,1)`-part of the derivative of `b • s⁰ - a • s¹` at `x` has smaller norm than its
`(1,0)`-part. -/
theorem norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_injective {x : M}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) x)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) x)
    (hz₀ : J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) x) = 0)
    (hz₁ : J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) x) = 0)
    (hinj : Function.Injective (pairOneZeroPart J α k s x)) (hE : 2 < Module.finrank ℝ E)
    (hab : ![a, b] ≠ 0) :
    ‖J.zeroOnePart (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) x)‖ <
      ‖J.oneZeroPart (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) x)‖ := by
  rw [powerConnection_smul_fst_sub_smul_snd hd₀ hd₁, sub_eq_add_neg, ← neg_smul,
    J.zeroOnePart_add, J.zeroOnePart_complex_smul, J.zeroOnePart_complex_smul, hz₀, hz₁,
    J.oneZeroPart_add, J.oneZeroPart_complex_smul, J.oneZeroPart_complex_smul]
  simp only [smul_zero, add_zero]
  refine ContinuousLinearMap.opNorm_zero.trans_lt
    (lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) fun h0 ↦ ?_)
  have h := (ContinuousLinearMap.opNorm_zero_iff _).1 h0.symm
  set A := J.oneZeroPart (powerConnection α k (fun y ↦ (s y).1) x)
  set C := J.oneZeroPart (powerConnection α k (fun y ↦ (s y).2) x)
  -- No real-linear map from `T_x M` to the fibre, a real plane, is injective.
  have hnot : ∀ L : TangentSpace I x →L[ℝ] PowerBundle P k x, ¬Function.Injective L := by
    intro L hL
    have h2 : Module.finrank ℝ (PowerBundle P k x) = 2 :=
      finrank_real_eq_two_of_finrank_complex_eq_one (PowerBundle.finrank_eq_one P k x)
    have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) (by exact hL)
    -- `TangentSpace I x` is `E` by definition, with the same real module structure.
    change Module.finrank ℝ E ≤ _ at this
    omega
  have hpair : ∀ v, pairOneZeroPart J α k s x v = (A v, C v) := pairOneZeroPart_apply k s x
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb ↦ hab (by simp [ha, hb])
    have hA : A = 0 := by simpa [ha, hb] using h
    refine hnot C fun v w hvw ↦ hinj ?_
    rw [hpair, hpair, hA, zero_apply, zero_apply, hvw]
  · refine hnot A fun v w hvw ↦ hinj ?_
    have hC : ∀ u, C u = a⁻¹ • b • A u := fun u ↦ by
      have hu := congrArg (fun L ↦ L u) h
      simp only [FunLike.coe_smul, Pi.smul_apply] at hu
      rw [hu, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [hpair, hpair, hC, hC, hvw]

/-- **The `(1,0)`-part dominates at the zeros of a member of the pencil over a regular
value.** Let `M` have real dimension greater than `2`, and let the pair `s = (s⁰, s¹)` of
sections of `PowerBundle P k` be differentiable, with common zero set the finite set `B`, such that:

* at each regular point `y` of the pencil map where `s⁰(y) ≠ 0` and `‖s y‖ ≤ 2 ‖s⁰(y)‖`, the
  pencil quotient `f` has `‖∂̄f y‖ < ‖∂f y‖`;
* at each regular point where `2 ‖s⁰(y)‖ < ‖s y‖`, the same holds for the swapped pair;
* at each point of `B`, the `(0,1)`-parts of the derivatives of `s⁰` and `s¹` vanish and the
  `(1,0)`-part `pairOneZeroPart J α k s` of the pair is injective.

These are conclusions of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap`. Then for every
regular value `[a : b]` of the pencil map on the complement of `B`, at every zero of
`b • s⁰ - a • s¹`, whose zero set is the fibre closure over `[a : b]`
(`SymplecticGeometry.fiberClosure_pencilMap_mk_eq`), the `(0,1)`-part of the derivative of that
section for `powerConnection α k` has smaller norm than its `(1,0)`-part. -/
theorem norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_isRegularValue
    [T1Space M] {B : Finset M}
    (hB : (B : Set M) = {y | s y = 0})
    (hd : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) y ∧
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) y)
    (hlt₁ : ∀ y, (s y).1 ≠ 0 → ‖s y‖ ≤ 2 * ‖(s y).1‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖)
    (hlt₂ : ∀ y, 2 * ‖(s y).1‖ < ‖s y‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖)
    (hbase : ∀ x ∈ B, J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) x) = 0 ∧
      J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) x) = 0 ∧
      Function.Injective (pairOneZeroPart J α k s x))
    (hE : 2 < Module.finrank ℝ E) (hab : ![a, b] ≠ 0)
    (hreg : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
      (mk ℂ ![a, b] hab)) (y : M) (hy : b • (s y).1 - a • (s y).2 = 0) :
    ‖J.zeroOnePart (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) y)‖ <
      ‖J.oneZeroPart (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) y)‖ := by
  by_cases hyB : y ∈ B
  · obtain ⟨hz₀, hz₁, hinj⟩ := hbase y hyB
    exact norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_injective (hd y).1
      (hd y).2 hz₀ hz₁ hinj hE hab
  have hs : s y ≠ 0 := fun h ↦ hyB (by rw [← Finset.mem_coe, hB]; exact h)
  -- `y` lies on the fibre over `[a : b]`, so it is a regular point of the pencil map.
  have hregy : IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y := by
    let y' : B.complOpens := ⟨y, by simpa using hyB⟩
    have h := hreg.isRegularPoint (x := y') ((pencilMap_eq_mk_iff hs hab).2 hy)
    exact ((isLocalDiffeomorph_subtype_val (n := ∞) y').isRegularPoint_comp_iff
      (by simp)).1 h
  by_cases h2 : 2 * ‖(s y).1‖ < ‖s y‖
  · have hne : (s y).2 ≠ 0 :=
      Prod.snd_ne_zero_of_norm_fst_lt (by linarith [norm_nonneg (s y).1])
    exact norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_swap (hd y).1
      (hd y).2 hne hab hy (hlt₂ y h2 hregy)
  · have hle : ‖s y‖ ≤ 2 * ‖(s y).1‖ := not_lt.1 h2
    have hne : (s y).1 ≠ 0 := Prod.fst_ne_zero_of_norm_le_mul_norm_fst hs hle
    exact norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart (hd y).1 (hd y).2
      hne hab hy (hlt₁ y hne hle hregy)

end Transverse

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **Smoothness of a combination of the sections of a pair.** For `0 < ρ₀` and `k₀ ≤ k` with
`k ≠ 0`, if the readings at every point of both components of a pair `s = (s⁰, s¹)` of sections of
`PowerBundle P k` are `C^n` at the centre `0`, then for all `a b : ℂ` the section
`b • s⁰ - a • s¹` is `C^n` as a map into the total space of the bundle. -/
theorem contMDiff_smul_sub_smul_of_contDiffAt_reading (hρ₀ : 0 < ρ₀) {n : ℕ∞} {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ y, ContDiffAt ℝ n (D.reading k y fun y ↦ (s y).1) 0 ∧
      ContDiffAt ℝ n (D.reading k y fun y ↦ (s y).2) 0) (a b : ℂ) :
    ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) n
      fun y ↦ TotalSpace.mk' (PowerModel k) y (b • (s y).1 - a • (s y).2) := by
  intro x
  have h : (fun y ↦ b • (s y).1 - a • (s y).2) =
      b • (fun y ↦ (s y).1) - a • fun y ↦ (s y).2 :=
    funext fun y ↦ by rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
  refine D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (s := fun y ↦ b • (s y).1 - a • (s y).2) ?_
  rw [h, reading_sub, reading_smul, reading_smul]
  exact ((hs x).1.const_smul b).sub ((hs x).2.const_smul a)

/-- **The zero-set criterion's inequality for the fibres of a pencil.** In the setting of
`norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_isRegularValue`,
let the readings of both components of the pair at every point be smooth at the centre of the chart,
and let the metric be `g(v, w) = σ(v, J w)` for a compatible pair `(σ, J)`. Then for every regular
value `[a : b]` of the pencil map on the complement of `B`, at every zero of `b • s⁰ - a • s¹`,
the complex-antilinear part of the derivative of that section for `powerConnection α k` has
smaller operator norm than its complex-linear part, for the metric
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle` of `(σ, J)`. This is the hypothesis of the
zero-set criterion `SymplecticGeometry.dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`. -/
theorem norm_complexAntilinearPart_smul_sub_smul_lt_norm_complexLinearPart_of_isRegularValue
    [T1Space M] [FiniteDimensional ℝ E] [∀ x, Nonempty (P x)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (hc : σ.Compatible J)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {B : Finset M}
    (hB : (B : Set M) = {y | s y = 0})
    (hs : ∀ y, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).1) 0 ∧
      ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).2) 0)
    (hlt₁ : ∀ y, (s y).1 ≠ 0 → ‖s y‖ ≤ 2 * ‖(s y).1‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖)
    (hlt₂ : ∀ y, 2 * ‖(s y).1‖ < ‖s y‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖)
    (hbase : ∀ x ∈ B, J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) x) = 0 ∧
      J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) x) = 0 ∧
      Function.Injective (pairOneZeroPart J α k s x))
    (hE : 2 < Module.finrank ℝ E) {a b : ℂ} (hab : ![a, b] ≠ 0)
    (hreg : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
      (Projectivization.mk ℂ ![a, b] hab)) (y : M) (hy : b • (s y).1 - a • (s y).2 = 0) :
    letI := hc.riemannianBundle
    ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism y)
        (Complex.smulIEquiv (PowerBundle P k y) : PowerBundle P k y →L[ℝ] PowerBundle P k y)
        (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) y)‖ <
      ‖complexLinearPartContinuousLinearMap (J.toEndomorphism y)
        (Complex.smulIEquiv (PowerBundle P k y) : PowerBundle P k y →L[ℝ] PowerBundle P k y)
        (powerConnection α k (fun y ↦ b • (s y).1 - a • (s y).2) y)‖ := by
  have hd : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).1) y ∧
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y).2) y := fun y ↦
    ⟨(D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (hs y).1).mdifferentiableAt (by simp),
      (D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (hs y).2).mdifferentiableAt (by simp)⟩
  have hlt := norm_zeroOnePart_powerConnection_smul_sub_smul_lt_norm_oneZeroPart_of_isRegularValue
    hB hd hlt₁ hlt₂ hbase hE hab hreg y hy
  -- The metric of the hypotheses is that of the compatible pair.
  obtain rfl := hc.eq_riemannianBundle hg
  let := hc.riemannianBundle
  rwa [J.zeroOnePart_eq_complexAntilinearPartContinuousLinearMap,
    J.oneZeroPart_eq_complexLinearPartContinuousLinearMap] at hlt

end RescaledUnitaryCharts

section Embedding

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-! Tau Ceti's fundamental class of a closed manifold asks for charts modelled on `E` itself and
for types in `Type`, so this section takes `I : ModelWithCorners ℝ E E` and `[ChartedSpace E M]`. -/

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]
  {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Fibre closures over regular values are symplectic and dual to the Euler class.** Let `M` be
a closed manifold of dimension `2 (j + 2)`, with a two-form `σ` compatible with `J` and the metric
`g(v, w) = σ(v, J w)`, and let the pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` satisfy
the hypotheses of
`norm_complexAntilinearPart_smul_sub_smul_lt_norm_complexLinearPart_of_isRegularValue`. Then for
every regular value `[a : b]` of the pencil map on the complement of `B` there are a compact
Hausdorff manifold `Z` modelled on `E'` of dimension `2 (j + 1)` and a symplectic submanifold
embedding `i : Z → M` whose image is the fibre closure over `[a : b]`, such that, for the
fundamental classes of the symplectic orientations of `M` and of `Z`, `i` pushes `[Z]` forward to
the cap product of the Euler class of `PowerBundle P k` with `[M]`.

`Z` is the zero set of `b • s⁰ - a • s¹` (`SymplecticGeometry.fiberClosure_pencilMap_mk_eq`),
with the charts of `transverseZeroSetChartedSpace`. -/
theorem RescaledUnitaryCharts.exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (hc : σ.Compatible J)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {B : Finset M}
    (hB : (B : Set M) = {y | s y = 0})
    (hs : ∀ y, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).1) 0 ∧
      ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).2) 0)
    (hlt₁ : ∀ y, (s y).1 ≠ 0 → ‖s y‖ ≤ 2 * ‖(s y).1‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖)
    (hlt₂ : ∀ y, 2 * ‖(s y).1‖ < ‖s y‖ →
      IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
        ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖)
    (hbase : ∀ x ∈ B, J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) x) = 0 ∧
      J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) x) = 0 ∧
      Function.Injective (pairOneZeroPart J α k s x))
    {j : ℕ} (hn : Module.finrank ℝ E = 2 * (j + 2)) (hE' : Module.finrank ℝ E' = 2 * (j + 1))
    {a b : ℂ} (hab : ![a, b] ≠ 0)
    (hreg : IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
      (Projectivization.mk ℂ ![a, b] hab)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
      (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
      (hi : hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
      Set.range i = fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
        (Projectivization.mk ℂ ![a, b] hab) ∧
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * j + 1 + 1) (2 * j + 3 + 1)
          (by omega) (complexEulerClass (PowerModel k) (PowerBundle P k) (r := 0)
            (PowerModel.finrank_eq_one k))).hom
        (((hc.tames.isNondegenerate.volumeOrientation (n := j + 2) hn).toHomologicalOrientation
          (n := 2 * j + 3) (by rw [hn]; ring)).fundamentalClass (by rw [hn]; ring)) =
        ((hi.isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation
          (n := 2 * j + 1) (by omega)).mapFundamentalClass
          (by omega) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hsm := D.contMDiff_smul_sub_smul_of_contDiffAt_reading hρ₀ hk hk0 hs a b
  have hdom :=
    D.norm_complexAntilinearPart_smul_sub_smul_lt_norm_complexLinearPart_of_isRegularValue
      hρ₀ hk hk0 hc hg hB hs hlt₁ hlt₂ hbase (by omega) hab hreg
  have hE : Module.finrank ℝ E' + Module.finrank ℝ (PowerModel k) = Module.finrank ℝ E := by
    rw [PowerModel.finrank_real_eq_two, hn, hE']
    ring
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (PowerBundle.finrank_eq_one P k) (powerConnection α k)
    (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom
  let := transverseZeroSetChartedSpace (E := E') (by simp) hsm hT hE
  have := isManifold_transverseZeroSet (E := E') (by simp) hsm hT hE
  have : CompactSpace {y : M | b • (s y).1 - a • (s y).2 = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hsm.continuous
  have hsymp := isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
    (PowerBundle.finrank_eq_one P k) (powerConnection α k) hsm hdom hE
  have hclass := singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt hc
    (PowerModel.finrank_eq_one k) (powerConnection α k) hsm hdom hE hE'
  have hi : hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
      (Subtype.val : {y : M | b • (s y).1 - a • (s y).2 = 0} → M) := by
    simpa using hsymp
  -- The orientation of the zero set in `hclass` is that of the pull-back of `σ` along the
  -- embedding `SmoothEmbedding.ofTransverseSection`, whose underlying map is `Subtype.val`.
  refine ⟨{y : M | b • (s y).1 - a • (s y).2 = 0}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Subtype.val, hi, ?_, by convert hclass using 4; simp⟩
  rw [Subtype.range_coe, fiberClosure_pencilMap_mk_eq hB hab]

end Embedding

end SymplecticGeometry

end

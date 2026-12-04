/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.AlmostHolomorphic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import SymplecticGeometry.Topology.Compactness.LocallyCompact

/-!
# Almost holomorphic extension along a totally real map, near a compact set

Let `M` be a Hausdorff complex manifold of complex dimension `n`, with a continuous Riemannian
metric `g`, and `φ : ℝⁿ → M` a smooth map, injective on an open set `U`, whose tangent images at
the points of a compact `K ⊆ U` are maximal totally real. Given `f : ℝⁿ → ℂ` smooth on `U` and a
nonnegative function `ρ₀` vanishing along `φ`, with critical Hessian positive off the tangent
images of `φ`, this file builds one map `F₀ : M → ℂ`, smooth near `φ '' K`, with `F₀ ∘ φ = f`
near `K` and `‖∂̄ F₀ (v)‖ ^ 2 ≤ C * ρ₀ ^ k * g(v, v)` near `φ '' K`.

## Main results

* `ContMDiffOn.exists_almostHolomorphic_extension`: the extension above. The local extensions of
  `ContMDiffOn.exists_almostHolomorphic_extension_of_mem`, at finitely many points of `K`, are
  glued by finitely many smooth `χᵢ ≥ 0` with sum `1` on a compact neighbourhood of `φ '' K` (Tau
  Ceti's `IsCompact.exists_finset_contMDiff_sum_eq_one`, which needs no σ-compactness). The
  localization `ContinuousOn.exists_isOpen_forall_isOpen_exists_inter_preimage_eq` makes the
  open sets of the local extensions small enough that each `Fᵢ` with `χᵢ (φ y) ≠ 0` agrees with
  `f` at `y`. The bound on `∂̄ (∑ χᵢ Fᵢ)` is
  `TauCeti.SmoothAlmostComplexStructure.norm_dbarFunction_fun_sum_ofReal_smul_le`, with the
  differences `Fᵢ - Fⱼ` of size `O(ρ₀ ^ ((k + 1) / 2))` by
  `ContMDiffOn.exists_norm_sq_le_mul_pow_of_dbarFunction_le`, and `∂̄ χᵢ` bounded by `g`
  (`TauCeti.SmoothAlmostComplexStructure.exists_eventually_norm_dbarFunction_sq_le`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open Bundle Filter Set TauCeti SmoothAlmostComplexStructure
open scoped Topology ContDiff Manifold ComplexManifold

variable {ι E M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The gluing bound at one point `φ x₀`. Let `χᵢ` be finitely many smooth real functions with
values in `[-1, 1]` and sum `1` near `φ x₀`, and let `Fᵢ` be, for each `i` with `φ x₀` in the
topological support of `χᵢ`, smooth near `φ x₀` and equal to `f` along `φ` near `x₀`, with
`‖∂̄ Fᵢ (v)‖ ^ 2 ≤ Cᵢ * ρ₀ ^ k * g(v, v)` near `φ x₀`. Then `∂̄ (∑ χᵢ Fᵢ)` satisfies such a bound
near `φ x₀`. -/
private theorem exists_eventually_norm_dbarFunction_sum_sq_le
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    (htr : IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap))
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (k : ℕ) {ρ₀ : M → ℝ}
    (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x₀)) (hρ0 : ∀ᶠ y in 𝓝 (φ x₀), 0 ≤ ρ₀ y)
    (hρφ : ∀ᶠ x in 𝓝 x₀, ρ₀ (φ x) = 0)
    (hpos : ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x₀) w w)
    {κ : Type*} [Fintype κ] {χ : κ → M → ℝ} (hχ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ i))
    (hχ1 : ∀ i y, |χ i y| ≤ 1) (hsum : ∀ᶠ y in 𝓝 (φ x₀), ∑ i, χ i y = 1)
    {F : κ → M → ℂ} {f : (ι → ℝ) → ℂ} {C : κ → ℝ}
    (hFs : ∀ i, φ x₀ ∈ tsupport (χ i) →
      ∀ᶠ y in 𝓝 (φ x₀), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (F i) y)
    (hFf : ∀ i, φ x₀ ∈ tsupport (χ i) → ∀ᶠ x in 𝓝 x₀, F i (φ x) = f x)
    (hFC : ∀ i, φ x₀ ∈ tsupport (χ i) → ∀ᶠ y in 𝓝 (φ x₀), ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(ofComplexManifold E M).dbarFunction (F i) y v‖ ^ 2 ≤ C i * ρ₀ y ^ k * g.inner y v v) :
    ∃ B, ∀ᶠ y in 𝓝 (φ x₀), ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(ofComplexManifold E M).dbarFunction (fun y ↦ ∑ i, (χ i y : ℂ) • F i y) y v‖ ^ 2 ≤
        B * ρ₀ y ^ k * g.inner y v v := by
  classical
  set p := φ x₀
  set s := Finset.univ.filter fun i ↦ p ∈ tsupport (χ i)
  have hs : ∀ i, i ∈ s ↔ p ∈ tsupport (χ i) := by simp [s]
  -- The cutoffs outside `s` vanish near `p`.
  have hout : ∀ᶠ y in 𝓝 p, ∀ i, i ∉ s → y ∉ tsupport (χ i) := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds ((hs i).not.1 hi)]
        with y hy _ using hy
  -- An index `i₀ ∈ s`.
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hsum.self_of_nhds.trans_ne one_ne_zero)
  have hi₀s : i₀ ∈ s := (hs i₀).2 (subset_tsupport _ hi₀)
  -- The differences `Fᵢ - Fᵢ₀` are `O(ρ₀ ^ (k + 1))` near `p`.
  have hpair : ∀ i ∈ s, ∃ C', ∀ᶠ y in 𝓝 p, ‖F i y - F i₀ y‖ ^ 2 ≤ C' * ρ₀ y ^ (k + 1) := by
    intro i hi
    have hi' := (hs i).1 hi
    have hi₀' := (hs i₀).1 hi₀s
    obtain ⟨V, hVo, hpV, C', hC'⟩ := hφ.exists_norm_sq_le_mul_pow_of_dbarFunction_le hcard hU hx₀
      htr g k hρ hρ0 hρφ hpos (D := F i - F i₀) (C := 2 * (C i + C i₀))
      (((hFs i hi').self_of_nhds.sub (hFs i₀ hi₀').self_of_nhds).of_le (by exact_mod_cast le_top))
      (by filter_upwards [hFf i hi', hFf i₀ hi₀'] with x h1 h2; simp [h1, h2])
      (by
        filter_upwards [hFs i hi', hFs i₀ hi₀', hFC i hi', hFC i₀ hi₀'] with y h1 h2 h3 h4 v
        rw [(ofComplexManifold E M).dbarFunction_sub (h1.mdifferentiableAt (by simp))
          (h2.mdifferentiableAt (by simp))]
        have h := norm_sub_le ((ofComplexManifold E M).dbarFunction (F i) y v)
          ((ofComplexManifold E M).dbarFunction (F i₀) y v)
        rw [sub_apply]
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [h3 v, h4 v, sq_nonneg (‖(ofComplexManifold E M).dbarFunction (F i) y v‖ -
          ‖(ofComplexManifold E M).dbarFunction (F i₀) y v‖)])
    exact ⟨C', Filter.mem_of_superset (hVo.mem_nhds hpV) fun y hy ↦ (hC' y hy).1⟩
  choose! C' hC' using hpair
  -- `∂̄ χᵢ` is bounded by `g` near `p`.
  have hχB : ∀ i, ∃ B, ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(ofComplexManifold E M).dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ ^ 2 ≤ B * g.inner y v v :=
    fun i ↦ exists_eventually_norm_dbarFunction_sq_le g
      ((Complex.ofRealCLM.contMDiff.comp (hχ i)).contMDiffAt.of_le (by exact_mod_cast le_top))
  choose B hB using hχB
  -- `ρ₀` lies in `[0, 1]` near `p`.
  have hρp : ρ₀ p = 0 := hρφ.self_of_nhds
  have hρ1 : ∀ᶠ y in 𝓝 p, ρ₀ y < 1 :=
    hρ.continuousAt.eventually (gt_mem_nhds (by rw [hρp]; norm_num))
  have hg0 : ∀ y (v : TangentSpace 𝓘(ℝ, E) y), 0 ≤ g.inner y v v :=
    fun y v ↦ by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (g.pos y v hv).le
  refine ⟨s.card * ∑ i ∈ s, 2 * (C i + max (B i) 0 * max (C' i) 0), ?_⟩
  filter_upwards [hout.eventually_nhds, hsum.eventually_nhds, hρ0, hρ1,
    eventually_all_finset s |>.2 fun i hi ↦ (hFs i ((hs i).1 hi)).and
      ((hFC i ((hs i).1 hi)).and (hC' i hi)), eventually_all.2 hB] with y hyo hys hy0 hy1 hyF hyB v
  set J := ofComplexManifold E M
  -- Near `y`, the sum over all indices is the sum over `s`.
  have heq : (fun y ↦ ∑ i, (χ i y : ℂ) • F i y) =ᶠ[𝓝 y]
      fun y ↦ ∑ i ∈ s, (χ i y : ℂ) • F i y := by
    filter_upwards [hyo] with z hz
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
    simp [image_eq_zero_of_notMem_tsupport (hz i hi)]
  have hsum' : ∀ᶠ z in 𝓝 y, ∑ i ∈ s, χ i z = 1 := by
    filter_upwards [hyo, hys] with z hz hz1
    rw [← hz1]
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
    exact image_eq_zero_of_notMem_tsupport (hz i hi)
  have hle := J.norm_dbarFunction_fun_sum_ofReal_smul_le
    (fun i _ ↦ ((hχ i).mdifferentiable (by simp)) y)
    (fun i hi ↦ (hyF i hi).1.mdifferentiableAt (by simp)) hsum' (F i₀ y) v
  rw [J.dbarFunction_congr_of_eventuallyEq heq]
  set a := ρ₀ y ^ k * g.inner y v v
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg hy0 k) (hg0 y v)
  -- Each term of the bound is at most `2 (Cᵢ + Bᵢ C'ᵢ) a`, squared.
  have hterm : ∀ i ∈ s, (|χ i y| * ‖J.dbarFunction (F i) y v‖ +
      ‖J.dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ * ‖F i y - F i₀ y‖) ^ 2 ≤
        2 * (C i + max (B i) 0 * max (C' i) 0) * a := by
    intro i hi
    obtain ⟨-, hFC', hD⟩ := hyF i hi
    have h1 : (|χ i y| * ‖J.dbarFunction (F i) y v‖) ^ 2 ≤ C i * a := by
      rw [mul_pow, ← mul_assoc]
      calc _ ≤ 1 * ‖J.dbarFunction (F i) y v‖ ^ 2 := by
            gcongr; rw [sq_abs]; nlinarith [hχ1 i y, abs_nonneg (χ i y), sq_abs (χ i y)]
        _ ≤ _ := by rw [one_mul]; exact hFC' v
    have hρk : ρ₀ y ^ (k + 1) ≤ ρ₀ y ^ k := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ k)
    have h2 : (‖J.dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ * ‖F i y - F i₀ y‖) ^ 2 ≤
        max (B i) 0 * max (C' i) 0 * a := by
      rw [mul_pow]
      calc _ ≤ (max (B i) 0 * g.inner y v v) * (max (C' i) 0 * ρ₀ y ^ k) := by
            refine mul_le_mul ((hyB i v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (hg0 y v))) (hD.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg hy0 _)).trans (mul_le_mul_of_nonneg_left hρk (le_max_right _ _))))
              (sq_nonneg _) (mul_nonneg (le_max_right _ _) (hg0 y v))
        _ = _ := by ring
    nlinarith [sq_nonneg (|χ i y| * ‖J.dbarFunction (F i) y v‖ -
      ‖J.dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ * ‖F i y - F i₀ y‖)]
  calc _ ≤ (∑ i ∈ s, (|χ i y| * ‖J.dbarFunction (F i) y v‖ +
        ‖J.dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ * ‖F i y - F i₀ y‖)) ^ 2 := by
        rw [Finset.sum_add_distrib]; gcongr
    _ ≤ s.card * ∑ i ∈ s, (|χ i y| * ‖J.dbarFunction (F i) y v‖ +
        ‖J.dbarFunction (fun y ↦ (χ i y : ℂ)) y v‖ * ‖F i y - F i₀ y‖) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * ∑ i ∈ s, 2 * (C i + max (B i) 0 * max (C' i) 0) * a := by
        gcongr with i hi; exact hterm i hi
    _ = _ := by rw [← Finset.sum_mul]; simp only [a]; ring

/-- **An almost holomorphic extension along a totally real map, near a compact set.** On a
Hausdorff complex manifold `M` whose complex dimension is `n = Fintype.card ι`, with a
continuous Riemannian metric `g`, let `φ : ℝⁿ → M` be smooth and injective on an open set `U`,
with maximal totally real tangent images at the points of a compact `K ⊆ U`. Let `f : ℝⁿ → ℂ`
be smooth on `U`, `k : ℕ`, and `ρ₀ : M → ℝ` be, at each point `φ x` with `x ∈ K`, `C²`,
nonnegative nearby, zero along `φ` near `x`, and with critical Hessian positive on every vector
outside the tangent image of `φ` at `x`. Then there are an open set `V ⊇ φ '' K`, a map
`F₀ : M → ℂ` smooth on `V` with `F₀ ∘ φ = f` on an open set containing `K`, and a constant `C`
with `‖∂̄ F₀ x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g x v v` for `x ∈ V`, where `∂̄` is
`(ofComplexManifold E M).dbarFunction`. -/
theorem _root_.ContMDiffOn.exists_almostHolomorphic_extension [T2Space M]
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hinj : InjOn φ U) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ x ∈ K, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap))
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {ρ₀ : M → ℝ}
    (hρ : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x))
    (hρ0 : ∀ x ∈ K, ∀ᶠ y in 𝓝 (φ x), 0 ≤ ρ₀ y)
    (hρφ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ρ₀ (φ y) = 0)
    (hpos : ∀ x ∈ K, ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x) w w) :
    ∃ V, IsOpen V ∧ φ '' K ⊆ V ∧ ∃ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ V ∧
      (∃ U₀, IsOpen U₀ ∧ K ⊆ U₀ ∧ EqOn (F₀ ∘ φ) f U₀) ∧ ∃ C, ∀ x ∈ V, ∀ v,
        ‖(ofComplexManifold E M).dbarFunction F₀ x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v := by
  classical
  have hφc : ∀ x ∈ U, ContinuousAt φ x := fun x hx ↦ hφ.continuousOn.continuousAt (hU.mem_nhds hx)
  -- An open `W ⊇ K` on which preimages under `φ` of open sets of `M` are the open sets.
  obtain ⟨W, hWo, hKW, hWU, hWA⟩ :=
    hφ.continuousOn.exists_isOpen_forall_isOpen_exists_inter_preimage_eq hinj hU hK hKU
  -- The local extensions, on open sets `N x` small enough that `F x (φ y) = f y` when `y ∈ W`
  -- and `φ y ∈ N x`.
  have hloc : ∀ x ∈ K, ∃ N, IsOpen N ∧ φ x ∈ N ∧ ∃ F : M → ℂ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F N ∧ (∀ y ∈ W, φ y ∈ N → F (φ y) = f y) ∧ ∃ C,
        ∀ y ∈ N, ∀ v : TangentSpace 𝓘(ℝ, E) y,
          ‖(ofComplexManifold E M).dbarFunction F y v‖ ^ 2 ≤ C * ρ₀ y ^ k * g.inner y v v := by
    intro x hx
    obtain ⟨V, hVo, hxV, U₀, hU₀o, hxU₀, F, hF, hFf, C, hC⟩ :=
      hφ.exists_almostHolomorphic_extension_of_mem hcard hU (hKU hx) (htr x hx) g hf k
        (hρ x hx) (hρ0 x hx) (hρφ x hx) (hpos x hx)
    obtain ⟨O, hOo, hO⟩ := hWA U₀ hU₀o
    have hxO : x ∈ W ∩ φ ⁻¹' O := by rw [hO]; exact ⟨hKW hx, hxU₀⟩
    refine ⟨V ∩ O, hVo.inter hOo, ⟨hxV, hxO.2⟩, F, hF.mono inter_subset_left,
      fun y hy hyN ↦ ?_, C, fun y hy ↦ hC y hy.1⟩
    have hy' : y ∈ W ∩ U₀ := by rw [← hO]; exact ⟨hy, hyN.2⟩
    exact hFf hy'.2
  choose! N hNo hxN F hF hFf C hC using hloc
  -- Finitely many of them cover `φ '' K`, and a compact `L` sits between.
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ φ ⁻¹' N x)
    fun x hx ↦ (hφc x (hKU hx)).preimage_mem_nhds ((hNo x hx).mem_nhds (hxN x hx))
  have hφK : φ '' K ⊆ ⋃ x ∈ t, N x := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hKt hx
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between
    (hK.image_of_continuousOn (hφ.continuousOn.mono hKU))
    (isOpen_biUnion fun x hx ↦ hNo x (htK x hx)) hφK
  -- Finitely many smooth functions `ρ i`, `i ∈ s`, subordinate to the `N x`, `x ∈ t`, with sum
  -- `1` on `L`; `χ i` is `ρ i` for `i ∈ s` and `0` otherwise.
  obtain ⟨s, ρ, hρN, -, hρ0', hρ1, hρL⟩ := hL.exists_finset_contMDiff_sum_eq_one 𝓘(ℝ, E)
    (n := (∞ : ℕ∞ω)) le_rfl (U := fun i : t ↦ N i) (fun i ↦ hNo i (htK i i.prop)) fun y hy ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hLN hy)
      exact ⟨⟨x, hx⟩, hyx⟩
  set χ : t → M → ℝ := fun i y ↦ if i ∈ s then ρ i y else 0
  have hχs : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [χ, hi] using (ρ i).contMDiff
    · simpa [χ, hi] using contMDiff_const (c := (0 : ℝ))
  have hχN : ∀ i, tsupport (χ i) ⊆ N i := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [χ, hi] using hρN i
    · simp [χ, hi]
  have hχ1 : ∀ i y, |χ i y| ≤ 1 := fun i y ↦ by
    by_cases hi : i ∈ s
    · simp only [χ, hi, ite_true]
      rw [abs_of_nonneg (hρ0' i y)]
      exact (Finset.single_le_sum (fun j _ ↦ hρ0' j y) hi).trans (hρ1 y)
    · simp [χ, hi]
  have hsum : ∀ y ∈ L, ∑ i, χ i y = 1 := fun y hy ↦ by
    simp only [χ, Finset.sum_ite_mem, Finset.univ_inter]
    exact hρL y hy
  set F₀ : M → ℂ := fun y ↦ ∑ i : t, (χ i y : ℂ) • F i y
  -- `F₀` is smooth: each term is smooth on `N i` and zero off the support of `χ i`.
  have hF₀s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ := by
    refine contMDiff_finsetSum fun i _ y ↦ ?_
    by_cases hy : y ∈ N i
    · simp only [Complex.coe_smul]
      exact (hχs i).contMDiffAt.smul
        ((hF i (htK i i.prop)).contMDiffAt ((hNo i (htK i i.prop)).mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds
        fun h ↦ hy (hχN i h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  -- `F₀ ∘ φ = f` on `U₀ = W ∩ φ⁻¹ (interior L)`.
  have hF₀f : ∃ U₀, IsOpen U₀ ∧ K ⊆ U₀ ∧ EqOn (F₀ ∘ φ) f U₀ := by
    refine ⟨W ∩ φ ⁻¹' interior L, (hφ.continuousOn.mono hWU).isOpen_inter_preimage hWo
      isOpen_interior, fun x hx ↦ ⟨hKW hx, hKL (mem_image_of_mem φ hx)⟩, fun y hy ↦ ?_⟩
    have hterm : ∀ i : t, (χ i (φ y) : ℂ) • F i (φ y) = (χ i (φ y) : ℂ) • f y := by
      intro i
      by_cases hi : χ i (φ y) = 0
      · simp [hi]
      · rw [hFf i (htK i i.prop) y hy.1 (hχN i (subset_tsupport _ hi))]
    simp only [Function.comp_apply, F₀, hterm, ← Finset.sum_smul, ← Complex.ofReal_sum,
      hsum (φ y) (interior_subset hy.2), Complex.ofReal_one, one_smul]
  -- The bound near each point of `φ '' K`.
  have hglob : ∀ x ∈ K, ∃ Y, IsOpen Y ∧ φ x ∈ Y ∧ ∃ B, ∀ y ∈ Y, 0 ≤ ρ₀ y ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) y,
        ‖(ofComplexManifold E M).dbarFunction F₀ y v‖ ^ 2 ≤ B * ρ₀ y ^ k * g.inner y v v := by
    intro x hx
    have hxW : W ∈ 𝓝 x := hWo.mem_nhds (hKW hx)
    have hN : ∀ i : t, φ x ∈ tsupport (χ i) → N i ∈ 𝓝 (φ x) := fun i hi ↦
      (hNo i (htK i i.prop)).mem_nhds (hχN i hi)
    obtain ⟨B, hB⟩ := exists_eventually_norm_dbarFunction_sum_sq_le hcard hU hφ (hKU hx)
      (htr x hx) g k (hρ x hx) (hρ0 x hx) (hρφ x hx) (hpos x hx) (χ := χ) hχs hχ1
      (Filter.mem_of_superset (isOpen_interior.mem_nhds (hKL (mem_image_of_mem φ hx)))
        fun y hy ↦ hsum y (interior_subset hy))
      (F := fun i ↦ F i) (f := f) (C := fun i ↦ C i)
      (fun i hi ↦ Filter.mem_of_superset (hN i hi) fun y hy ↦
        (hF i (htK i i.prop)).contMDiffAt ((hNo i (htK i i.prop)).mem_nhds hy))
      (fun i hi ↦ by
        filter_upwards [hxW, (hφc x (hKU hx)).preimage_mem_nhds (hN i hi)] with y hyW hyN
        exact hFf i (htK i i.prop) y hyW hyN)
      (fun i hi ↦ Filter.mem_of_superset (hN i hi) fun y hy ↦ hC i (htK i i.prop) y hy)
    obtain ⟨Y, hYs, hYo, hxY⟩ := _root_.mem_nhds_iff.1 (hB.and (hρ0 x hx))
    exact ⟨Y, hYo, hxY, B, fun y hy ↦ ⟨(hYs hy).2, (hYs hy).1⟩⟩
  choose! Y hYo hxY B hB using hglob
  obtain ⟨t', ht'K, hKt'⟩ := hK.elim_nhds_subcover (fun x ↦ φ ⁻¹' Y x)
    fun x hx ↦ (hφc x (hKU hx)).preimage_mem_nhds ((hYo x hx).mem_nhds (hxY x hx))
  refine ⟨⋃ x ∈ t', Y x, isOpen_biUnion fun x hx ↦ hYo x (ht'K x hx), ?_, F₀,
    hF₀s.contMDiffOn, hF₀f, ∑ x ∈ t', max (B x) 0, fun y hy v ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hKt' hx
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  obtain ⟨hy0, hyB⟩ := hB x (ht'K x hx) y hyx
  have ha : 0 ≤ ρ₀ y ^ k * g.inner y v v := mul_nonneg (pow_nonneg hy0 k) (by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos y v hv).le)
  calc _ ≤ B x * ρ₀ y ^ k * g.inner y v v := hyB v
    _ ≤ max (B x) 0 * (ρ₀ y ^ k * g.inner y v v) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    _ ≤ (∑ x ∈ t', max (B x) 0) * (ρ₀ y ^ k * g.inner y v v) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun x _ ↦ le_max_right (B x) 0) hx) ha
    _ = _ := by ring

end SymplecticGeometry

end

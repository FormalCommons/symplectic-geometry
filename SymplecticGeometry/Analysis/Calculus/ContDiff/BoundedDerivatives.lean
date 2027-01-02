/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Normed.Group.Bounded

/-!
# More smooth functions with bounded derivatives

Tau Ceti's `TauCeti.smoothBoundedDerivatives 𝕜 E F` is the subspace of smooth maps `E → F` whose
derivatives of each order are bounded. This file adds ways to produce its elements, and two
criteria for Tau Ceti's `TauCeti.BddDerivOn`, bounded derivatives up to a finite order on a set.

## Main results

* `TauCeti.comp_continuousLinearMap_mem_smoothBoundedDerivatives`: precomposing with a continuous
  linear map keeps the derivatives bounded, by Tau Ceti's bound
  `ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le`.
* `TauCeti.smul_const_mem_smoothBoundedDerivatives`: a scalar function with bounded derivatives
  times a fixed vector, by the Leibniz rule
  `ContinuousLinearMap.mem_smoothBoundedDerivatives_of_bilinear`.
* `TauCeti.mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv`: a smooth bounded map whose
  derivative has compact support; its derivatives of positive order are those of a smooth map of
  compact support, which Mathlib's `HasCompactSupport.exists_bound_iteratedFDeriv`
  bounds.
* `TauCeti.mem_smoothBoundedDerivatives_of_eventually_eq`: a smooth map on `ℝ` that is constant
  near `-∞` and near `+∞`, such as the derivative of a function of constant slope at each end.
* `TauCeti.bddDerivOn_of_forall_exists_bound`: a `Cᵏ` map on a set whose derivatives of each
  order `i ≤ k` are bounded there has bounded derivatives up to order `k` there.
* `TauCeti.bddDerivOn_of_forall_eventuallyEq_comp`: a map that agrees near each point `x` of a
  set with `g ∘ φ`, for a fixed `g` that is `Cᵏ` near a compact set `K` and a map `φ`, which may
  depend on `x`, sending `x` into `K` with derivatives at `x` bounded independently of `x`, has
  bounded derivatives up to order `k` on that set.

The proof of `TauCeti.bddDerivOn_of_forall_exists_bound` is that of Tau Ceti's
`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_exists`, done on a set. The proof of
`TauCeti.bddDerivOn_of_forall_eventuallyEq_comp` is that of Tau Ceti's
`TauCeti.exists_bound_iteratedFDeriv_comp_of_isCompact`, which bounds the derivatives of `g ∘ f`
on the whole space for one globally smooth `f`, done at each point with its own map `φ`; both rest
on Tau Ceti's Faà di Bruno bound `IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Precomposing a smooth map with bounded derivatives with a continuous linear map gives a smooth
map with bounded derivatives. -/
theorem comp_continuousLinearMap_mem_smoothBoundedDerivatives {f : F → G}
    (hf : f ∈ smoothBoundedDerivatives 𝕜 F G) (L : E →L[𝕜] F) :
    f ∘ L ∈ smoothBoundedDerivatives 𝕜 E G := by
  rw [mem_smoothBoundedDerivatives] at hf ⊢
  refine ⟨hf.1.comp L.contDiff, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 m
  refine ⟨C * ‖L‖ ^ m, fun x ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_right_le hf.1 x (by simp)).trans
    (mul_le_mul_of_nonneg_right (hC (L x)) (by positivity))

/-- A scalar function with bounded derivatives times a fixed vector has bounded derivatives. -/
theorem smul_const_mem_smoothBoundedDerivatives {g : E → 𝕜}
    (hg : g ∈ smoothBoundedDerivatives 𝕜 E 𝕜) (c : F) :
    (fun x ↦ g x • c) ∈ smoothBoundedDerivatives 𝕜 E F :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜).mem_smoothBoundedDerivatives_of_bilinear hg
    (const_mem_smoothBoundedDerivatives c)

/-- A smooth bounded map whose derivative has compact support has bounded derivatives of every
order. -/
theorem mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv {f : E → F}
    (hf : ContDiff 𝕜 ∞ f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (fderiv 𝕜 f)) :
    f ∈ smoothBoundedDerivatives 𝕜 E F := by
  refine (mem_smoothBoundedDerivatives 𝕜 E F).2 ⟨hf, fun m ↦ ?_⟩
  rcases m with _ | m
  · simpa only [norm_iteratedFDeriv_zero] using hb
  · obtain ⟨C, -, hC⟩ := hc.exists_bound_iteratedFDeriv (hf.fderiv_right (by simp)) m
    exact ⟨C, fun x ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hC m le_rfl x⟩

/-- A smooth map on `ℝ` that is constant near `-∞` and constant near `+∞` has bounded derivatives
of every order: it is bounded, and its derivative vanishes off a compact interval. -/
theorem mem_smoothBoundedDerivatives_of_eventually_eq [NormedSpace ℝ F] {g : ℝ → F} {a b : F}
    (hg : ContDiff ℝ ∞ g) (hbot : ∀ᶠ s in atBot, g s = a) (htop : ∀ᶠ s in atTop, g s = b) :
    g ∈ smoothBoundedDerivatives ℝ ℝ F := by
  refine mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv hg
    (hg.continuous.exists_forall_norm_le_of_eventually_eq hbot htop) ?_
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 hbot
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 htop
  -- Off `[T₁, T₂]` the map is locally constant, so its derivative vanishes there.
  refine HasCompactSupport.intro (isCompact_Icc (a := T₁) (b := T₂)) fun s hs ↦ ?_
  rcases not_and_or.1 (mem_Icc.not.1 hs) with hs | hs
  · have : g =ᶠ[𝓝 s] fun _ ↦ a :=
      Filter.mem_of_superset (Iio_mem_nhds (not_le.1 hs)) fun u hu ↦ hT₁ u (le_of_lt hu)
    rw [this.fderiv_eq, fderiv_const_apply]
  · have : g =ᶠ[𝓝 s] fun _ ↦ b :=
      Filter.mem_of_superset (Ioi_mem_nhds (not_le.1 hs)) fun u hu ↦ hT₂ u (le_of_lt hu)
    rw [this.fderiv_eq, fderiv_const_apply]

/-- A map that is `Cᵏ` on `s`, with each derivative of order `i ≤ k` bounded on `s`, has bounded
derivatives up to order `k` on `s`: the bounds of the finitely many orders have a common bound. -/
theorem bddDerivOn_of_forall_exists_bound {f : E → F} {s : Set E} {k : ℕ}
    (hf : ContDiffOn 𝕜 k f s) (hb : ∀ i ≤ k, ∃ C, ∀ x ∈ s, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) :
    BddDerivOn 𝕜 k f s := by
  choose C hC using fun i ↦ (em (i ≤ k)).elim (fun hi ↦ (hb i hi).imp fun _ h _ ↦ h)
    fun hi ↦ ⟨0, fun h ↦ absurd h hi⟩
  exact bddDerivOn_iff.2 ⟨hf, ∑ i ∈ Finset.range (k + 1), max (C i) 0,
    fun i hi x hx ↦ (hC i hi x hx).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun i ↦ max (C i) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))))⟩

/-- **Bounded derivatives through a map into a compact set.** Let `g` be `Cᵏ` on an open set `U`
containing a compact set `K`. Suppose that near each point `x ∈ s` the map `f` agrees with
`g ∘ φ` for some `φ`, which may depend on `x`, that is `Cᵏ` at `x`, sends `x` into `K`, and whose
derivatives at `x` of orders `1, …, k` have norm at most `C`, with `C` independent of `x`. Then `f`
has bounded derivatives up to order `k` on `s`. -/
theorem bddDerivOn_of_forall_eventuallyEq_comp {g : F → G} {U K : Set F} {f : E → G} {s : Set E}
    {k : ℕ} {C : ℝ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 k g U)
    (hf : ∀ x ∈ s, ∃ φ : E → F, f =ᶠ[𝓝 x] g ∘ φ ∧ φ x ∈ K ∧ ContDiffAt 𝕜 k φ x ∧
      ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv 𝕜 j φ x‖ ≤ C) :
    BddDerivOn 𝕜 k f s := by
  obtain ⟨A, hA₁, hA⟩ := hK.exists_norm_iteratedFDeriv_comp_le_mul_pow (E := E) hU hKU hg
  obtain ⟨B, -, hB⟩ := hg.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  have hD : 1 ≤ max 1 C := le_max_left _ _
  refine bddDerivOn_iff.2 ⟨fun x hx ↦ ?_, max B ((A * max 1 C) ^ k), fun i hi x hx ↦ ?_⟩
  · obtain ⟨φ, hfφ, hφK, hφ, -⟩ := hf x hx
    exact (((hg.contDiffAt (hU.mem_nhds (hKU hφK))).comp x hφ).congr_of_eventuallyEq
      hfφ).contDiffWithinAt
  obtain ⟨φ, hfφ, hφK, hφ, hφC⟩ := hf x hx
  rw [(hfφ.iteratedFDeriv 𝕜 i).self_of_nhds]
  rcases Nat.eq_zero_or_pos i with rfl | hi₁
  · simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using
      (hB 0 k.zero_le _ hφK).trans (le_max_left _ _)
  calc ‖iteratedFDeriv 𝕜 i (g ∘ φ) x‖ ≤ (A * max 1 C) ^ i :=
        hA φ x hφK hφ (max 1 C) (fun j hj₁ hj ↦ (hφC j hj₁ hj).trans
          ((le_max_right 1 C).trans (le_self_pow₀ hD (by omega)))) i hi₁ hi
    _ ≤ (A * max 1 C) ^ k := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA₁ hD) hi
    _ ≤ max B ((A * max 1 C) ^ k) := le_max_right _ _

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Lower bounds for injective linear maps and their families

An injective linear map out of a finite-dimensional normed space over a complete field is
antilipschitz (`LinearMap.injective_iff_antilipschitz`), so `‖v‖ ≤ C * ‖f v‖` for some `C > 0`;
the same holds on a finite-dimensional submodule on which the map vanishes at no nonzero vector.
This file makes the constant uniform along a family: if `L : X → E →L[𝕜] F` is continuous on a
compact set `K` and each `L x`, `x ∈ K`, is injective, then one constant works for every
`x ∈ K`. Applied to the frame maps
`c ↦ ∑ l, c l • b l x` of a family of vectors that depend continuously on `x` and are linearly
independent at every point of `K`, this bounds the coordinates in the frame uniformly on `K`.

## Main results

* `LinearMap.exists_norm_le_mul_norm_apply`: an injective linear map `f` out of a
  finite-dimensional space satisfies `‖v‖ ≤ C * ‖f v‖` for some `C > 0`.
* `LinearMap.exists_forall_mem_norm_le_mul_norm_apply`: the same bound for every `v` of a
  finite-dimensional submodule `V`, when `f` vanishes at no nonzero vector of `V`.
* `LinearMap.exists_norm_apply_le_mul_norm_apply_apply`: the same bound on the range of a linear
  map `P`, as `‖P v‖ ≤ C * ‖f (P v)‖` for every `v`.
* `LinearMap.exists_pos_forall_mem_of_norm_apply_le`: with such bounds on the ranges of `P` and
  `1 - P`, in any normed space, every neighbourhood of `0` contains the boxes
  `{z | ‖f₁ (P z)‖ ≤ r, ‖f₂ ((1 - P) z)‖ ≤ r}` of small radius.
* `IsCompact.exists_norm_le_mul_norm_apply_of_continuousOn`: there is `C > 0` with
  `‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E`.
* `IsCompact.exists_antilipschitzWith_of_continuousOn`: there is `C > 0` such that every `L x`,
  `x ∈ K`, is `AntilipschitzWith C`.
* `IsCompact.exists_norm_le_mul_norm_sum_smul_of_linearIndependent`: for a continuous family of
  linearly independent vectors `b l x`, there is `C > 0` with `‖c‖ ≤ C * ‖∑ l, c l • b l x‖` for
  every `x ∈ K` and every `c`.
* `IsCompact.exists_sum_smul_eq_and_norm_le_of_linearIndependent`: if moreover the `b l x` form a
  basis at each `x ∈ K`, every `v` has coordinates `c` in it with `‖c l‖ ≤ C * ‖v‖`.
* `IsCompact.exists_norm_apply_le_mul_sum_norm_apply_of_linearIndependent`: then every semilinear
  map `L` out of `F` satisfies `‖L v‖ ≤ C * ‖v‖ * ∑ l, ‖L (b l x)‖` for every `x ∈ K`.

## Implementation notes

The step from bounds at each point of `K` to one uniform bound is Tau Ceti's
`IsCompact.exists_forall_norm_le_mul_norm_apply`. This file only supplies the bound at each point,
`LinearMap.exists_norm_le_mul_norm_apply`, and makes the constant positive.
-/

public section

open scoped Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]
  {K : Set X} {L : X → E →L[𝕜] F}

namespace LinearMap

/-- An injective linear map `f` out of a finite-dimensional normed space over a complete field is
bounded below: there is `C > 0` with `‖v‖ ≤ C * ‖f v‖` for every `v`. -/
theorem exists_norm_le_mul_norm_apply (f : E →ₗ[𝕜] F) (hf : Function.Injective f) :
    ∃ C > 0, ∀ v, ‖v‖ ≤ C * ‖f v‖ := by
  obtain ⟨C, hC, h⟩ := f.injective_iff_antilipschitz.mp hf
  exact ⟨C, NNReal.coe_pos.2 hC, ZeroHomClass.bound_of_antilipschitz f h⟩

/-- A linear map `f` that vanishes on no nonzero vector of a finite-dimensional submodule `V` is
bounded below on `V`: there is `C > 0` with `‖v‖ ≤ C * ‖f v‖` for every `v ∈ V`. -/
theorem exists_forall_mem_norm_le_mul_norm_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f : G →ₗ[𝕜] F) {V : Submodule 𝕜 G} [FiniteDimensional 𝕜 V]
    (hf : ∀ v ∈ V, f v = 0 → v = 0) : ∃ C > 0, ∀ v ∈ V, ‖v‖ ≤ C * ‖f v‖ := by
  obtain ⟨C, hC, h⟩ := (f ∘ₗ V.subtype).exists_norm_le_mul_norm_apply
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hf v v.property hv))
  exact ⟨C, hC, fun v hv ↦ h ⟨v, hv⟩⟩

/-- A linear map `f` that vanishes at no nonzero vector of the finite-dimensional range of a
linear map `P` is bounded below on that range: there is `C > 0` with `‖P v‖ ≤ C * ‖f (P v)‖` for
every `v`. -/
theorem exists_norm_apply_le_mul_norm_apply_apply {G H : Type*} [AddCommGroup G] [Module 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (f : H →ₗ[𝕜] F) (P : G →ₗ[𝕜] H)
    [FiniteDimensional 𝕜 (range P)] (hf : ∀ v, f (P v) = 0 → P v = 0) :
    ∃ C > 0, ∀ v, ‖P v‖ ≤ C * ‖f (P v)‖ := by
  obtain ⟨C, hC, h⟩ := f.exists_forall_mem_norm_le_mul_norm_apply (V := range P) <| by
    rintro _ ⟨v, rfl⟩
    exact hf v
  exact ⟨C, hC, fun v ↦ h _ (mem_range_self P v)⟩

omit [CompleteSpace 𝕜] in
/-- **Small boxes lie in a given neighbourhood of `0`.** Let `P` be a linear endomorphism of a
normed space `G`, and `f₁`, `f₂` linear maps out of `G` with `‖P v‖ ≤ C₁ * ‖f₁ (P v)‖` and
`‖(1 - P) v‖ ≤ C₂ * ‖f₂ ((1 - P) v)‖` for every `v`. Then for every neighbourhood `S` of `0`
there is `r₀ > 0` such that `S` contains the box `{z | ‖f₁ (P z)‖ ≤ r, ‖f₂ ((1 - P) z)‖ ≤ r}`
for every `r ≤ r₀`. -/
theorem exists_pos_forall_mem_of_norm_apply_le {G F₁ F₂ : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] (f₁ : G →ₗ[𝕜] F₁) (f₂ : G →ₗ[𝕜] F₂)
    (P : G →ₗ[𝕜] G) {C₁ C₂ : ℝ} (h₁ : ∀ v, ‖P v‖ ≤ C₁ * ‖f₁ (P v)‖)
    (h₂ : ∀ v, ‖(1 - P) v‖ ≤ C₂ * ‖f₂ ((1 - P) v)‖) {S : Set G} (hS : S ∈ 𝓝 0) :
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ z, ‖f₁ (P z)‖ ≤ r → ‖f₂ ((1 - P) z)‖ ≤ r → z ∈ S := by
  set D₁ := max C₁ 0
  set D₂ := max C₂ 0
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  have hD₂ : 0 ≤ D₂ := le_max_right _ _
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have hr₀ : ε / (D₁ + D₂ + 1) * (D₁ + D₂ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε / (D₁ + D₂ + 1), by positivity, fun r hr z h1 h2 ↦ hεS (mem_ball_zero_iff.2 ?_)⟩
  have e1 : ‖P z‖ ≤ D₁ * (ε / (D₁ + D₂ + 1)) := (h₁ z).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h1.trans hr) hD₁)
  have e2 : ‖(1 - P) z‖ ≤ D₂ * (ε / (D₁ + D₂ + 1)) := (h₂ z).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h2.trans hr) hD₂)
  have e3 : ‖z‖ ≤ ‖P z‖ + ‖(1 - P) z‖ :=
    calc ‖z‖ = ‖P z + (1 - P) z‖ := by simp
      _ ≤ ‖P z‖ + ‖(1 - P) z‖ := norm_add_le _ _
  nlinarith

end LinearMap

namespace IsCompact

/-- A family of injective continuous linear maps out of a finite-dimensional space, continuous on
a compact set `K`, is uniformly bounded below on `K`: there is `C > 0` with `‖v‖ ≤ C * ‖L x v‖`
for every `x ∈ K` and every `v`. -/
theorem exists_norm_le_mul_norm_apply_of_continuousOn (hK : IsCompact K)
    (hL : ContinuousOn L K) (hinj : ∀ x ∈ K, Function.Injective (L x)) :
    ∃ C > 0, ∀ x ∈ K, ∀ v, ‖v‖ ≤ C * ‖L x v‖ := by
  obtain ⟨C, hC⟩ := hK.exists_forall_norm_le_mul_norm_apply hL fun x hx ↦
    let ⟨C, _, h⟩ := (L x : E →ₗ[𝕜] F).exists_norm_le_mul_norm_apply (by simpa using hinj x hx)
    ⟨C, fun v ↦ by simpa using h v⟩
  exact ⟨max C 1, by positivity, fun x hx v ↦
    (hC x hx v).trans (by gcongr; exact le_max_left _ _)⟩

/-- A family of injective continuous linear maps out of a finite-dimensional space, continuous on
a compact set `K`, is uniformly antilipschitz on `K`: one `C > 0` makes every `L x`, `x ∈ K`,
`AntilipschitzWith C`. -/
theorem exists_antilipschitzWith_of_continuousOn (hK : IsCompact K)
    (hL : ContinuousOn L K) (hinj : ∀ x ∈ K, Function.Injective (L x)) :
    ∃ C > 0, ∀ x ∈ K, AntilipschitzWith C (L x) := by
  obtain ⟨C, hCpos, hC⟩ := hK.exists_norm_le_mul_norm_apply_of_continuousOn hL hinj
  exact ⟨C.toNNReal, Real.toNNReal_pos.2 hCpos, fun x hx ↦ (L x).antilipschitz_of_bound
    fun v ↦ by simpa [Real.coe_toNNReal _ hCpos.le] using hC x hx v⟩

/-- **Uniform lower bound for a continuous frame.** If each `b l : X → F`, `l : ι`, is continuous
on a compact set `K` and the vectors `b l x` are linearly independent for every `x ∈ K`, then one
constant `C > 0` bounds every coefficient vector by its combination:
`‖c‖ ≤ C * ‖∑ l, c l • b l x‖` for every `x ∈ K` and every `c : ι → 𝕜`. -/
theorem exists_norm_le_mul_norm_sum_smul_of_linearIndependent {ι : Type*} [Fintype ι]
    {b : ι → X → F} (hK : IsCompact K) (hb : ∀ l, ContinuousOn (b l) K)
    (hli : ∀ x ∈ K, LinearIndependent 𝕜 fun l ↦ b l x) :
    ∃ C > 0, ∀ x ∈ K, ∀ c : ι → 𝕜, ‖c‖ ≤ C * ‖∑ l, c l • b l x‖ := by
  -- The frame map `c ↦ ∑ l, c l • b l x`, as a continuous linear map.
  let L : X → (ι → 𝕜) →L[𝕜] F := fun x ↦
    ∑ l, (ContinuousLinearMap.proj l : (ι → 𝕜) →L[𝕜] 𝕜).smulRight (b l x)
  have hL : ∀ x c, L x c = ∑ l, c l • b l x := fun x c ↦ by simp [L]
  have hcont : ContinuousOn L K := continuousOn_clm_apply.2 fun c ↦ by
    simp_rw [hL]
    exact continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.smul (hb l)
  obtain ⟨C, hC, h⟩ := hK.exists_norm_le_mul_norm_apply_of_continuousOn hcont
    fun x hx c d hcd ↦ (hli x hx).fintypeLinearCombination_injective <| by
      simpa [Fintype.linearCombination_apply, hL] using hcd
  exact ⟨C, hC, fun x hx c ↦ hL x c ▸ h x hx c⟩

/-- **Coordinates in a continuous frame are uniformly bounded on a compact set.** If each
`b l : X → F`, `l : ι`, is continuous on a compact set `K`, and for every `x ∈ K` the vectors
`b l x` are linearly independent and as many as `finrank 𝕜 F`, so form a basis of `F`, then there
is `C > 0` such that, for every `x ∈ K`, every `v : F` is `∑ l, c l • b l x` for some `c` with
`‖c l‖ ≤ C * ‖v‖` for every `l`. -/
theorem exists_sum_smul_eq_and_norm_le_of_linearIndependent [FiniteDimensional 𝕜 F]
    {ι : Type*} [Fintype ι] {b : ι → X → F} (hK : IsCompact K) (hb : ∀ l, ContinuousOn (b l) K)
    (hli : ∀ x ∈ K, LinearIndependent 𝕜 fun l ↦ b l x)
    (hcard : Fintype.card ι = Module.finrank 𝕜 F) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : F, ∃ c : ι → 𝕜, v = ∑ l, c l • b l x ∧ ∀ l, ‖c l‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := hK.exists_norm_le_mul_norm_sum_smul_of_linearIndependent hb hli
  refine ⟨C, hC, fun x hx v ↦ ?_⟩
  have hv : v ∈ Submodule.span 𝕜 (Set.range fun l ↦ b l x) := by
    rw [(hli x hx).span_eq_top_of_card_eq_finrank' hcard]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hv
  exact ⟨c, rfl, fun l ↦ (norm_le_pi_norm c l).trans (h x hx c)⟩

/-- **Linear maps are controlled by their values on a continuous frame.** If each `b l : X → F`,
`l : ι`, is continuous on a compact set `K`, and for every `x ∈ K` the vectors `b l x` are linearly
independent and as many as `finrank 𝕜 F`, then there is `C > 0` such that, for every `x ∈ K`, every
semilinear map `L : F →ₛₗ[σ] G` along an isometric `σ` and every `v : F`,
`‖L v‖ ≤ C * ‖v‖ * ∑ l, ‖L (b l x)‖`. -/
theorem exists_norm_apply_le_mul_sum_norm_apply_of_linearIndependent [FiniteDimensional 𝕜 F]
    {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {ι : Type*} [Fintype ι] {b : ι → X → F} (hK : IsCompact K) (hb : ∀ l, ContinuousOn (b l) K)
    (hli : ∀ x ∈ K, LinearIndependent 𝕜 fun l ↦ b l x)
    (hcard : Fintype.card ι = Module.finrank 𝕜 F) :
    ∃ C > 0, ∀ x ∈ K, ∀ {σ : 𝕜 →+* 𝕜} [RingHomIsometric σ] (L : F →ₛₗ[σ] G) (v : F),
      ‖L v‖ ≤ C * ‖v‖ * ∑ l, ‖L (b l x)‖ := by
  obtain ⟨C, hC, h⟩ := hK.exists_sum_smul_eq_and_norm_le_of_linearIndependent hb hli hcard
  refine ⟨C, hC, fun x hx σ _ L v ↦ ?_⟩
  obtain ⟨c, hv, hc⟩ := h x hx v
  calc ‖L v‖ ≤ ∑ l, ‖c l‖ * ‖L (b l x)‖ := by
        conv_lhs => rw [hv, map_sum]
        refine (norm_sum_le _ _).trans_eq ?_
        simp [norm_smul]
    _ ≤ ∑ l, C * ‖v‖ * ‖L (b l x)‖ := by gcongr with l; exact hc l
    _ = C * ‖v‖ * ∑ l, ‖L (b l x)‖ := by rw [Finset.mul_sum]

end IsCompact

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Data.Fintype.Lattice

/-!
# Families of linear maps on a finite-dimensional space

This file collects facts about families of linear maps out of a finite-dimensional normed space
over a complete field: their continuity, and lower bounds for injective ones.

A family `L t` of linear maps out of such a space that is continuous at `x` on each vector,
applied to a family `e t` of vectors continuous at `x`, is continuous at `x`. The family need not
be given as continuous linear maps: `ContinuousAt.linearMap_apply` turns it into one, makes it
continuous at `x` by Mathlib's `continuousAt_clm_apply`, and applies it by
`ContinuousAt.clm_apply`.

An injective linear map out of a finite-dimensional normed space over a complete field is
antilipschitz (`LinearMap.injective_iff_antilipschitz`), so `‖v‖ ≤ C * ‖f v‖` for some `C > 0`.
Restricted to a submodule that meets its kernel only in `0`, any linear map is injective, so it is
bounded below on that submodule, and the least of the constants bounds a finite family of such
maps below at once.
This file makes the constant uniform along a family: if `L : X → E →L[𝕜] F` is continuous on a
compact set `K` and each `L x`, `x ∈ K`, is injective, then one constant works for every
`x ∈ K`. Applied to the frame maps
`c ↦ ∑ l, c l • b l x` of a family of vectors that depend continuously on `x` and are linearly
independent at every point of `K`, this bounds the coordinates in the frame uniformly on `K`.

Two facts about limits use these bounds or the continuity of linear maps: vectors whose images
under maps tending to an injective one converge, converge themselves; and a family that tends to
a point of a submodule `K` splits, along a complement of `K`, into a part in `K` with the same
limit and a part in the complement.

## Main results

* `ContinuousAt.linearMap_apply`: `t ↦ L t (e t)` is continuous at `x` if each `t ↦ L t f` and
  `e` are.
* `LinearMap.exists_norm_le_mul_norm_apply`: an injective linear map `f` out of a
  finite-dimensional space satisfies `‖v‖ ≤ C * ‖f v‖` for some `C > 0`.
* `Filter.Tendsto.tendsto_of_clm_apply_of_injective`: if `A i → T` with `T` injective and
  `A i (v i) → T v₀`, then `v i → v₀`.
* `Submodule.exists_tendsto_and_sub_eq_of_isCompl_range`: a family tending to a point of `K` is
  `κ i - j (γ i)` with `κ i ∈ K` tending to the same point, where `K` and the range of `j` are
  complements.
* `LinearMap.exists_mul_norm_le_of_ker_inf_eq_bot`: a linear map whose kernel meets a submodule
  `T` only in `0` satisfies `C * ‖u‖ ≤ ‖f u‖` for some `C > 0` and every `u ∈ T`.
* `LinearMap.exists_mul_norm_le_of_forall_ker_inf_eq_bot`: one such `C` serves a finite family
  of linear maps `f i` and submodules `T i`.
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

/-- **A family of linear maps on a finite-dimensional space, applied to a family of vectors, is
continuous.** Let `L t` be linear maps out of a finite-dimensional space such that `t ↦ L t f` is
continuous at `x` for every vector `f`, and let `e` be continuous at `x`. Then `t ↦ L t (e t)` is
continuous at `x`. -/
theorem ContinuousAt.linearMap_apply {L : X → E →ₗ[𝕜] F} {e : X → E} {x : X}
    (hL : ∀ f, ContinuousAt (fun t ↦ L t f) x) (he : ContinuousAt e x) :
    ContinuousAt (fun t ↦ L t (e t)) x := by
  have hc : ContinuousAt (fun t ↦ LinearMap.toContinuousLinearMap (L t)) x :=
    continuousAt_clm_apply.2 fun f ↦ by simpa only [LinearMap.coe_toContinuousLinearMap'] using hL f
  simpa only [LinearMap.coe_toContinuousLinearMap'] using hc.clm_apply he

namespace LinearMap

/-- An injective linear map `f` out of a finite-dimensional normed space over a complete field is
bounded below: there is `C > 0` with `‖v‖ ≤ C * ‖f v‖` for every `v`. -/
theorem exists_norm_le_mul_norm_apply (f : E →ₗ[𝕜] F) (hf : Function.Injective f) :
    ∃ C > 0, ∀ v, ‖v‖ ≤ C * ‖f v‖ := by
  obtain ⟨C, hC, h⟩ := f.injective_iff_antilipschitz.mp hf
  exact ⟨C, NNReal.coe_pos.2 hC, ZeroHomClass.bound_of_antilipschitz f h⟩

/-- A linear map `f` out of a finite-dimensional normed space over a complete field whose kernel
meets a submodule `T` only in `0` is bounded below on `T`: there is `C > 0` with
`C * ‖u‖ ≤ ‖f u‖` for every `u ∈ T`. -/
theorem exists_mul_norm_le_of_ker_inf_eq_bot (f : E →ₗ[𝕜] F) {T : Submodule 𝕜 E}
    (h : ker f ⊓ T = ⊥) : ∃ C > 0, ∀ u ∈ T, C * ‖u‖ ≤ ‖f u‖ := by
  obtain ⟨K, hK, h⟩ := (f.domRestrict T).exists_norm_le_mul_norm_apply
    (injective_domRestrict_iff.2 (disjoint_iff.2 (by rwa [inf_comm])))
  exact ⟨K⁻¹, inv_pos.2 hK, fun u hu ↦ (inv_mul_le_iff₀ hK).2 (h ⟨u, hu⟩)⟩

/-- A finite family of linear maps `f i` out of a finite-dimensional normed space over a complete
field, whose kernels meet submodules `T i` only in `0`, is bounded below on them by one constant:
there is `C > 0` with `C * ‖u‖ ≤ ‖f i u‖` for every `i` and every `u ∈ T i`. -/
theorem exists_mul_norm_le_of_forall_ker_inf_eq_bot {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)] (f : ∀ i, E →ₗ[𝕜] G i)
    {T : ι → Submodule 𝕜 E} (h : ∀ i, ker (f i) ⊓ T i = ⊥) :
    ∃ C > 0, ∀ i, ∀ u ∈ T i, C * ‖u‖ ≤ ‖f i u‖ := by
  choose C hC0 hC using fun i ↦ (f i).exists_mul_norm_le_of_ker_inf_eq_bot (h i)
  obtain ⟨c, hc, hcC⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos C
  exact ⟨c, hc, fun i u hu ↦
    (mul_le_mul_of_nonneg_right (hcC i (hC0 i)) (norm_nonneg u)).trans (hC i u hu)⟩

end LinearMap

/-- **Convergence through an injective limit.** Let `A i` be continuous linear maps out of a
finite-dimensional space tending to an injective map `T` along a filter `l`. If the vectors
`A i (v i)` tend to `T v₀`, then the vectors `v i` tend to `v₀`. -/
theorem Filter.Tendsto.tendsto_of_clm_apply_of_injective {ι : Type*} {l : Filter ι}
    {A : ι → E →L[𝕜] F} {T : E →L[𝕜] F} (hA : Filter.Tendsto A l (𝓝 T))
    (hT : Function.Injective T) {v : ι → E} {v₀ : E}
    (hv : Filter.Tendsto (fun i ↦ A i (v i)) l (𝓝 (T v₀))) : Filter.Tendsto v l (𝓝 v₀) := by
  obtain ⟨C, -, hC⟩ := LinearMap.exists_norm_le_mul_norm_apply T.toLinearMap hT
  have hAv₀ : Filter.Tendsto (fun i ↦ A i v₀) l (𝓝 (T v₀)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (T, v₀)).comp
      (hA.prodMk_nhds tendsto_const_nhds)
  have h0 : Filter.Tendsto (fun i ↦ 2 * C * ‖A i (v i) - A i v₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hv.sub hAv₀)).const_mul (2 * C)
  -- Eventually `‖x‖ ≤ 2 * C * ‖A i x‖` for every `x`; apply it to `v i - v₀`.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hA.eventually_norm_le_mul_norm_apply hC).mono fun i hi ↦ ?_) h0
  simpa using hi (v i - v₀)

/-- **Splitting a convergent family along a complement.** Let `K` and the range of a linear map
`j : C → E` be complements in a finite-dimensional space `E`, and let `N i` tend to a point `N₀`
of `K` along `l`. Then `N i = κ i - j (γ i)` with `κ i ∈ K` and `κ i → N₀`. -/
theorem Submodule.exists_tendsto_and_sub_eq_of_isCompl_range {C : Type*} [AddCommGroup C]
    [Module 𝕜 C] {K : Submodule 𝕜 E} {j : C →ₗ[𝕜] E} (hK : IsCompl K (LinearMap.range j))
    {ι : Type*} {l : Filter ι} {N : ι → E} {N₀ : E} (hN₀ : N₀ ∈ K)
    (hN : Filter.Tendsto N l (𝓝 N₀)) :
    ∃ κ : ι → E, ∃ γ : ι → C, (∀ i, κ i ∈ K) ∧ Filter.Tendsto κ l (𝓝 N₀) ∧
      ∀ i, κ i - j (γ i) = N i := by
  choose γ hγ using fun i ↦ LinearMap.mem_range.1 (projection_apply_mem hK.symm (N i))
  refine ⟨fun i ↦ K.projection (LinearMap.range j) hK (N i), fun i ↦ -γ i,
    fun i ↦ projection_apply_mem hK (N i), ?_, fun i ↦ ?_⟩
  · have hc : Continuous (K.projection (LinearMap.range j) hK) :=
      LinearMap.continuous_of_finiteDimensional _
    simpa only [projection_apply_left hK ⟨N₀, hN₀⟩, Function.comp_def] using
      (hc.tendsto N₀).comp hN
  · rw [map_neg, sub_neg_eq_add, hγ, projection_add_projection_eq_self]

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

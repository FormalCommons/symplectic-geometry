/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Derivative
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.Dynamics.LambdaLemma.Derivative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.SlopeLimit

/-!
# A long passage through a box chart expands the unstable factor

Let `B` be a box chart at a nondegenerate critical point `c` of a `C²` function `f` whose Morse
index is neither `0` nor `finrank ℝ E`, and `φ` the negative gradient flow. Points are read in
`B.stable × B.unstable` through `B.addL`, and `Dₙ` is the derivative at `B.addL wₙ` of the time
map `B.q ∘ φ tₙ ∘ B.q.symm`, read as a linear map of `B.stable × B.unstable`. Take `wₙ → w₀` with
the orbit of `w₀` on the stable axis of a small box, passage times `tₙ → ∞` with the orbit of `wₙ`
in the box on `[0, tₙ]`, and linear maps `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`.

`Orientation/BoxTransit.lean` shows that the endomorphism `Aₙ : u ↦ (Dₙ (τₙ u, u)).2` of
`B.unstable` has positive determinant for large `n`. This file shows that it expands without
bound: there are constants `Cₙ → 0` with `‖u‖ ≤ Cₙ ‖Aₙ u‖` for large `n`, so `Aₙ` is eventually
injective, hence invertible, with `‖Aₙ⁻¹‖ ≤ Cₙ`, and vectors `uₙ` with `Aₙ uₙ` bounded tend
to `0`.

## Main results

* `NegGradientBoxChart.exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto`:
  the constants `Cₙ → 0`.
* `NegGradientBoxChart.tendsto_zero_of_tendsto_of_eventually_norm_le`: the bounded-image form.

The proof is the expansion step of the λ-lemma ([PalisdeMelo1982], Chapter 2, §7). After a fixed
time `N`, the graph of `τₙ` is carried onto graphs of slope at most `1`
(`NegGradientBoxChart.exists_forall_eventually_map_range_prod_eq_of_tendsto`). The derivative at
the time `tₙ` splits, at a time `s ∈ [N, N + 1]`, into the derivative at the time `s` followed by
`⌊tₙ - N⌋` unit steps (`NegGradientBoxChart.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp`).
Each unit step is the derivative of the time-one map at a point of the box, which keeps the cone
of a slope `L ≥ 1` and multiplies the unstable component of its vectors by at least `m > 1`
(`SymplecticGeometry.BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt`), so the
`⌊tₙ - N⌋` steps multiply it by at least `m ^ ⌊tₙ - N⌋`
(`ContinuousLinearMap.pow_length_mul_norm_snd_le_and_norm_fst_le_list_prod_apply`). For the
derivative at the time `s`, the maps `u ↦ (D (τ u, u)).2` along the orbit of `w₀`, for times in
`[0, N + 1]`, are invertible and continuous, so those along the orbit of `wₙ` are uniformly
invertible for large `n` (`IsCompact.exists_pos_eventually_forall_norm_le_mul_norm_apply`).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **A long passage through a box chart expands the unstable factor.** Let `c` be a
nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient flow.
Then for every small `δ > 0` the following holds. Let `wₙ → w₀` in `B.stable × B.unstable`, with
`B.addL w₀` in the target of `q` and the orbit `φ u (B.read w₀)`, `u ≥ 0`, in the source of `q`
with readings in the open box of radius `δ` and on its stable axis; let `tₙ → ∞`, and, for large
`n`, let the orbit `φ u (B.read wₙ)`, `u ∈ [0, tₙ]`, stay in the source of `q` with readings in
that open box. Let `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`, and `Dₙ` the derivative at
`B.addL wₙ` of the time map `q ∘ φ tₙ ∘ q.symm`, read in `B.stable × B.unstable`. Then there are
constants `Cₙ → 0` such that, for large `n`, `‖u‖ ≤ Cₙ ‖(Dₙ (τₙ u, u)).2‖` for every
`u : B.unstable`. -/
theorem exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u : B.unstable,
        ‖u‖ ≤ C n * ‖((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp
            B.addL) (τ n u, u)).2‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The slopes stay at most `1` after a fixed time, and the time maps read in the box have the
  -- box estimates with a slope bound `L ≥ 1` and an expansion rate `m > 1`.
  have hslope := B.exists_forall_eventually_map_range_prod_eq_of_tendsto hc hind hind' 1 one_pos
    (B.eventually_forall_mapsConeGraphs hc hind one_pos)
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨k, m, ε, L, T, -, h1L, -, -, hev⟩ := hfwd 1 1 one_pos one_pos
  filter_upwards [hslope, hsum, hev] with δ hδS hδΦ hslab w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  -- The derivative of the time-`s` map at the reading `x`, read in the box chart.
  set G : ℝ × (B.stable × B.unstable) → B.stable × B.unstable →L[ℝ] B.stable × B.unstable :=
    fun p ↦ ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf p.1 ∘ B.q.symm) (B.addL p.2))).comp B.addL
  obtain ⟨N₀, hN₀⟩ := hδS w w₀ t τ τ₀ hw hτ hw₀q hw₀ hwn
  set T₀ : ℝ := max N₀ 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  -- Along the orbit of `w₀`, the graph of `τ₀` is carried onto graphs for all times.
  obtain ⟨N', hN'⟩ := hδS (fun _ ↦ w₀) w₀ (fun n ↦ n) (fun _ ↦ τ₀) τ₀ tendsto_const_nhds
    tendsto_const_nhds hw₀q hw₀
    (Eventually.of_forall fun _ u hu ↦ ⟨(hw₀ u hu.1).1, (hw₀ u hu.1).2.1⟩)
  obtain ⟨n₀, hn₀, hn₀T⟩ := (hN'.and (eventually_ge_atTop ⌈T₀ + 1⌉₊)).exists
  -- So the maps `u ↦ (G (s, w₀) (τ₀ u, u)).2`, `s ∈ [0, T₀ + 1]`, are invertible, and nearby ones
  -- are uniformly invertible.
  set A : ((B.stable × B.unstable) × (B.unstable →L[ℝ] B.stable)) × ℝ →
      B.unstable →L[ℝ] B.unstable :=
    fun z ↦ ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L G (z.2, z.1.1) ∘L
      z.1.2.prod (.id ℝ B.unstable)
  have hAcont (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T₀ + 1)) : ContinuousAt A ((w₀, τ₀), s) := by
    have h := B.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL hw₀q
      (hw₀ s hs.1).1
    have hp : Continuous fun z : ((B.stable × B.unstable) × (B.unstable →L[ℝ] B.stable)) × ℝ ↦
        z.1.2.prod (.id ℝ B.unstable) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_const)
    have hG' : ContinuousAt
        (fun z : ((B.stable × B.unstable) × (B.unstable →L[ℝ] B.stable)) × ℝ ↦ G (z.2, z.1.1))
        ((w₀, τ₀), s) :=
      ContinuousAt.comp (g := G) (x := ((w₀, τ₀), s)) h (by fun_prop)
    exact continuousAt_const.clm_comp (hG'.clm_comp hp.continuousAt)
  have hAinv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T₀ + 1)) : (A ((w₀, τ₀), s)).IsInvertible := by
    obtain ⟨σ, hσ, -⟩ := hn₀ s ⟨hs.1, hs.2.trans ((Nat.le_ceil _).trans (by exact_mod_cast hn₀T))⟩
    exact (ContinuousLinearMap.map_range_prod_eq_range_prod_iff.1 hσ).1
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    isCompact_Icc.exists_pos_eventually_forall_norm_le_mul_norm_apply hAcont hAinv
  have hCn := (hw.prodMk_nhds hτ).eventually hC₀
  have hm1 : (1 : ℝ) < m := hslab.one_lt_θ
  refine ⟨fun n ↦ C₀ * ((m : ℝ) ^ ⌊t n - T₀⌋₊)⁻¹, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_atTop_of_one_lt hm1).comp (tendsto_nat_floor_atTop.comp
        (tendsto_atTop_add_const_right _ (-T₀) ht))).inv_tendsto_atTop
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  filter_upwards [hN₀, hwn, hwq, hCn, ht.eventually_ge_atTop T₀] with n hN₀ hwn hxq hC htn u
  -- Split `t n = s + j` with `s ∈ [T₀, T₀ + 1]` and `j` unit steps.
  set j := ⌊t n - T₀⌋₊
  set s := t n - j
  have hj : (j : ℝ) ≤ t n - T₀ := Nat.floor_le (by linarith)
  have hj' : t n - T₀ < j + 1 := Nat.lt_floor_add_one _
  have hsT₀ : T₀ ≤ s := by linarith
  have hs0 : 0 ≤ s := hT₀.trans hsT₀
  obtain ⟨τ₁, hτ₁, hτ₁1⟩ := hN₀ s ⟨hs0, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  obtain ⟨l, hl, hlD, hD⟩ := B.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp hxq
    (hδΦ 1 ⟨by norm_num, le_rfl⟩) hwn j s hs0 (by simp [s])
  rw [show s + j = t n by simp [s]] at hD hlD
  -- Each unit step keeps the cone of slope `L` and expands the unstable component by `m`.
  have hstep : ∀ D ∈ l, ∀ v : B.stable × B.unstable, ‖v.1‖ ≤ L * ‖v.2‖ →
      m * ‖v.2‖ ≤ ‖(D v).2‖ ∧ ‖(D v).1‖ ≤ L * ‖(D v).2‖ := fun D hD' v hv ↦ by
    obtain ⟨u, hu, h⟩ := hlD D hD'
    exact hslab.slabBoxEstimates.toBoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt
      (hwn u ⟨hs0.trans hu.1, hu.2⟩).2 h hslab.add_mul_le hslab.mul_add_le hv
  -- At the time `s`, the image of `(τ n u, u)` lies on the graph of `τ₁`, of slope at most `1`.
  set v := G (s, w n) (τ n u, u)
  have hv1 : v.1 = τ₁ v.2 :=
    ((ContinuousLinearMap.map_range_prod_eq_range_prod_iff.1 hτ₁).2 u).symm
  have hvc : ‖v.1‖ ≤ L * ‖v.2‖ := by
    rw [hv1]
    refine (τ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast (hτ₁1 ((le_max_left _ _).trans hsT₀)).trans h1L
  obtain ⟨hexp, -⟩ :=
    ContinuousLinearMap.pow_length_mul_norm_snd_le_and_norm_fst_le_list_prod_apply hstep hvc
  rw [hl] at hexp
  have hu : ‖u‖ ≤ C₀ * ‖v.2‖ := hC s ⟨hs0, by linarith⟩ u
  have hmj : (0 : ℝ) < (m : ℝ) ^ j := pow_pos (zero_lt_one.trans hm1) _
  have hGt : G (t n, w n) (τ n u, u) = l.prod v := by
    simp only [G, v] at hD ⊢
    rw [hD, ContinuousLinearMap.comp_apply]
  calc ‖u‖ ≤ C₀ * ‖v.2‖ := hu
    _ ≤ C₀ * (((m : ℝ) ^ j)⁻¹ * ‖(l.prod v).2‖) := by
      gcongr
      rw [le_inv_mul_iff₀ hmj]
      exact hexp
    _ = C₀ * ((m : ℝ) ^ j)⁻¹ * ‖(G (t n, w n) (τ n u, u)).2‖ := by rw [hGt]; ring

/-- **Vectors with bounded image under a long passage through a box chart tend to `0`.** In the
setting of `exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto`, if vectors
`uₙ : B.unstable` have `‖(Dₙ (τₙ uₙ, uₙ)).2‖ ≤ R` for large `n`, then `uₙ → 0`. -/
theorem tendsto_zero_of_tendsto_of_eventually_norm_le
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∀ (u : ℕ → B.unstable) (R : ℝ), (∀ᶠ n in atTop,
        ‖((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp
            B.addL) (τ n (u n), u n)).2‖ ≤ R) →
      Tendsto u atTop (𝓝 0) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  filter_upwards [B.exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto hc hind
    hind'] with δ hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn u R hR
  obtain ⟨C, hC0, hC⟩ := hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  refine squeeze_zero_norm' ?_ (by simpa using hC0.abs.mul_const |R|)
  filter_upwards [hC, hR] with n hC hR
  calc ‖u n‖ ≤ C n * _ := hC (u n)
    _ ≤ |C n| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |C n| * |R| := mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) (abs_nonneg _)

end NegGradientBoxChart

end SymplecticGeometry

end

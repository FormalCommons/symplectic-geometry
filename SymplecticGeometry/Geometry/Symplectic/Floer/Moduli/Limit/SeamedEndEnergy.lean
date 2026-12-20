/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.TwistedRectangle
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopIntegral
import SymplecticGeometry.Analysis.ODE.QuadraticBlowUp
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FixedPointPrimitive
import SymplecticGeometry.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Symplectic.Manifold.Energy

/-!
# Finite area at the ends of a seamed pseudoholomorphic half-cylinder

Let `ω` be a symplectic form on `M` and `ψ : M → M` a `C²` map with a fixed point `p` near which
`ψ^* ω = ω`. Let `J_t`, `t ∈ [0, 1]`, be almost complex structures tamed by `ω` near `p`, and let
`v : ℝ × ℝ → M` be a `C²` map which, for `s ≥ s₀`, solves `∂ₛ v + J_t(v) ∂ₜ v = 0` on
`{s} × [0, 1]`, satisfies the seam condition `v (s, 1) = ψ (v (s, 0))`, and whose paths
`t ↦ v (s, t)` converge to `p` uniformly in `t ∈ [0, 1]` as `s → ∞`. Then the area density
`ω(∂ₛ v, ∂ₜ v)` is integrable on the half-strip `[s₀, ∞) × [0, 1]`
(`TauCeti.SmoothTwoForm.IsSymplectic.integrableOn_eval₂_mfderiv_Ici_prod_Icc`).

The same holds at the negative end, on `(-∞, s₀] × [0, 1]`, for a map that converges to `p` as
`s → -∞` and satisfies the seam condition in the form `v (s, 0) = ψ (v (s, 1))`
(`TauCeti.SmoothTwoForm.IsSymplectic.integrableOn_eval₂_mfderiv_Iic_prod_Icc`). The reflection
`(s, t) ↦ (-s, 1 - t)` of the strip is holomorphic, so it takes such a map to one of the first
kind, for the structures `J_{1 - t}`, and it preserves the area density and the measure.

This is the form a Floer half-cylinder takes after it is untwisted by the Hamiltonian flow (Tau
Ceti's `Floer/Untwisting/`): `ψ` is then the inverse `φ_{1,0}` of the time-one map `φ_{0,1}` of
the flow (`TauCeti.SmoothTwoForm.forall_timeDependentFlowOf_add_one_eq_iff`), `p` the starting
point of the limit orbit, and the area density of `v` the Floer energy density of the original
map (`TauCeti.SmoothTwoForm.IsSymplectic.floerEnergyDensity_timeDependentFlowOf`).

**The proof.** Near `p`, `ω = dα` for a one-form `α`, and `ψ^* α - α = df` for a function `f`
(`TauCeti.exists_mextDeriv_eq_and_mextDeriv_ofFunction_eq_mpullback_sub`). Fix a compact ball `B`
of chart coordinates at `p` on which all of this holds, and `s₁ ≥ s₀` beyond which the loops of `v`
lie over `B`. The integral `F b` of the density over `[s₁, b] × [0, 1]` is then, by Stokes'
formula for a rectangle with twisted top edge (`TauCeti.rectangleIntegral_eq_of_apply_one_eq`),
the line integral of `α` along `v (b, ·)` plus a term bounded independently of `b`. The line
integral is at most `C √(F' b)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_abs_pathIntegral_le_mul_sqrt_integral_eval₂`),
where `F' b = ∫₀¹ ω(∂ₛ v, ∂ₜ v)(b, t) dt` by the fundamental theorem of calculus. An inequality
`F ≤ A + C √F'` forces `F ≤ A` (`SymplecticGeometry.le_of_le_add_mul_sqrt_deriv`), and since the
density is nonnegative by taming, it is integrable on `[s₁, ∞) × [0, 1]`
(`MeasureTheory.integrableOn_Ici_prod_of_setIntegral_Icc_prod_le`). The rest of the half-strip is
compact.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.2 (the energy identity for tame almost complex structures)
-/

public section

open Set Filter MeasureTheory Bundle Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The area density at the positive end of a seamed pseudoholomorphic half-cylinder converging
to a fixed point is integrable.** Let `ω` be a symplectic form on a finite-dimensional
boundaryless manifold, and `ψ` a `C²` map with `ψ p = p` and `ψ^* ω = ω` near `p`. Let `J_t`, for
`t ∈ [0, 1]`, be almost complex structures tamed by `ω` at the points whose chart coordinate at `p`
lies in a neighbourhood `K` of that of `p`, and continuous on `[0, 1] × K` in that chart. Let
`v : ℝ × ℝ → M` be `C²`, and for `s ≥ s₀` let `v (s, 1) = ψ (v (s, 0))` and let `dv (s, t)` be
complex linear for `J_t` for `t ∈ [0, 1]`; let `v (s, t) → p` as `s → ∞`, uniformly in
`t ∈ [0, 1]`. Then `ω(∂ₛ v, ∂ₜ v)` is integrable on `[s₀, ∞) × [0, 1]`. -/
theorem integrableOn_eval₂_mfderiv_Ici_prod_Icc (hω : ω.IsSymplectic) {p : M} {ψ : M → M}
    (hψ : ContMDiff I I 2 ψ) (hψp : ψ p = p)
    (hψω : ∀ᶠ y in 𝓝 p, mpullback I I ψ ω.val y = ω.val y)
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set E}
    (hK : K ∈ 𝓝 (extChartAt I p p))
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I p J) (Icc 0 1 ×ˢ K))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      (hω.isNondegenerate.symplecticFormAt ((extChartAt I p).symm y)).Tames
        (J t ((extChartAt I p).symm y)))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v) {s₀ : ℝ}
    (hvψ : ∀ s ∈ Ici s₀, v (s, 1) = ψ (v (s, 0)))
    (hvJ : ∀ s ∈ Ici s₀, ∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J t (v (s, t)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t)).toLinearMap)
    (hvp : ∀ W ∈ 𝓝 p, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ W) :
    IntegrableOn (fun z ↦ SmoothBundleForm.eval₂ ω (v z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineImag)) (Ici s₀ ×ˢ Icc 0 1) := by
  set e := extChartAt I p
  set g : ℝ × ℝ → ℝ := fun z ↦ SmoothBundleForm.eval₂ ω (v z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineImag)
  have hv1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v := hv.of_le one_le_two
  have hg : Continuous g := ω.continuous_eval₂_mfderiv hv1
  -- Near `p`, `ω = dα` and `ψ^* α - α = df`.
  obtain ⟨U, hU, α, hα, f, hf, hdα, hdf⟩ :=
    exists_mextDeriv_eq_and_mextDeriv_ofFunction_eq_mpullback_sub (r := 1) le_rfl
      (ω.isSmoothForm.of_le (by simp))
      (Eventually.of_forall
        ((SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).1 hω.isClosed))
      (hψ.of_le (by norm_num)) hψp hψω
  -- A compact ball `B` of chart coordinates around `e p`, inside `K`, the chart target and the
  -- preimage of `U`.
  have hW : K ∩ e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    inter_mem (inter_mem hK (extChartAt_target_mem_nhds p))
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  set B := Metric.closedBall (e p) (ε / 2)
  have hBW : B ⊆ K ∩ e.target ∩ e.symm ⁻¹' U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBK : B ⊆ K := fun y hy ↦ (hBW hy).1.1
  have hBt : B ⊆ e.target := fun y hy ↦ (hBW hy).1.2
  have hJB : ContinuousOn (Floer.almostComplexInChartAt I p J) (Icc 0 1 ×ˢ B) :=
    hJ.mono (prod_mono subset_rfl hBK)
  have hJtB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B,
      (hω.isNondegenerate.symplecticFormAt (e.symm y)).Tames (J t (e.symm y)) :=
    fun t ht y hy ↦ hJt t ht y (hBK hy)
  have hαB : ContinuousOn (α.inChartAt p) B := (hα.continuousOn_inChartAt p).mono hBt
  -- The bound of the line integrals of `α` along the loops over `B`.
  obtain ⟨C, -, hloop⟩ :=
    hω.isNondegenerate.exists_forall_abs_pathIntegral_le_mul_sqrt_integral_eval₂ p hBc hBt hJB
      hJtB hαB
  -- Taming makes the energy form nonnegative over `B`.
  obtain ⟨_, _, hpos⟩ :=
    hω.isNondegenerate.exists_forall_abs_apply_le_mul_sqrt_eval₂ p isCompact_Icc hBc hBt hJB hJtB
      hαB
  -- `f` is bounded over `B`.
  obtain ⟨D, hD⟩ := hBc.exists_bound_of_continuousOn
    (hf.continuous.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hBt))
  -- Beyond some `s₁ ≥ s₀`, the loops of `v` lie over `B`.
  have hnear : e.source ∩ e ⁻¹' B ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε)))
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (hvp _ hnear)
  set s₁ := max s₀ s₂
  have hvB : ∀ s ∈ Ici s₁, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ e.source ∧ e (v (s, t)) ∈ B :=
    fun s hs t ht ↦ hs₂ s (le_of_max_le_right hs) t ht
  have hs₀ : ∀ s ∈ Ici s₁, s ∈ Ici s₀ := fun s hs ↦ le_of_max_le_left hs
  have hvU : ∀ s ∈ Ici s₁, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ U := fun s hs t ht ↦ by
    have h := (hBW (hvB s hs t ht).2).2
    rwa [mem_preimage, e.left_inv (hvB s hs t ht).1] at h
  have hfB : ∀ s ∈ Ici s₁, |f (v (s, 0))| ≤ D := fun s hs ↦ by
    have h0 := hvB s hs 0 ⟨le_rfl, zero_le_one⟩
    have h := hD _ h0.2
    rwa [Function.comp_apply, e.left_inv h0.1, Real.norm_eq_abs] at h
  -- On `[s₁, ∞) × [0, 1]` the density is nonnegative, since `∂ₜ v = J_t ∂ₛ v` there.
  have hg0 : ∀ z ∈ Ici s₁ ×ˢ Icc (0 : ℝ) 1, 0 ≤ g z := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have h := (hpos t ht _ (hvB s hs t ht).1 (hvB s hs t ht).2
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) stdComplexLineReal)).1
    simp only [g]
    have hJv : mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) stdComplexLineImag =
        J t (v (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t) stdComplexLineReal) :=
      (hvJ s (hs₀ s hs) t ht).apply_stdComplexLineImag
    rw [hJv]
    exact h
  -- `F b`, the integral of the density over `[s₁, b] × [0, 1]`, has the derivative `h b`.
  set h : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, g (s, t)
  have hh : Continuous h :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ g (s, t)) hg 0 1
  set F : ℝ → ℝ := fun b ↦ rectangleIntegral ω.val v (s₁, 0) (b, 1)
  have hFh : ∀ b, F b = ∫ s in s₁..b, h s := fun b ↦ by
    simp only [F, h, g, rectangleIntegral_eq, SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq,
      stdComplexLineImag_eq]
  have hFd : ∀ b, HasDerivAt F (h b) b := fun b ↦
    (hh.integral_hasStrictDerivAt s₁ b).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall hFh)
  -- By the twisted Stokes formula, `F b` is the line integral of `α` along `v (b, ·)` plus a
  -- bounded term.
  set P : ℝ → ℝ := fun b ↦ pathIntegral α (fun t ↦ v (b, t)) 0 1
  have hFP : ∀ b ∈ Ici s₁, F b = P b - P s₁ - (f (v (b, 0)) - f (v (s₁, 0))) := fun b hb ↦
    rectangleIntegral_eq_of_apply_one_eq hα (hψ.mdifferentiable two_ne_zero) hf hdα hdf hv
      (fun s hs ↦ hvψ s (hs₀ s (by rw [uIcc_of_le hb] at hs; exact hs.1)))
      (fun s hs t ht ↦ hvU s (by rw [uIcc_of_le hb] at hs; exact hs.1) t ht)
  have hPb : ∀ b ∈ Ici s₁, |P b| ≤ C * √(h b) := fun b hb ↦
    hloop hv1 (hvB b hb) (hvJ b (hs₀ b hb))
  -- Hence `F ≤ A + C √F'`, which forces `F ≤ A`.
  have hFle : ∀ b ∈ Ici s₁, F b ≤ |P s₁| + 2 * D := by
    refine SymplecticGeometry.le_of_le_add_mul_sqrt_deriv (K := C) (f' := h)
      (fun b _ ↦ (hFd b).continuousAt.continuousWithinAt) (fun b _ ↦ hFd b) fun b hb ↦ ?_
    have hb' : b ∈ Ici s₁ := le_of_lt hb
    rw [hFP b hb']
    linarith [le_abs_self (P b), neg_abs_le (P s₁), hPb b hb', abs_le.1 (hfB b hb'),
      abs_le.1 (hfB s₁ (le_refl s₁))]
  -- A nonnegative density with bounded truncated integrals is integrable.
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hint₁ : IntegrableOn g (Ici s₁ ×ˢ Icc 0 1) := by
    refine integrableOn_Ici_prod_of_setIntegral_Icc_prod_le (C := |P s₁| + 2 * D)
      measurableSet_Icc hg0
      (fun b ↦ hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      fun b hb ↦ ?_
    have hset : ∫ z in Icc s₁ b ×ˢ Icc 0 1, g z = rectangleIntegral ω.val v (s₁, 0) (b, 1) := by
      rw [Icc_prod_Icc,
        ← hω₀.setIntegral_eq_rectangleIntegral hv1 (Prod.mk_le_mk.2 ⟨hb, zero_le_one⟩)]
      refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
      simp only [g, SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
    exact hset.trans_le (hFle b hb)
  -- The rest of the half-strip, `[s₀, s₁] × [0, 1]`, is compact.
  have hint₀ : IntegrableOn g (Icc s₀ s₁ ×ˢ Icc 0 1) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine (hint₀.union hint₁).mono_set ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases le_total s s₁ with hs₁ | hs₁
  · exact Or.inl ⟨⟨hs, hs₁⟩, ht⟩
  · exact Or.inr ⟨hs₁, ht⟩

/-- **The area density at the negative end of a seamed pseudoholomorphic half-cylinder converging
to a fixed point is integrable.** Let `ω` be a symplectic form on a finite-dimensional
boundaryless manifold, and `ψ` a `C²` map with `ψ p = p` and `ψ^* ω = ω` near `p`. Let `J_t`, for
`t ∈ [0, 1]`, be almost complex structures tamed by `ω` at the points whose chart coordinate at `p`
lies in a neighbourhood `K` of that of `p`, and continuous on `[0, 1] × K` in that chart. Let
`v : ℝ × ℝ → M` be `C²`, and for `s ≤ s₀` let `v (s, 0) = ψ (v (s, 1))` and let `dv (s, t)` be
complex linear for `J_t` for `t ∈ [0, 1]`; let `v (s, t) → p` as `s → -∞`, uniformly in
`t ∈ [0, 1]`. Then `ω(∂ₛ v, ∂ₜ v)` is integrable on `(-∞, s₀] × [0, 1]`.

The seam goes from the top edge to the bottom one here, the reverse of
`integrableOn_eval₂_mfderiv_Ici_prod_Icc`, since the reflection `(s, t) ↦ (-s, 1 - t)`, which
reduces this statement to that one, exchanges the two edges. -/
theorem integrableOn_eval₂_mfderiv_Iic_prod_Icc (hω : ω.IsSymplectic) {p : M} {ψ : M → M}
    (hψ : ContMDiff I I 2 ψ) (hψp : ψ p = p)
    (hψω : ∀ᶠ y in 𝓝 p, mpullback I I ψ ω.val y = ω.val y)
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set E}
    (hK : K ∈ 𝓝 (extChartAt I p p))
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I p J) (Icc 0 1 ×ˢ K))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      (hω.isNondegenerate.symplecticFormAt ((extChartAt I p).symm y)).Tames
        (J t ((extChartAt I p).symm y)))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v) {s₀ : ℝ}
    (hvψ : ∀ s ∈ Iic s₀, v (s, 0) = ψ (v (s, 1)))
    (hvJ : ∀ s ∈ Iic s₀, ∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J t (v (s, t)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (s, t)).toLinearMap)
    (hvp : ∀ W ∈ 𝓝 p, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ W) :
    IntegrableOn (fun z ↦ SmoothBundleForm.eval₂ ω (v z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z stdComplexLineImag)) (Iic s₀ ×ˢ Icc 0 1) := by
  -- The reflected map `w (s, t) = v (-s, 1 - t)`, written as `v (-z + c)`.
  set c : ℝ × ℝ := (0, 1)
  set w : ℝ × ℝ → M := fun z ↦ v (-z + c)
  have hR : ∀ s t : ℝ, -(s, t) + c = (-s, 1 - t) := fun s t ↦ by simp [c, neg_add_eq_sub]
  have hRs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w := hv.comp (contDiff_neg.add contDiff_const).contMDiff
  have hdw : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z = -mfderiv 𝓘(ℝ, ℝ × ℝ) I v (-z + c) := fun z ↦
    (mfderiv_comp_neg (fun x ↦ v (x + c)) z).trans
      (congrArg Neg.neg (mfderiv_comp_add_right v (-z) c))
  -- `w` satisfies the hypotheses of the positive end, for the structures `J_{1 - t}`.
  have hJ' : ContinuousOn (Floer.almostComplexInChartAt I p fun t ↦ J (1 - t)) (Icc 0 1 ×ˢ K) :=
    (hJ.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      fun z (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ ⟨hRs _ hz.1, hz.2⟩).congr
      fun z _ ↦ Floer.almostComplexInChartAt_comp _ z
  have hwψ : ∀ s ∈ Ici (-s₀), w (s, 1) = ψ (w (s, 0)) := fun s hs ↦ by
    simp only [w, hR, sub_zero, sub_self]
    exact hvψ (-s) (neg_le.1 (mem_Ici.1 hs))
  have hwJ : ∀ s ∈ Ici (-s₀), ∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (1 - t) (w (s, t)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t)).toLinearMap := fun s hs t ht ↦ by
    have h := (hvJ (-s) (neg_le.1 (mem_Ici.1 hs)) _ (hRs t ht)).neg
    rw [← hR] at h
    rw [hdw, ContinuousLinearMap.toLinearMap_neg]
    exact h
  have hwp : ∀ W ∈ 𝓝 p, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, w (s, t) ∈ W := fun W hW ↦
    (tendsto_neg_atTop_atBot.eventually (hvp W hW)).mono fun s hs t ht ↦ by
      simpa only [w, hR] using hs _ (hRs t ht)
  have hint := hω.integrableOn_eval₂_mfderiv_Ici_prod_Icc hψ hψp hψω hK hJ'
    (fun t ht ↦ hJt _ (hRs t ht)) hw hwψ hwJ hwp
  -- The reflection `z ↦ c - z` preserves the measure and takes the one half-strip to the other.
  have hpre : (fun z ↦ c - z) ⁻¹' (Iic s₀ ×ˢ Icc 0 1) = Ici (-s₀) ×ˢ Icc 0 1 := by
    ext ⟨s, t⟩
    simp only [mem_preimage, mem_prod, c, Prod.mk_sub_mk, mem_Iic, mem_Ici, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hRm : MeasurePreserving (fun z : ℝ × ℝ ↦ c - z) volume volume := by
    convert (Measure.measurePreserving_sub_left volume (0 : ℝ)).prod
      (Measure.measurePreserving_sub_left volume (1 : ℝ)) using 1
    ext z <;> simp [c]
  refine (hRm.integrableOn_comp_preimage (Homeomorph.subLeft c).measurableEmbedding).1 ?_
  rw [hpre]
  refine hint.congr_fun (fun z _ ↦ ?_) (measurableSet_Ici.prod measurableSet_Icc)
  rw [Function.comp_apply, ← neg_add_eq_sub z c]
  have hdwe : ∀ e, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z e = -mfderiv 𝓘(ℝ, ℝ × ℝ) I v (-z + c) e := fun e ↦
    -- `(-A) e = -(A e)` holds by definition of the negation of continuous linear maps.
    DFunLike.congr_fun (hdw z) e
  exact (congrArg₂ (SmoothBundleForm.eval₂ ω (w z)) (hdwe _) (hdwe _)).trans
    (by rw [SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg])

end TauCeti.SmoothTwoForm.IsSymplectic

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Bounds on the far part of a finite-energy Floer end

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `H` a Hamiltonian and
`J_t` almost complex structures, both `1`-periodic in `t`, under the hypotheses of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`: sizes in `M`
are measured through a `C¹` injective map `e : M → F` with injective differential, such as a
Whitney embedding, with respect to which the structures are uniformly tame. Let `u` be a
finite-energy solution of the Floer equation for `K = H_t dt` on a half-cylinder.

**Sign.** Unlike the rest of this part (see `design/floer-trajectories.md`), the statements of
this file use Tau Ceti's sign: `H` and its field `X_{H_t}` satisfy `ι(X_{H_t}) ω = dH_t`, so the
Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` below is the plan's equation for the
Hamiltonian `-H`.

* **The energy density at the negative end.** Tau Ceti bounds the Floer energy density of `u` on
  `[b, ∞) × ℝ` for a half-cylinder `(a, ∞) × ℝ` and `b > a`. The same holds on `(-∞, b] × ℝ` for a
  half-cylinder `(-∞, a) × ℝ` and `b < a`
  (`SymplecticGeometry.Floer.exists_forall_floerEnergyDensity_le_of_floer_Iio`), through the
  reflection `v(s, t) = u(-s, -t)`, which is a finite-energy Floer half-cylinder `(-a, ∞) × ℝ` for
  the reflected data `-H_{-t}` and `J_{-t}`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.halfCylinder_comp_neg`) and has the reflected energy
  density (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_neg`).
* **The derivative in a chart.** If `u (s, t)` tends to a point `p` as `s` runs to an end and `t`
  tends to `t₀`, then for `t` close to `t₀` and `s` far out, `u (s, t)` lies in the source of the
  chart `extChartAt I p`, and the derivative of `u` read in this chart is bounded
  (in the namespace `SymplecticGeometry.Floer`,
  `exists_pos_eventually_norm_fderiv_extChartAt_comp_le`, along any filter on `s`;
  `exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atTop` at the positive
  end and
  `exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atBot` at the negative one).
  The points `u (s, t)` then stay in a compact ball of the chart, where
  Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_le`
  turns a bound on the energy density into a bound on the derivative in the chart; it applies to
  the translates `w ↦ u (w + (s, 0))` at the points `(0, t)`, since the data do not depend on `s`.
  When the loops of `u` converge to a `1`-periodic orbit `x`, the point `p` is `x t₀`.

The bound in the chart, rather than through `e`, is what the `C¹` convergence in local charts of the
loops of `u` to their limit orbit starts from.

The proof of the bound at the negative end adapts that of Tau Ceti's theorem
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, which reads the reflected data in the charts of `M` in the
same way. The bound in a chart follows the steps of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_comp_le_of_floer`, which bounds
the derivative through `e` instead.

The citation of Lecture 1 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points)
-/

public section

open Filter Function Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {e : M → F}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a : ℝ}

/-- **A bounded energy density bounds the derivative in a chart, near a limit point.** Let `J_t`
be tamed by the nondegenerate two-form `ω` on the source of the chart `extChartAt I p`, and let
`J_t` and the Hamiltonian vector fields `X_{H_t}` (with Tau Ceti's sign, `ι(X_{H_t}) ω = dH_t`),
read in this chart, be continuous on its target. Let `u` solve the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` at the points of a set `U` of the domain which
contains every `(s, t)` for `s` eventually along a filter `l`, with Floer energy density at most
`A` there. If `u (s, t)` tends to `p` as `s` tends along `l` and `t` tends to `t₀`, then there are
`r > 0` and `B` such that, for `s` eventually along `l` and every `t ∈ [t₀ - r, t₀ + r]`, the point
`u (s, t)` lies in the source of `extChartAt I p` and `‖d(extChartAt I p ∘ u)(s, t)‖ ≤ B`. -/
theorem exists_pos_eventually_norm_fderiv_extChartAt_comp_le (hω : ω.IsNondegenerate) {p : M}
    {U : Set (ℝ × ℝ)} {l : Filter ℝ} {t₀ A : ℝ}
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I p fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I p).target))
    (hX : ContinuousOn (ω.hamiltonianVectorFieldInChartAt p fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I p).target))
    (hJt : ∀ t, ∀ x ∈ (extChartAt I p).source, (hω.symplecticFormAt x).Tames (J t x))
    (hU : ∀ᶠ s in l, ∀ t, (s, t) ∈ U)
    (hu : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hρ : ∀ z ∈ U, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ A)
    (hlim : Tendsto u (l ×ˢ 𝓝 t₀) (𝓝 p)) :
    ∃ r > 0, ∃ B, ∀ᶠ s in l, ∀ t ∈ Icc (t₀ - r) (t₀ + r),
      u (s, t) ∈ (extChartAt I p).source ∧ ‖fderiv ℝ (extChartAt I p ∘ u) (s, t)‖ ≤ B := by
  -- A compact ball `K` around `p` in the chart, and the points of `M` that it covers.
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, Metric.closedBall (extChartAt I p p) ε ⊆ (extChartAt I p).target :=
    Metric.nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds p)
  have hV : (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.closedBall (extChartAt I p p) ε ∈
      𝓝 p := inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε))
  -- Far out along `l` and for `t` close to `t₀`, the points `u (s, t)` lie over `K`.
  obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ := mem_prod_iff.1 (hlim hV)
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 hS₂
  have hIcc : Icc (t₀ - r' / 2) (t₀ + r' / 2) ⊆ S₂ := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  -- The bound on the derivative in the chart over the compact window `{0} × [t₀ - r, t₀ + r]`.
  obtain ⟨L, hL⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_le (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) p
    (D := {0} ×ˢ Icc (t₀ - r' / 2) (t₀ + r' / 2)) (isCompact_singleton.prod isCompact_Icc)
    (isCompact_closedBall _ _) hεK (hJ.mono (prod_mono (subset_univ _) hεK))
    (SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero ω p (n := 0)).continuousOn
    (hX.mono (prod_mono (subset_univ _) hεK))
    (fun z _ y hy ↦ hJt _ _ ((extChartAt I p).map_target (hεK hy))) A
  refine ⟨r' / 2, half_pos hr', L, ?_⟩
  filter_upwards [hU, hS₁] with s hsU hs t ht
  have hst := hsub (mk_mem_prod hs (hIcc ht))
  refine ⟨hst.1, ?_⟩
  -- The translate `w ↦ u (w + (s, 0))` at `(0, t)` is `u` at `(s, t)`.
  have hzc : ((0 : ℝ), t) + (s, 0) = (s, t) := by simp
  have hwU : ((0 : ℝ), t) + (s, 0) ∈ U := hzc ▸ hsU t
  have hfl' := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right (z := ((0 : ℝ), t))
    (c := (s, 0)) rfl (by simp) (hfl _ hwU)
  have h2 : (((0 : ℝ), t) + (s, 0)).2 = t := by simp
  rw [h2] at hfl'
  rw [← hzc, ← fderiv_comp_add_right]
  refine hL (u := fun w ↦ u (w + (s, 0))) (mk_mem_prod rfl ht) (hzc ▸ hst.1) (hzc ▸ hst.2)
    ((hu _ hwU).comp ((0 : ℝ), t)
      (differentiableAt_id.add_const (s, (0 : ℝ))).mdifferentiableAt) hfl' ?_
  rw [ω.floerEnergyDensity_cylindrical_comp_add_right]
  exact hρ _ hwU

/-- **The derivative in a chart is bounded far out on a positive Floer end.** Under the hypotheses
of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`, let `u`
be a finite-energy Floer half-cylinder `(a, ∞) × ℝ`, and let `u (s, t)` tend to `p` as `s → ∞` and
`t → t₀`, as it does for `p = x t₀` when the loops of `u` converge to a `1`-periodic orbit `x`.
Then there are `r > 0`, `S` and `B` such that for all `s ≥ S` and `t ∈ [t₀ - r, t₀ + r]` the point
`u (s, t)` lies in the source of `extChartAt I p` and `‖d(extChartAt I p ∘ u)(s, t)‖ ≤ B`. Here `H`
has Tau Ceti's sign, `ι(X_{H_t}) ω = dH_t`. -/
theorem exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atTop
    [CompactSpace M]
    (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {p : M} {t₀ : ℝ} (hlim : Tendsto u (atTop ×ˢ 𝓝 t₀) (𝓝 p)) :
    ∃ r > 0, ∃ S B, ∀ s, S ≤ s → ∀ t ∈ Icc (t₀ - r) (t₀ + r),
      u (s, t) ∈ (extChartAt I p).source ∧ ‖fderiv ℝ (extChartAt I p ∘ u) (s, t)‖ ≤ B := by
  obtain ⟨A, hA⟩ := hω.exists_forall_floerEnergyDensity_le_of_floer hH hHper hJ hX he he_inj hde
    hc hJc hu hper hfl hE (lt_add_one a)
  have hsub : Ici (a + 1) ×ˢ (univ : Set ℝ) ⊆ Ioi a ×ˢ univ :=
    prod_mono (Ici_subset_Ioi.2 (lt_add_one a)) subset_rfl
  obtain ⟨r, hr, B, h⟩ := exists_pos_eventually_norm_fderiv_extChartAt_comp_le hω
    (U := Ici (a + 1) ×ˢ univ) (hJ p).continuousOn (hX p).continuousOn
    (fun t x _ ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc t x))
    ((eventually_ge_atTop (a + 1)).mono fun s hs t ↦ ⟨hs, mem_univ t⟩)
    (fun z hz ↦
      (hu.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (hsub hz))).mdifferentiableAt
        (by norm_num))
    (fun z hz ↦ hfl z (hsub hz)) (fun z hz ↦ hA z hz.1) hlim
  obtain ⟨S, hS⟩ := eventually_atTop.1 h
  exact ⟨r, hr, S, B, hS⟩

/-- **Finite-energy negative Floer ends in a closed manifold have bounded energy density.** Under
the hypotheses of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`, but on the
negative half-cylinder `(-∞, a) × ℝ`: let `u` be `C³` there, of period one in `t`, solving the Floer
equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there, with Tau Ceti's sign
`ι(X_{H_t}) ω = dH_t`, and with finite energy over
`(-∞, a) × [0, 1]`. Then for every `b < a` the Floer energy density of `u` is bounded on
`(-∞, b] × ℝ`. -/
theorem exists_forall_floerEnergyDensity_le_of_floer_Iio [CompactSpace M]
    (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {b : ℝ} (hba : b < a) :
    ∃ A, ∀ z : ℝ × ℝ, z.1 ≤ b → ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ A := by
  obtain ⟨hv, hvper, hvfl, hvE⟩ := SmoothTwoForm.IsNondegenerate.halfCylinder_comp_neg hHper hu
    hper hfl hE
  -- The reflected data `H∨_t = -H_{-t}` and `J∨_t = J_{-t}`, read in the charts of `M`.
  obtain ⟨hH', hHper', -⟩ := Floer.contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg
    hH hHper (J := fun z ↦ J z.2) (a := 0) hJ
  have hf : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ (z.1, -z.2) := contDiff_fst.prodMk contDiff_snd.neg
  have hmaps (α : M) : MapsTo (fun q : (ℝ × ℝ) × E ↦ ((q.1.1, -q.1.2), q.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  have hJ' (α : M) : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (-z.2))
      (univ ×ˢ (extChartAt I α).target) :=
    Floer.contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J z.2) (hJ α) hf (hmaps α)
  have hX' (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ fun x ↦ -H (-z.2) x)
      (univ ×ˢ (extChartAt I α).target) :=
    (ω.contDiffOn_hamiltonianVectorFieldInChartAt_comp (K := fun z : ℝ × ℝ ↦ H z.2) (hX α) hf
      (hmaps α)).neg.congr fun q _ ↦
      ω.hamiltonianVectorFieldInChartAt_neg_comp α (fun z : ℝ × ℝ ↦ H (-z.2)) id q.1 q.2
  -- The reflection has bounded energy density on `[-b, ∞) × ℝ`.
  obtain ⟨A, hA⟩ := hω.exists_forall_floerEnergyDensity_le_of_floer (J := fun t ↦ J (-t)) hH'
    hHper' hJ' hX' he he_inj hde hc (fun t ↦ hJc (-t))
    hv hvper hvfl hvE (neg_lt_neg hba)
  refine ⟨A, fun z hz ↦ ?_⟩
  have h := hA (-z) (by simpa only [Prod.fst_neg, neg_le_neg_iff] using hz)
  rwa [ω.floerEnergyDensity_comp_neg (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2)
    (Ks' := fun _ _ ↦ 0) (Kt' := fun w x ↦ -H (-w.2) x) u (-z) (fun _ _ ↦ neg_zero.symm)
    (fun _ _ ↦ rfl), neg_neg] at h

/-- **The derivative in a chart is bounded far out on a negative Floer end.** Under the hypotheses
of `exists_forall_floerEnergyDensity_le_of_floer_Iio`, let `u` be a finite-energy Floer
half-cylinder `(-∞, a) × ℝ`, and let `u (s, t)` tend to `p` as `s → -∞` and `t → t₀`, as it does
for `p = x t₀` when the loops of `u` converge to a `1`-periodic orbit `x`. Then there are `r > 0`,
`S` and `B` such that for all `s ≤ S` and `t ∈ [t₀ - r, t₀ + r]` the point `u (s, t)` lies in the
source of `extChartAt I p` and `‖d(extChartAt I p ∘ u)(s, t)‖ ≤ B`. Here `H` has Tau Ceti's sign,
`ι(X_{H_t}) ω = dH_t`. -/
theorem exists_pos_forall_norm_fderiv_extChartAt_comp_le_of_floer_of_tendsto_atBot
    [CompactSpace M]
    (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {p : M} {t₀ : ℝ} (hlim : Tendsto u (atBot ×ˢ 𝓝 t₀) (𝓝 p)) :
    ∃ r > 0, ∃ S B, ∀ s, s ≤ S → ∀ t ∈ Icc (t₀ - r) (t₀ + r),
      u (s, t) ∈ (extChartAt I p).source ∧ ‖fderiv ℝ (extChartAt I p ∘ u) (s, t)‖ ≤ B := by
  obtain ⟨A, hA⟩ := exists_forall_floerEnergyDensity_le_of_floer_Iio hω hH hHper hJ hX he
    he_inj hde hc hJc hu hper hfl hE (sub_one_lt a)
  have hsub : Iic (a - 1) ×ˢ (univ : Set ℝ) ⊆ Iio a ×ˢ univ :=
    prod_mono (Iic_subset_Iio.2 (sub_one_lt a)) subset_rfl
  obtain ⟨r, hr, B, h⟩ := exists_pos_eventually_norm_fderiv_extChartAt_comp_le hω
    (U := Iic (a - 1) ×ˢ univ) (hJ p).continuousOn (hX p).continuousOn
    (fun t x _ ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc t x))
    ((eventually_le_atBot (a - 1)).mono fun s hs t ↦ ⟨hs, mem_univ t⟩)
    (fun z hz ↦
      (hu.contMDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds (hsub hz))).mdifferentiableAt
        (by norm_num))
    (fun z hz ↦ hfl z (hsub hz)) (fun z hz ↦ hA z hz.1) hlim
  obtain ⟨S, hS⟩ := eventually_atBot.1 h
  exact ⟨r, hr, S, B, hS⟩

end SymplecticGeometry.Floer

end

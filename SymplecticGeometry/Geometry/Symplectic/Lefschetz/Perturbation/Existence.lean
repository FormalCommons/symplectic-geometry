/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedLefschetzPencil
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.AlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Centres
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalValue
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.RegularSet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedJet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedZeros
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Existence

/-!
# Existence of Lefschetz pencils from uniformly transverse pairs

This file puts together Donaldson's construction of a Lefschetz pencil on a closed manifold
with a compatible pair `(σ, J)` and a circle connection. It starts from a sequence `s₀` of pairs
of sections of `PowerBundle P k` that satisfies the three transversality conditions
(`RescaledUnitaryCharts.exists_isUniformlyTransverseQuotientDel`). For a given bound `lam > 0`
it picks a radius `r`, and then, for every large `k`:

* the centres: the zeros of `s₀ k` and the points of `pencilCriticalSet J k (s₀ k)`, a finite set
  whose chart balls of radius `4 * r` are pairwise disjoint
  (`IsUniformlyTransverseQuotientDel.exists_pairwiseDisjoint_image_chart_symm_closedBall`);
* shifts of the critical values that make them pairwise distinct and keep them off the two
  coordinate points `[0 : 1]` and `[1 : 0]` (`SymplecticGeometry.exists_injOn_affineParam_add`);
* a correction of `s₀ k` at each centre (`RescaledUnitaryCharts.IsPairCorrection`): the linear
  model at a zero, the quadric model at a critical point;
* a structure `J'` compatible with `σ` that each chart at a centre pushes forward to the
  standard structure on the ball of radius `r`
  (`RescaledUnitaryCharts.exists_compatible_chartPushforward_eq`).

The pencil map of `s₀ k` plus the sum of the corrections is then a Lefschetz pencil for `J'`
(`IsUniformlyTransverseQuotientDel.isLefschetzPencil_pencilMap_add_sum`). The other conclusions,
which the later steps of the construction use, come from `Perturbation/SummedZeros.lean` (the
zero set and smoothness), `Perturbation/SummedJet.lean` (the jet bounds on the change),
`Perturbation/RegularSet.lean` (`‖∂̄f‖ < ‖∂f‖` at regular points) and
`Perturbation/SummedBasePoint.lean` (the derivatives for `J` at the base points). At a critical
centre the pencil map has a Lefschetz chart, so the centre is not a regular point. Off the base
locus and the critical centres the pencil map is regular (`Perturbation/SummedRegularPoint.lean`),
so `[0 : 1]` and `[1 : 0]`, which the shifts keep off the critical values, are regular values.

## Main results

* `RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap`, in the namespace
  `SymplecticGeometry`: the statement above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)

/-- **Existence of Lefschetz pencils.** Let `M` be closed, preconnected, Hausdorff and
boundaryless, modelled on a finite-dimensional space, with the metric `g(v, w) = σ(v, J w)` of a
compatible pair, `α` a connection form, and `D` rescaled unitary charts with `ι = Fin 2` and
`ρ₀ > 0`. There are a sequence `s₀` of pairs of sections of `PowerBundle P k` with
asymptotically holomorphic components and `η > 0` such that `s₀` is uniformly transverse with
constant `η` as a pair and in each component, and, for every `lam > 0`, a radius `r > 0` such
that for all large `k` there are a pair `s` of sections, a structure `J'` and a finite set `B`
with:

* `B` the set of zeros of `s₀ k`, and also that of `s`;
* `J'` compatible with `σ`;
* the readings of both components of `s`, in the chart at every point, smooth at its centre;
* the change `s - s₀ k` of `1`-jet norm at most `lam` in each component everywhere, and of
  `2`-jet norm at most `lam` where `η / 4 ≤ ‖s₀ k y‖`;
* the pencil map of `s`, restricted to the complement of `B`, a Lefschetz pencil for `σ` and
  `J'` with base locus `B`, with regular values `[0 : 1]` and `[1 : 0]`;
* at each regular point `y` of the pencil map with `(s y).1 ≠ 0` and `‖s y‖ ≤ 2 * ‖(s y).1‖`,
  `‖∂̄f y‖ < ‖∂f y‖` for the pencil quotient `f` of `s` and the structure `J`, and the same for
  the swapped pair where `2 * ‖(s y).1‖ < ‖s y‖`;
* at each `b ∈ B`, the `(0,1)`-parts for `J` of `D_k` of both components of `s` vanish, and the
  `(1,0)`-part `pairOneZeroPart J α k s b` of the pair is injective;
* at each `b ∈ B`, the chart `D.chart k b` pushes `J'` forward to the standard structure on the
  ball of radius `r`, and there is `g : GL (Fin 2) ℂ` with
  `pencilMap k s ((D.chart k b).symm z) = g • [w]` for every `z ≠ 0` in that ball, where
  `w = (complexToRealEuclidean (Fin 2)).symm z`. -/
theorem exists_isLefschetzPencil_pencilMap [PreconnectedSpace M]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y,
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1) ∧
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2) ∧
      ∃ η > 0, IsUniformlyTransversePair J α η s₀ ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s₀ k y).1) ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s₀ k y).2) ∧
        ∀ lam > 0, ∃ r > 0, ∀ᶠ k : ℕ in Filter.atTop,
          ∃ (s : Π y, PowerBundle P k y × PowerBundle P k y)
            (J' : SmoothAlmostComplexStructure I M) (B : Finset M),
            (B : Set M) = {y | s₀ k y = 0} ∧ (B : Set M) = {y | s y = 0} ∧
            σ.Compatible J' ∧
            (∀ y, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).1) 0 ∧
              ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).2) 0) ∧
            (∀ y, D.jetNorm k 1 (fun y ↦ (s y).1 - (s₀ k y).1) y ≤ lam ∧
              D.jetNorm k 1 (fun y ↦ (s y).2 - (s₀ k y).2) y ≤ lam) ∧
            (∀ y, η / 4 ≤ ‖s₀ k y‖ →
              D.jetNorm k 2 (fun y ↦ (s y).1 - (s₀ k y).1) y ≤ lam ∧
              D.jetNorm k 2 (fun y ↦ (s y).2 - (s₀ k y).2) y ≤ lam) ∧
            IsLefschetzPencil σ J' B (fun y : B.complOpens ↦ pencilMap k s y) ∧
            IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
              (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1)) ∧
            IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
              (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0)) ∧
            (∀ y, (s y).1 ≠ 0 → ‖s y‖ ≤ 2 * ‖(s y).1‖ →
              IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
              ‖J.dbarFunction (pencilQuotient k s) y‖ <
                ‖J.delFunction (pencilQuotient k s) y‖) ∧
            (∀ y, 2 * ‖(s y).1‖ < ‖s y‖ →
              IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
              ‖J.dbarFunction (pencilQuotient k fun y ↦ (s y).swap) y‖ <
                ‖J.delFunction (pencilQuotient k fun y ↦ (s y).swap) y‖) ∧
            (∀ b ∈ B, J.zeroOnePart (powerConnection α k (fun y ↦ (s y).1) b) = 0 ∧
              J.zeroOnePart (powerConnection α k (fun y ↦ (s y).2) b) = 0 ∧
              Function.Injective (pairOneZeroPart J α k s b)) ∧
            (∀ b ∈ B, ∃ g : GL (Fin 2) ℂ,
              (∀ z ∈ ball (0 : StdSpace (Fin 2)) r,
                J'.chartPushforward (D.chart k b).toOpenPartialHomeomorph z =
                  stdComplexStructureCLM (Fin 2)) ∧
              ∀ z ∈ ball (0 : StdSpace (Fin 2)) r, ∀ hz : z ≠ 0,
                pencilMap k s ((D.chart k b).symm z) =
                  g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                    ((LinearEquiv.map_ne_zero_iff _).2 hz)) := by
  classical
  obtain ⟨s₀, hs₁, hs₂, η, hη, hs, ht₁, ht₂, η', hη', ht⟩ :=
    D.exists_isUniformlyTransverseQuotientDel hg hJ hα hρ₀
  refine ⟨s₀, hs₁, hs₂, η, hη, hs, ht₁, ht₂, fun lam hlam ↦ ?_⟩
  -- The radii and the bounds on the shifts of the six results that the proof combines.
  obtain ⟨R₁, hR₁, c₁, hc₁, hpencil⟩ :=
    IsUniformlyTransverseQuotientDel.isLefschetzPencil_pencilMap_add_sum D hg hJ hα hρ₀ hη hη'
      hs₁ hs₂ hs ht (κ := M)
  obtain ⟨R₂, hR₂, c₂, hc₂, hreg⟩ :=
    IsUniformlyTransverseQuotientDel.norm_dbarFunction_lt_norm_delFunction_add_sum D hg hJ hα
      hρ₀ hη hη' hs₁ hs₂ hs ht (κ := M)
  obtain ⟨R₃, hR₃, c₃, hc₃, hjet⟩ :=
    D.exists_jetNorm_add_sum_sub_le hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := M) hlam
  obtain ⟨R₄, hR₄, hzero⟩ :=
    IsUniformlyTransversePair.setOf_add_sum_apply_eq_zero D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := M)
  obtain ⟨R₅, hR₅, hsmooth⟩ :=
    IsUniformlyTransversePair.contDiffAt_reading_add_sum D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := M)
  obtain ⟨R₆, hR₆, hcentre⟩ :=
    IsUniformlyTransverseQuotientDel.exists_pairwiseDisjoint_image_chart_symm_closedBall D hg hJ
      hα hρ₀ hη hη' hs₁ hs₂ hs ht
  obtain ⟨R₇, hR₇, hcrit⟩ :=
    IsUniformlyTransverseQuotientDel.exists_isLefschetzChart_add_sum_of_mem_pencilCriticalSet D
      hg hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht (κ := M)
  obtain ⟨R₈, hR₈, c₄, hc₄, hregpt⟩ :=
    IsUniformlyTransverseQuotientDel.isRegularPoint_and_isNondegenerate_ker_pencilMap_add_sum D hg
      hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht (κ := M)
  -- The radius `ρ` of the corrections; the statement's radius is `ρ / 4`.
  set ρ := min (min (min R₁ R₂) (min R₃ R₄)) (min (min R₅ R₆) (min R₇ R₈)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ ≤ R₁ ∧ ρ ≤ R₂ ∧ ρ ≤ R₃ ∧ ρ ≤ R₄ ∧ ρ ≤ R₅ ∧ ρ ≤ R₆ ∧ ρ ≤ R₇ ∧ ρ ≤ R₈ := by
    simp only [hρdef, min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hρ₁
  set δ := min (min c₁ c₂) (min c₃ c₄) * ρ ^ 2
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ c₁ * ρ ^ 2 ∧ δ ≤ c₂ * ρ ^ 2 ∧ δ ≤ c₃ * ρ ^ 2 ∧ δ ≤ c₄ * ρ ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ (by positivity) <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  -- At the base points, the `(0,1)`-parts for `J` vanish and the `(1,0)`-part is injective.
  have hhol := IsUniformlyTransversePair.eventually_zeroOnePart_eq_zero_and_injective_add_sum
    D hg hα hρ₀ hη hs₁ hs₂ hs (κ := M) hρ
  refine ⟨ρ / 4, by positivity, ?_⟩
  filter_upwards [hpencil ρ hρ h₁, hreg ρ hρ h₂, hjet ρ hρ h₃, hzero ρ hρ h₄, hsmooth ρ hρ h₅,
    hcentre ρ h₆, hcrit ρ hρ h₇, hregpt ρ hρ h₈, hhol, Real.eventually_lt_mul_sqrt ρ hρ₀,
    Filter.eventually_ge_atTop k₀]
    with k hpencilk hregk hjetk hzerok hsmoothk ⟨T, hT, hdisj⟩ hcritk hregptk hholk hρk hk
  have hmemT {a : M} : a ∈ T ↔ s₀ k a = 0 ∨ a ∈ pencilCriticalSet J k (s₀ k) := by
    rw [← Finset.mem_coe, hT, mem_union, mem_ofPred_eq]
  -- The shifts of the critical values, which also keep them off `[0 : 1]` and `[1 : 0]`.
  set F : Set (Projectivization ℂ (Fin 2 → ℂ)) :=
    {Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1),
      Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0)}
  let j : M → Fin 2 := fun a ↦ if ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).1‖ then 0 else 1
  let q : M → ℂ := fun a ↦ if ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).1‖ then
    D.quotientReading k a (s₀ k) 0 else D.quotientReading k a (fun y ↦ (s₀ k y).swap) 0
  obtain ⟨c, hcδ, hcF, hinj⟩ :=
    exists_injOn_affineParam_add T hδ j q (F := F) (toFinite F)
  -- The corrections at the centres.
  let t : M → Π y, PowerBundle P k y × PowerBundle P k y := fun a ↦
    if s₀ k a = 0 then fun y ↦
      (D.basePointCorrection k a ρ (fun y ↦ (s₀ k y).1) y,
        D.basePointCorrection k a ρ (fun y ↦ (s₀ k y).2) y)
    else if ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).1‖ then
      fun y ↦ (0, -D.criticalPointCorrection k a ρ (c a) (s₀ k) y)
    else fun y ↦ (-D.criticalPointCorrection k a ρ (c a) (fun y ↦ (s₀ k y).swap) y, 0)
  have ht : ∀ a ∈ T, D.IsPairCorrection k (s₀ k) ρ a (c a) (t a) := by
    intro a ha
    by_cases h0 : s₀ k a = 0
    · simp only [t, h0, ↓reduceIte]
      exact .basePoint h0
    have hcr : a ∈ pencilCriticalSet J k (s₀ k) := (hmemT.1 ha).resolve_left h0
    by_cases h2 : ‖s₀ k a‖ ≤ 2 * ‖(s₀ k a).1‖
    · simp only [t, h0, h2, ↓reduceIte]
      exact .criticalPoint hcr h2
    · simp only [t, h0, h2, ↓reduceIte]
      exact .criticalPoint_swap hcr (not_le.1 h2)
  have hc₁' : ∀ a ∈ T, ‖c a‖ ≤ c₁ * ρ ^ 2 := fun a ha ↦ (hcδ a ha).trans hδ₁.1
  have hc₂' : ∀ a ∈ T, ‖c a‖ ≤ c₂ * ρ ^ 2 := fun a ha ↦ (hcδ a ha).trans hδ₁.2.1
  have hc₃' : ∀ a ∈ T, ‖c a‖ ≤ c₃ * ρ ^ 2 := fun a ha ↦ (hcδ a ha).trans hδ₁.2.2.1
  have hc₄' : ∀ a ∈ T, ‖c a‖ ≤ c₄ * ρ ^ 2 := fun a ha ↦ (hcδ a ha).trans hδ₁.2.2.2
  have hcov₀ : ∀ a, s₀ k a = 0 → ∃ i ∈ T, i = a := fun a h ↦ ⟨a, hmemT.2 (.inl h), rfl⟩
  have hcov : ∀ a ∈ pencilCriticalSet J k (s₀ k), ∃ i ∈ T, i = a :=
    fun a h ↦ ⟨a, hmemT.2 (.inr h), rfl⟩
  have hinj' : InjOn (fun i ↦ if ‖s₀ k i‖ ≤ 2 * ‖(s₀ k i).1‖ then
        ProjectiveLine.affineParam 0 (D.quotientReading k i (s₀ k) 0 + c i)
      else ProjectiveLine.affineParam 1
        (D.quotientReading k i (fun y ↦ (s₀ k y).swap) 0 + c i))
      {i | i ∈ T ∧ i ∈ pencilCriticalSet J k (s₀ k)} := by
    have hsub : {i | i ∈ T ∧ i ∈ pencilCriticalSet J k (s₀ k)} ⊆ (T : Set M) := fun i hi ↦ hi.1
    refine (hinj.mono hsub).congr fun i _ ↦ ?_
    simp only [j, q]
    split_ifs <;> rfl
  -- The compatible structure, standard on the balls of radius `ρ / 4`.
  obtain ⟨J', hJ', hJ'x, -⟩ := D.exists_compatible_chartPushforward_eq hJ hk T
    (by linarith : ρ / 4 < ρ) hρk.le
    (hdisj.mono fun a ↦ image_mono ball_subset_closedBall)
  have hJ'x' : ∀ a ∈ T, ∀ z ∈ ball 0 (ρ / 4),
      J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2) :=
    fun a ha z hz ↦ hJ'x a ha z (ball_subset_closedBall hz)
  -- The base locus.
  set B := T.filter fun a ↦ s₀ k a = 0
  have hB : (B : Set M) = {y | s₀ k y = 0} := by
    ext y
    simp only [B, Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmemT.2 (.inl h), h⟩⟩
  set s := s₀ k + ∑ i ∈ T, t i
  have hzs : {y | s y = 0} = {y | s₀ k y = 0} := hzerok T (fun a ↦ a) c t ht hdisj
  obtain ⟨hL, hbase⟩ := hpencilk T (fun a ↦ a) c t ht hc₁' hcov₀ hcov hdisj hinj' J' hJ' hJ'x' B hB
  -- At a regular point of the pencil map, the point is not a critical centre.
  have hnotcrit : ∀ y, IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y →
      y ∉ pencilCriticalSet J k (s₀ k) := by
    intro y hy hcr
    have hyT : y ∈ T := hmemT.2 (.inr hcr)
    obtain ⟨h₁, h₂⟩ := hcritk T (fun a ↦ a) c t ht hdisj y hyT hcr J' (hJ'x' y hyT)
    obtain ⟨φ, i, hφ⟩ : ∃ φ i, IsLefschetzChart J' (pencilMap k s) y φ i := by
      rcases le_or_gt ‖s₀ k y‖ (2 * ‖(s₀ k y).1‖) with h | h
      · obtain ⟨φ, hφ⟩ := (h₁ h).1
        exact ⟨φ, 0, hφ⟩
      · obtain ⟨φ, hφ⟩ := (h₂ h).1
        exact ⟨φ, 1, hφ⟩
    exact (hφ.isRegularPoint_iff hφ.mem_source).1 hy hφ.apply_eq_zero
  have hne : ∀ y, s y ≠ 0 → s₀ k y ≠ 0 := fun y hy h ↦
    hy (show y ∈ {y | s y = 0} from hzs ▸ h)
  -- The points of `F` are regular values: off `B`, a critical point of the pencil map is a
  -- critical centre, and the value there lies outside `F`.
  have hregval : ∀ τ ∈ F,
      IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y) τ := by
    intro τ hτ
    refine isRegularValue_iff.2 fun y hy ↦ ?_
    rw [← notMem_criticalSet_iff, criticalSet_comp_val, Set.mem_preimage, notMem_criticalSet_iff]
    have hyB : s₀ k y ≠ 0 := fun h ↦
      Finset.mem_complOpens.1 y.property (show (y : M) ∈ (B : Set M) from hB ▸ h)
    by_cases hcr : (y : M) ∈ pencilCriticalSet J k (s₀ k)
    · have hyT : (y : M) ∈ T := hmemT.2 (.inr hcr)
      obtain ⟨hv₁, hv₂⟩ := hcritk T (fun a ↦ a) c t ht hdisj y hyT hcr J' (hJ'x' y hyT)
      refine absurd ?_ (hcF y hyT)
      simp only [j, q]
      split_ifs with h
      · rwa [← (hv₁ h).2, hy]
      · rwa [← (hv₂ (not_le.1 h)).2, hy]
    · exact (hregptk T (fun a ↦ a) c t ht hc₄' hcov hdisj y hyB hcr).1
  refine ⟨s, J', B, hB, hB.trans hzs.symm, hJ', hsmoothk T (fun a ↦ a) c t ht,
    (hjetk T (fun a ↦ a) c t hdisj hc₃' ht).1, (hjetk T (fun a ↦ a) c t hdisj hc₃' ht).2, hL,
    hregval _ (.inl rfl), hregval _ (.inr rfl), fun y hy1 hy2 hy ↦ ?_, fun y hy2 hy ↦ ?_,
    fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hy0 : s y ≠ 0 := fun h ↦ hy1 (by simp [h])
    exact (hregk T (fun a ↦ a) c t ht hc₂' hcov hdisj y (hne y hy0) (hnotcrit y hy)).1 hy2
  · have hy0 : s y ≠ 0 := fun h ↦ by simp [h] at hy2
    exact (hregk T (fun a ↦ a) c t ht hc₂' hcov hdisj y (hne y hy0) (hnotcrit y hy)).2 hy2
  · obtain ⟨hbT, hb0⟩ := Finset.mem_filter.1 hb
    exact hholk T (fun a ↦ a) c t ht hdisj b hbT hb0
  · obtain ⟨g, hg⟩ := hbase b hb
    have hbT : b ∈ T := (Finset.mem_filter.1 hb).1
    exact ⟨g, hJ'x' b hbT, hg⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end

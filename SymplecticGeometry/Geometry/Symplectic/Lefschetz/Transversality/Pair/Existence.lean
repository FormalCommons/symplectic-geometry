/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.GlobalCorrection
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Pairs of sections that are uniformly transverse, with uniformly transverse components

Let `D` be rescaled unitary charts of radius `ρ₀ > 0` on a compact, Hausdorff, preconnected and
boundaryless `M` with the metric `σ(·, J ·)`. This file proves that there are an asymptotically
holomorphic sequence of pairs `s k = (s⁰ k, s¹ k)` of sections of `PowerBundle P k` and one
constant `η > 0` such that the pair is uniformly transverse with constant `η`
(`SymplecticGeometry.IsUniformlyTransversePair`) and each component sequence is uniformly
transverse with constant `η` (`SymplecticGeometry.IsUniformlyTransverse`).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransversePair`: the existence.

## Proof

Start from a sequence `s₀` that is asymptotically holomorphic and uniformly transverse with some
constant `η₀ > 0` (`SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverse`), and
from the pair `(s₀ k, s₀ k)`. For each large `k`, the centres of a separated net
(`exists_separated_chart_cover_coloring`) are corrected colour by colour by
`exists_forall_le_sum_of_coloring`, each colour by the one-colour correction for pairs
`SymplecticGeometry.RescaledUnitaryCharts.exists_correction_pair_of_separated`, with the sizes
and lower bounds of `exists_coloring_iteration_constants`. The jets of the partial sums are
bounded uniformly by those of `s₀` and by `exists_jetNorm_sum_affinePeakSection_le_of_subset`.
This is the proof of `exists_isUniformlyTransverse`, with the same steps, for pairs and starting
from `(s₀, s₀)` instead of zero.

The sizes of the corrections are kept below a constant `λ`, chosen so that the whole correction of
each component, of `1`-jet norm at most `C * λ` by `exists_jetNorm_sum_affinePeakSection_le`, is
at most `η₀ / 2`; `SymplecticGeometry.IsUniformlyTransverse.add_of_jetNorm_le` then keeps each
component uniformly transverse with constant `η₀ / 2`, and
`isAsymptoticallyHolomorphic_sum_affinePeakSection` keeps it asymptotically holomorphic.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the scalar argument followed here
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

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
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The iteration over the colours `c : M → Fin N` of a finite set `S` of centres, for one `k`,
starting from the pair `(s, s)`: colour `j` is corrected with coefficients of size `δ j ≤ λ`, by
`hcorr`, which is the conclusion of `exists_correction_pair_of_separated` for `δ j`. It is
`exists_forall_le_sum_of_coloring` for the corrections of both components by
`-D.affinePeakSection k x (λ • ·)` and the pair transversality quantity of `(s, s)` plus the
corrections. -/
private theorem exists_forall_le_pairTransversalityQuantity_of_coloring [∀ y, Nonempty (P y)]
    {k : ℕ}
    {S : Finset M} {N : ℕ} (c : M → Fin N) (s : Π y, PowerBundle P k y)
    {lam B₀ B C₁ C₂ c₂ R : ℝ} {p : ℕ} {b δ : ℕ → ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hδ : ∀ j, δ j ≤ lam) (hold : ∀ j, b (j + 1) ≤ b j - C₁ * δ j)
    (hnew : ∀ j < N,
      b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p / 8 - C₂ * δ j * Real.exp (-c₂ * R ^ 2))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → R ≤ rescaledDist I k x x')
    (hs : ∀ y, ContDiffAt ℝ ∞ (D.reading k y s) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k y s) 0)
    (hsB : ∀ y, D.jetNorm k 2 s y ≤ B₀ ∧ D.dbarJetNorm k 1 s y ≤ B₀ * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hsm : ∀ (U : Finset M) (w : M → EuclideanSpace ℂ (Option ι)) (y : M),
      ContDiffAt ℝ ∞ (D.reading k y (∑ x ∈ U, D.affinePeakSection k x (w x))) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (∑ x ∈ U, D.affinePeakSection k x (w x))) 0)
    (hB : ∀ U ⊆ S, ∀ w : M → EuclideanSpace ℂ (Option ι), (∀ x ∈ U, ‖w x‖ ≤ 1) → ∀ y,
      D.jetNorm k 2 (∑ x ∈ U, D.affinePeakSection k x (w x)) y ≤ B ∧
        D.dbarJetNorm k 1 (∑ x ∈ U, D.affinePeakSection k x (w x)) y ≤
          B * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hcorr : ∀ j < N, ∀ T ⊆ S, (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
      ∀ t : Π y, PowerBundle P k y × PowerBundle P k y,
      (∀ y, ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).1) 0 ∧
        ContDiffAt ℝ 1 (D.dbarReading k y fun y ↦ (t y).1) 0) →
      (∀ y, ContDiffAt ℝ 2 (D.reading k y fun y ↦ (t y).2) 0 ∧
        ContDiffAt ℝ 1 (D.dbarReading k y fun y ↦ (t y).2) 0) →
      (∀ y, D.jetNorm k 2 (fun y ↦ (t y).1) y ≤ B₀ + B ∧
        D.dbarJetNorm k 1 (fun y ↦ (t y).1) y ≤ (B₀ + B) * (k : ℝ) ^ (-1 / 2 : ℝ)) →
      (∀ y, D.jetNorm k 2 (fun y ↦ (t y).2) y ≤ B₀ + B ∧
        D.dbarJetNorm k 1 (fun y ↦ (t y).2) y ≤ (B₀ + B) * (k : ℝ) ^ (-1 / 2 : ℝ)) →
      ∃ w : M → EuclideanSpace ℂ (Fin 2 × Option ι), (∀ x ∈ T, ‖w x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
          δ j / Real.log (1 / δ j) ^ p / 8 - C₂ * δ j * Real.exp (-c₂ * R ^ 2) ≤
            pairTransversalityQuantity J α k (t - fun y ↦
              (∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (0, j)) y,
                ∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (1, j)) y))
              ((D.chart k x).symm z)) ∧
        ∀ y : M, pairTransversalityQuantity J α k t y - C₁ * δ j ≤
          pairTransversalityQuantity J α k (t - fun y ↦
            (∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (0, j)) y,
              ∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (1, j)) y)) y) :
    ∃ w : M → EuclideanSpace ℂ (Fin 2 × Option ι), (∀ x ∈ S, ‖w x‖ ≤ lam) ∧
      ∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
        b N ≤ pairTransversalityQuantity J α k (fun y ↦
          ((s - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (0, j))) y,
            (s - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (1, j))) y))
          ((D.chart k x).symm z) := by
  classical
  -- The corrections, scaled by `lam`, and the base pair `(s, s)`.
  set f : M → EuclideanSpace ℂ (Fin 2 × Option ι) → Π y, PowerBundle P k y × PowerBundle P k y :=
    fun x w y ↦ (-D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ (lam • w) (0, j)) y,
      -D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ (lam • w) (1, j)) y) with hf
  set base : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦ (s y, s y) with hbase
  have hsumf (U : Finset M) (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
      base + ∑ x ∈ U, f x (w x) = fun y ↦
        ((s - ∑ x ∈ U, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ (lam • w x) (0, j))) y,
          (s - ∑ x ∈ U, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ (lam • w x) (1, j))) y) := by
    funext y
    ext <;> simp [hf, hbase, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, sub_eq_add_neg]
  -- The hypotheses of the correction for a component `s - Σ_{x ∈ U} D.affinePeakSection k x (u x)`.
  have hcomp (U : Finset M) (hU : U ⊆ S) (u : M → EuclideanSpace ℂ (Option ι))
      (hu : ∀ x ∈ U, ‖u x‖ ≤ 1) (y : M) :
      (ContDiffAt ℝ 2 (D.reading k y (s - ∑ x ∈ U, D.affinePeakSection k x (u x))) 0 ∧
        ContDiffAt ℝ 1 (D.dbarReading k y (s - ∑ x ∈ U, D.affinePeakSection k x (u x))) 0) ∧
      D.jetNorm k 2 (s - ∑ x ∈ U, D.affinePeakSection k x (u x)) y ≤ B₀ + B ∧
        D.dbarJetNorm k 1 (s - ∑ x ∈ U, D.affinePeakSection k x (u x)) y ≤
          (B₀ + B) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    set t := ∑ x ∈ U, D.affinePeakSection k x (u x)
    have hneg : ContDiffAt ℝ ∞ (D.reading k y (-t)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (-t)) 0 := by
      rw [reading_neg, funext (D.dbarReading_neg k y t)]
      exact ⟨(hsm U u y).1.neg, (hsm U u y).2.neg⟩
    have hadd := D.contDiffAt_reading_and_dbarReading_add (hs y) hneg
    rw [← sub_eq_add_neg] at hadd
    refine ⟨⟨hadd.1.of_le (by simp), hadd.2.of_le (by simp)⟩, ?_, ?_⟩
    · rw [sub_eq_add_neg]
      refine (D.jetNorm_add_le ((hs y).1.of_le (by simp)) (hneg.1.of_le (by simp))).trans ?_
      rw [jetNorm_neg]
      linarith [(hsB y).1, (hB U hU u hu y).1]
    · rw [sub_eq_add_neg]
      refine (D.dbarJetNorm_add_le (ContDiffAt.eventually_differentiableAt (hs y).1 (by simp))
        (ContDiffAt.eventually_differentiableAt hneg.1 (by simp)) ((hs y).2.of_le (by simp))
        (hneg.2.of_le (by simp))).trans ?_
      rw [dbarJetNorm_neg]
      linarith [(hsB y).2, (hB U hU u hu y).2]
  have hnorm (w : EuclideanSpace ℂ (Fin 2 × Option ι)) (hw : ‖w‖ ≤ 1) (i : Fin 2) :
      ‖(WithLp.toLp 2 fun j ↦ (lam • w) (i, j) : EuclideanSpace ℂ (Option ι))‖ ≤ lam := by
    refine (EuclideanSpace.norm_toLp_apply_mk_le (lam • w) i).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_of_le_one_right hlam.le hw
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sum_of_coloring f
    (fun v ↦ pairTransversalityQuantity J α k (base + v))
    (fun x ↦ (D.chart k x).symm '' closedBall 0 1) c (fun j _ ↦ hold j) hnew
    (fun j hj U hUS w hw ↦ by
      set t := base + ∑ x ∈ U, f x (w x) with ht
      have ht' := hsumf U w
      rw [← ht] at ht'
      have h₀ := hcomp U hUS _ fun x hx ↦ (hnorm (w x) (hw x hx) 0).trans hlam1
      have h₁ := hcomp U hUS _ fun x hx ↦ (hnorm (w x) (hw x hx) 1).trans hlam1
      obtain ⟨w'', hw'', hT, hall⟩ := hcorr j hj (S.filter fun x ↦ (c x : ℕ) = j)
        (Finset.filter_subset _ _)
        (fun x hx x' hx' hne ↦ hsep x (Finset.mem_filter.1 hx).1 x'
          (Finset.mem_filter.1 hx').1 hne
          (Fin.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm))) t
        (fun y ↦ by rw [ht']; exact (h₀ y).1) (fun y ↦ by rw [ht']; exact (h₁ y).1)
        (fun y ↦ by rw [ht']; exact (h₀ y).2) (fun y ↦ by rw [ht']; exact (h₁ y).2)
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
      have heq : base + (∑ x ∈ U, f x (w x) +
          ∑ x ∈ S.filter (fun x ↦ (c x : ℕ) = j), f x (lam⁻¹ • w'' x)) = t - fun y ↦
            (∑ x' ∈ S.filter (fun x ↦ (c x : ℕ) = j),
                D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w'' x' (0, j)) y,
              ∑ x' ∈ S.filter (fun x ↦ (c x : ℕ) = j),
                D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w'' x' (1, j)) y) := by
        rw [← add_assoc, ← ht]
        funext y
        ext <;> simp [hf, hlamC, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, sub_eq_add_neg]
      refine ⟨fun x ↦ lam⁻¹ • w'' x, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x _ y _ ↦ ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le, inv_mul_le_iff₀ hlam, mul_one]
        exact (hw'' x hx).trans (hδ j)
      · obtain ⟨z, hz, rfl⟩ := hy
        rw [heq]
        exact hT x hx z hz
      · rw [heq]
        exact hall y)
  refine ⟨fun x ↦ lam • w x, fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_of_le_one_right hlam.le (hw x hx)
  · have := hlow x hx _ (Set.mem_image_of_mem _ hz)
    rwa [hsumf] at this

/-- **Pairs of sections satisfying the transversality conditions for pairs and for each
component.** Let `M` be compact, Hausdorff, preconnected and boundaryless, `E` finite-dimensional,
with the metric `g(u, w) = σ(u, J w)`, let `α` be a connection form and let `D` be rescaled
unitary charts of radius `ρ₀ > 0`. There are a sequence `s` of pairs of sections, `s k` of
`PowerBundle P k`, whose two component sequences are asymptotically holomorphic, and one `η > 0`
such that `s` is uniformly transverse with constant `η` as a pair, and each of its component
sequences is uniformly transverse with constant `η`. -/
theorem exists_isUniformlyTransversePair [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    [I.Boundaryless] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y,
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1) ∧
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2) ∧
      ∃ η > 0, IsUniformlyTransversePair J α η s ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s k y).1) ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s k y).2) := by
  classical
  set m := Module.finrank ℝ (StdSpace ι)
  obtain ⟨s₀, hs₀, η₀, hη₀, hs₀T⟩ := D.exists_isUniformlyTransverse hg hJ hα hρ₀
  obtain ⟨hs₀sm, hs₀B⟩ := (D.isAsymptoticallyHolomorphic_def s₀).1 hs₀
  obtain ⟨B₀, hB₀⟩ := hs₀B 2
  obtain ⟨r₀, -, C₀, hnet⟩ := D.exists_separated_chart_cover_coloring hg hρ₀
  obtain ⟨B, hBk⟩ := D.exists_jetNorm_sum_affinePeakSection_le_of_subset hg hJ hα hρ₀ C₀ m 2
  obtain ⟨C, c, -, hC⟩ := D.exists_jetNorm_sum_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1
  obtain ⟨p, -, δ₀, hδ₀, C₁, C₂, c₂, hc₂, Hcorr⟩ :=
    D.exists_correction_pair_of_separated hg hJ hα hρ₀ (B₀ + B) C₀ m
  -- The bound `lam` on the coefficients, which keeps the components uniformly transverse.
  set lam := min 1 (η₀ / (2 * (|C| + 1)))
  have hC1 : 0 < |C| + 1 := by positivity
  have hlam : 0 < lam := lt_min one_pos (by positivity)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hClam : C * lam ≤ η₀ / 2 := by
    have h1 : lam ≤ η₀ / (2 * (|C| + 1)) := min_le_right _ _
    have h2 : C * lam ≤ (|C| + 1) * lam := by
      gcongr; linarith [le_abs_self C]
    have h3 : (|C| + 1) * lam ≤ (|C| + 1) * (η₀ / (2 * (|C| + 1))) := by gcongr
    have h4 : (|C| + 1) * (η₀ / (2 * (|C| + 1))) = η₀ / 2 := by
      field_simp [hC1.ne']
    linarith
  obtain ⟨R, hR, b, δ, hb, hbanti, hδ, hold, hnew⟩ :=
    exists_coloring_iteration_constants p m (2 * C₁) (2 * C₂) (lt_min hδ₀ hlam) hc₂ C₀
  set N₀ := ⌈C₀ * R ^ m⌉₊
  have hgood : ∀ᶠ k : ℕ in Filter.atTop, ∃ S : Finset M,
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) ∧
      ∃ w : M → EuclideanSpace ℂ (Fin 2 × Option ι), (∀ x ∈ S, ‖w x‖ ≤ lam) ∧
        ∀ y, b N₀ / 2 ≤ pairTransversalityQuantity J α k (fun y ↦
          ((s₀ k - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (0, j))) y,
            (s₀ k - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (1, j))) y))
          y := by
    filter_upwards [Filter.eventually_all.2 fun j : Fin N₀ ↦
        Hcorr (δ j) (hδ j).1 ((hδ j).2.1.trans_le (min_le_left _ _)),
      hBk, D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection hρ₀, hs₀sm, hB₀,
      Filter.eventually_ge_atTop (max k₀ 1)] with k hck hBk hsm hs0 hB0 hk
    obtain ⟨S, -, hcover, hcount, hcol⟩ := hnet hk
    obtain ⟨N, hN, c, hc⟩ := hcol hR
    have hNN₀ : N ≤ N₀ := by exact_mod_cast hN.trans (Nat.le_ceil _)
    have hcount' (y : M) (ρ : ℝ) (hρ : 0 ≤ ρ) :
        ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m :=
      hcount y hρ
    obtain ⟨w, hw, hlow⟩ := exists_forall_le_pairTransversalityQuantity_of_coloring D c (s₀ k)
      (b := fun j ↦ b j / 2) hlam hlam1
      (fun j ↦ ((hδ j).2.1.trans_le (min_le_right _ _)).le)
      (fun j ↦ by have := hold j; linarith)
      (fun j hj ↦ by
        have := hnew j (lt_of_lt_of_le (by exact_mod_cast hj) hN)
        linarith)
      hc hs0
      (fun y ↦ ⟨(hB0 y).1, (D.dbarJetNorm_mono k _ y (by norm_num : 1 ≤ 2)).trans (hB0 y).2⟩)
      hsm
      (fun U hU w hw y ↦ have h := hBk S hcount' U hU w hw y
        ⟨h.1, (D.dbarJetNorm_mono k _ y (by norm_num : 1 ≤ 2)).trans h.2⟩)
      (fun j hj T hT hsep ↦ hck ⟨j, hj.trans_le hNN₀⟩ T R (by linarith)
        (fun y ρ hρ ↦ le_trans (by exact_mod_cast (Finset.card_le_card
          (Finset.filter_subset_filter _ hT))) (hcount y hρ)) hsep)
    refine ⟨S, hcount', w, hw, fun y ↦ ?_⟩
    obtain ⟨x, hx, z, hz, rfl⟩ := hcover y
    have := hbanti hNN₀
    have := hlow x hx z hz
    simp only at this
    linarith
  -- Choose the centres and the coefficients for each `k`.
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hgood
  have hch (k : ℕ) : ∃ (S : Finset M) (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)), k₁ ≤ k →
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) ∧
      (∀ x ∈ S, ‖w x‖ ≤ lam) ∧
        ∀ y, b N₀ / 2 ≤ pairTransversalityQuantity J α k (fun y ↦
          ((s₀ k - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (0, j))) y,
            (s₀ k - ∑ x ∈ S, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w x (1, j))) y))
          y := by
    by_cases hk : k₁ ≤ k
    · obtain ⟨S, hS, w, hw, h⟩ := hk₁ k hk
      exact ⟨S, w, fun _ ↦ ⟨hS, hw, h⟩⟩
    · exact ⟨∅, 0, fun h ↦ absurd h hk⟩
  choose S w hSw using hch
  have hS : ∀ᶠ k in Filter.atTop, ∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
      (((S k).filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m :=
    Filter.eventually_atTop.2 ⟨k₁, fun k hk ↦ (hSw k hk).1⟩
  have hu (i : Fin 2) : ∀ᶠ k in Filter.atTop, ∀ x ∈ S k,
      ‖(WithLp.toLp 2 fun j ↦ w k x (i, j) : EuclideanSpace ℂ (Option ι))‖ ≤ lam :=
    Filter.eventually_atTop.2 ⟨k₁, fun k hk x hx ↦
      (EuclideanSpace.norm_toLp_apply_mk_le (w k x) i).trans ((hSw k hk).2.1 x hx)⟩
  -- Each component is asymptotically holomorphic and uniformly transverse.
  have hAH (i : Fin 2) : D.IsAsymptoticallyHolomorphic fun k ↦
      s₀ k - ∑ x ∈ S k, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w k x (i, j)) := by
    simpa only [sub_eq_add_neg] using IsAsymptoticallyHolomorphic.add D hs₀
      (D.isAsymptoticallyHolomorphic_sum_affinePeakSection hg hJ hα hρ₀ S _ hlam.le hS (hu i)).neg
  have hUT (i : Fin 2) : IsUniformlyTransverse J α (η₀ / 2) fun k ↦
      s₀ k - ∑ x ∈ S k, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w k x (i, j)) := by
    have h := hs₀T.add_of_jetNorm_le D hg hα hρ₀ (ε := C * lam)
      (t := fun k ↦ -∑ x ∈ S k, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w k x (i, j)))
      (hs₀sm.mono fun k h x ↦ (h x).1.differentiableAt (by simp))
      ((D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection hρ₀).mono
        fun k h x ↦ by
          rw [reading_neg]
          exact (h (S k) _ x).1.neg.differentiableAt (by simp))
      (by
        filter_upwards [hC, hS, hu i] with k hCk hSk huk x
        rw [jetNorm_neg]
        exact (hCk x (S k) (hSk x) lam _ hlam.le huk).1)
    exact (h.mono (by linarith)).congr
      (Filter.Eventually.of_forall fun k ↦ (sub_eq_add_neg _ _).symm)
  refine ⟨fun k y ↦
      ((s₀ k - ∑ x ∈ S k, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w k x (0, j))) y,
        (s₀ k - ∑ x ∈ S k, D.affinePeakSection k x (WithLp.toLp 2 fun j ↦ w k x (1, j))) y),
    hAH 0, hAH 1, min (η₀ / 2) (b N₀ / 2), lt_min (by positivity) (by linarith [hb N₀]),
    isUniformlyTransversePair_def.2 (Filter.eventually_atTop.2 ⟨k₁, fun k hk y ↦
      (min_le_right _ _).trans ((hSw k hk).2.2 y)⟩),
    (hUT 0).mono (min_le_left _ _), (hUT 1).mono (min_le_left _ _)⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end

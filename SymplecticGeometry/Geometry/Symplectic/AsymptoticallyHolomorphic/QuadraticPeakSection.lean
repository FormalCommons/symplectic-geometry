/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CentreSum
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LinearCombination
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Quadratic peak sections

For an unordered pair `e = s(i, j)` of indices, `SymplecticGeometry.peakFunction_mul₂ k e` is the
product `z_i * z_j` of two complex coordinates of `StdSpace ι = ℂⁿ`, read through Tau Ceti's
`TauCeti.complexToRealEuclidean` as `SymplecticGeometry.peakFunction_mul` reads them, times the
cut-off Gaussian `SymplecticGeometry.peakFunction k`. It has the bounds of `peakFunction_mul`:
it is smooth, supported in the closed ball of radius `2 * k ^ (1 / 6)`, its jets have Gaussian
bounds uniform in `k` and `e`, and so do those of its model `∂̄`, with a factor `k ^ (-1 / 2)`.
The smoothness and the jet bounds follow from those of `peakFunction_mul k j`, since
`peakFunction_mul₂ k s(i, j)` is the coordinate `z_i` times it.

For rescaled unitary charts `D`, `D.peakSection_mul₂ k x e` is the section of `PowerBundle P k`
extended by zero from `peakFunction_mul₂ k e` in the chart at `x`, and for
`w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)` the **quadratic peak section** `D.quadraticPeakSection k x w`
is `∑ i, w (.inl i) • D.peakSection_mul k x i + ∑ e, w (.inr e) • D.peakSection_mul₂ k x e`. Its
reading in the chart at `x` is the holomorphic polynomial `quadraticPerturbation w` times the
cut-off Gaussian, and it has the bounds of `affinePeakSection` at one centre: the Gaussian decay
of its jet norms and `∂̄` jet norms in the rescaled distance, with a factor `‖w‖`, and
`k ^ (-1 / 2)` for `∂̄`.

## Main definitions

* `SymplecticGeometry.peakFunction_mul₂`: `z_i * z_j` times the cut-off Gaussian.
* `SymplecticGeometry.RescaledUnitaryCharts.peakSection_mul₂`: the section extended by zero from
  it.
* `SymplecticGeometry.RescaledUnitaryCharts.quadraticPeakSection`: the combination above, additive
  and homogeneous in `w`.

## Main results

* `SymplecticGeometry.contDiff_peakFunction_mul₂`,
  `SymplecticGeometry.tsupport_peakFunction_mul₂_subset`,
  `SymplecticGeometry.eventually_tsupport_peakFunction_mul₂_subset_ball`,
  `SymplecticGeometry.exists_jetNormAt_peakFunction_mul₂_le`,
  `SymplecticGeometry.contDiff_modelDbar_peakFunction_mul₂` and
  `SymplecticGeometry.exists_jetNormAt_modelDbar_peakFunction_mul₂_le`: the bounds of
  `peakFunction_mul₂`.
* `SymplecticGeometry.RescaledUnitaryCharts.reading_quadraticPeakSection`: the reading of
  `quadraticPeakSection k x w` in the chart at `x` is `quadraticPerturbation w` times the cut-off
  Gaussian; and
  `RescaledUnitaryCharts.reading_sub_quadraticPeakSection_eventuallyEq`: near the points where the
  cut-off is `1`, the reading of `s - quadraticPeakSection k x w` is the quotient of the reading
  of `s` by the cut-off Gaussian, minus `quadraticPerturbation w`, times the Gaussian.
* `RescaledUnitaryCharts.reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq`,
  `RescaledUnitaryCharts.contDiffAt_reading_sub_quadraticPeakSection_div_gaussian` and
  `RescaledUnitaryCharts.jetNormAt_reading_sub_quadraticPeakSection_div_gaussian_le`: consequences
  of it for the reading of `s - quadraticPeakSection k x w` divided by the Gaussian: it is the
  quotient of the reading of `s` by the cut-off Gaussian minus `quadraticPerturbation w`, so it
  is as smooth as that quotient, and its jet norm is at most the sum of theirs.
* `RescaledUnitaryCharts.reading_sub_quadraticPeakSection_div_peakFunction_eventuallyEq`,
  `RescaledUnitaryCharts.contDiffAt_reading_sub_quadraticPeakSection` and
  `RescaledUnitaryCharts.jetNormAt_reading_sub_quadraticPeakSection_le`: the same identity in
  complex coordinates after division by the cut-off Gaussian, and the smoothness and a Leibniz
  bound on the jet norms of the reading of `s - quadraticPeakSection k x w` itself.
* `RescaledUnitaryCharts.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection`:
  for large `k` its readings and `∂̄` readings are smooth.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_quadraticPeakSection_le`,
  `SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_quadraticPeakSection_le`: the
  Gaussian decay of its jet norms and `∂̄` jet norms, linear in `‖w‖`, from those of the peak
  sections `peakSection_mul` and `peakSection_mul₂`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_mul₂_le`,
  `SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_peakSection_mul₂_le`), through
  `RescaledUnitaryCharts.exists_jetNorm_sum_smul_le_of_forall_jetNorm_le` and
  `RescaledUnitaryCharts.exists_dbarJetNorm_sum_smul_le_of_forall_dbarJetNorm_le`, in
  `LinearCombination.lean`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sum_quadraticPeakSection_le`,
  `RescaledUnitaryCharts.exists_jetNorm_sum_quadraticPeakSection_le_of_subset`,
  `RescaledUnitaryCharts.exists_jetNorm_sum_erase_quadraticPeakSection_le` and
  `RescaledUnitaryCharts.eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection`:
  the bounds and smoothness of sums `∑ x ∈ S, D.quadraticPeakSection k x (w x)` over sets of
  centres of polynomial counting, the counterparts of those of `affinePeakSection`. They apply
  the lemmas of `CentreSum.lean` for any family of sections with Gaussian bounds at each centre,
  such as `RescaledUnitaryCharts.exists_jetNorm_sum_le_of_forall_jetNorm_le`, to the bounds at
  one centre above.
* `RescaledUnitaryCharts.isAsymptoticallyHolomorphic_sum_quadraticPeakSection`: with coefficients
  of bounded norm, such sums form an asymptotically holomorphic sequence, by
  `RescaledUnitaryCharts.isAsymptoticallyHolomorphic_sum_of_forall_jetNorm_le`.
* `eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top`:
  for large `k`, the jet norms of `quadraticPeakSection k x w` and of its `∂̄` are `0` at the
  points at infinite rescaled extended distance from `x`. With it, the sum lemmas above have
  forms ending in `_of_rescaledEDist`, whose counting bounds, separations and nearness conditions
  are stated with `rescaledEDist` and which need no connectedness; the forms in `rescaledDist`
  hold on any `M` too, by the real-distance forms of the lemmas of `CentreSum.lean`.
  `exists_jetNorm_sum_quadraticPeakSection_le_of_subset`
  is stated in the extended distance only.

The jet bounds of `peakFunction_mul₂` come from those of `peakFunction_mul` through
`SymplecticGeometry.jetNormAt_coord_smul_le` and
`SymplecticGeometry.jetNormAt_modelDbar_coord_smul_le`, which add one coordinate factor.

The peak sections and their Gaussian bounds follow [Donaldson1996]. The library subtracts
quadratic peak sections as its corrections in two places: in the local step of Giroux's Lemma 14
[Giroux2017, Section B], in `Weinstein/Complement/Transversality/LocalCorrection.lean`, and in the
derivative step of the Lefschetz pencils [Donaldson1999], in
`Lefschetz/Transversality/Derivative/LocalCorrection.lean`. Giroux's own correction is a
combination of the linear peak sections only; the degree-two terms are the library's addition.
This file proves no transversality estimate: the estimates are applied in those two files.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Metric Bundle

namespace SymplecticGeometry

/-! ### A product of two coordinates times the cut-off Gaussian -/

section Function

variable {ι : Type*} [Fintype ι]

/-- The cut-off Gaussian times the product `z_i * z_j` of the complex coordinates of `StdSpace ι`
indexed by the unordered pair `e = s(i, j)`, the coordinates of
`(complexToRealEuclidean ι).symm z`. -/
noncomputable def peakFunction_mul₂ (k : ℕ) (e : Sym2 ι) (z : StdSpace ι) : ℂ :=
  (e.map ((complexToRealEuclidean ι).symm z : ι → ℂ)).mul * peakFunction k z

theorem peakFunction_mul₂_def (k : ℕ) (e : Sym2 ι) (z : StdSpace ι) :
    peakFunction_mul₂ k e z =
      (e.map ((complexToRealEuclidean ι).symm z : ι → ℂ)).mul * peakFunction k z :=
  (rfl)

/-- `peakFunction_mul₂ k s(i, j)` is the `i`-th coordinate times `peakFunction_mul k j`. -/
theorem peakFunction_mul₂_mk (k : ℕ) (i j : ι) :
    peakFunction_mul₂ k s(i, j) =
      fun z ↦ complexToRealEuclideanCoord ι i z • peakFunction_mul k j z := by
  ext z
  rw [peakFunction_mul₂_def, peakFunction_mul_def, complexToRealEuclideanCoord_apply,
    Sym2.map_mk, Sym2.mul_mk, smul_eq_mul, mul_assoc]

theorem contDiff_peakFunction_mul₂ {n : ℕ∞} (k : ℕ) (e : Sym2 ι) :
    ContDiff ℝ n (peakFunction_mul₂ k e) := by
  induction e using Sym2.ind with
  | mk i j =>
    rw [peakFunction_mul₂_mk]
    exact (complexToRealEuclideanCoord ι i).contDiff.smul (contDiff_peakFunction_mul k j)

/-- The support of `peakFunction_mul₂ k e` lies in the closed ball of radius `2 * k ^ (1 / 6)`,
for `k ≠ 0`. -/
theorem tsupport_peakFunction_mul₂_subset {k : ℕ} (hk : k ≠ 0) (e : Sym2 ι) :
    tsupport (peakFunction_mul₂ k e) ⊆ closedBall 0 (2 * (k : ℝ) ^ (1 / 6 : ℝ)) := by
  have : peakFunction_mul₂ k e =
      (fun z ↦ (e.map ((complexToRealEuclidean ι).symm z : ι → ℂ)).mul) * peakFunction k := by
    ext z
    rw [peakFunction_mul₂_def, Pi.mul_apply]
  rw [this]
  exact tsupport_mul_subset_right.trans (tsupport_peakFunction_subset hk)

/-- For every `ε > 0` and all large `k`, the support of `peakFunction_mul₂ k e` lies in the ball
of radius `ε * √k`, for every `e`. -/
theorem eventually_tsupport_peakFunction_mul₂_subset_ball {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ e : Sym2 ι,
      tsupport (peakFunction_mul₂ k e) ⊆ ball 0 (ε * √k) := by
  filter_upwards [Real.eventually_mul_rpow_one_sixth_lt_mul_sqrt 2 hε,
    Filter.eventually_ge_atTop 1] with k hk hk1 e
  exact (tsupport_peakFunction_mul₂_subset (by omega) e).trans (closedBall_subset_ball hk)

/-- The **uniform Gaussian jet bound** for the products of two coordinates times the cut-off
Gaussians: for every order `r` there are `C`, `N` and `c > 0` such that
`jetNormAt ℝ r (peakFunction_mul₂ k e) z ≤ C * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for all `k`,
`e` and `z`. -/
theorem exists_jetNormAt_peakFunction_mul₂_le (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ (k : ℕ) (e : Sym2 ι) (z : StdSpace ι),
      jetNormAt ℝ r (peakFunction_mul₂ k e) z ≤
        C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := exists_jetNormAt_peakFunction_mul_le (ι := ι) r
  refine ⟨2 ^ r * C, N + 1, c, hc, fun k e z ↦ ?_⟩
  induction e using Sym2.ind with
  | mk i j =>
    rw [peakFunction_mul₂_mk]
    exact jetNormAt_coord_smul_le (contDiff_peakFunction_mul k j).contDiffAt i (h k j z)

/-- The model `∂̄` of `z_i * z_j` times the cut-off Gaussian is smooth. -/
theorem contDiff_modelDbar_peakFunction_mul₂ {n : ℕ∞} (k : ℕ) (e : Sym2 ι) :
    ContDiff ℝ n (modelDbar (peakFunction_mul₂ k e)) :=
  contDiff_modelDbar (contDiff_peakFunction_mul₂ k e)

/-- The **model `∂̄` bound** for the products of two coordinates times the cut-off Gaussians: for
every order `r` there are `C`, `N` and `c > 0` such that
`jetNormAt ℝ r (modelDbar (peakFunction_mul₂ k e)) z` is at most
`C * k ^ (-1 / 2) * (1 + ‖z‖) ^ N * exp (-c * ‖z‖ ^ 2)` for all `k ≥ 1`, `e` and `z`. -/
theorem exists_jetNormAt_modelDbar_peakFunction_mul₂_le (r : ℕ) :
    ∃ C N, ∃ c > 0, ∀ k : ℕ, 1 ≤ k → ∀ (e : Sym2 ι) (z : StdSpace ι),
      jetNormAt ℝ r (modelDbar (peakFunction_mul₂ k e)) z ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨C, N, c, hc, h⟩ := exists_jetNormAt_modelDbar_peakFunction_mul_le (ι := ι) r
  refine ⟨2 ^ r * C, N + 1, c, hc, fun k hk e z ↦ ?_⟩
  induction e using Sym2.ind with
  | mk i j =>
    rw [peakFunction_mul₂_mk]
    exact (jetNormAt_modelDbar_coord_smul_le
      (.of_forall fun _ ↦
        ((contDiff_peakFunction_mul (n := 1) k j).differentiable one_ne_zero).differentiableAt)
      (contDiff_modelDbar_peakFunction_mul k j).contDiffAt i (h k hk j z)).trans_eq (by ring)

end Function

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

/-! ### The quadratic peak sections -/

/-- The peak section at `x` times the product `z_i * z_j` of two complex coordinates, for
`e = s(i, j)`: the section of `PowerBundle P k` extended by zero from `peakFunction_mul₂ k e` in
the chart `D.chart k x`. -/
noncomputable def peakSection_mul₂ (k : ℕ) (x : M) (e : Sym2 ι) : Π y, PowerBundle P k y :=
  D.sectionOfReading k x (peakFunction_mul₂ k e)

theorem peakSection_mul₂_def (k : ℕ) (x : M) (e : Sym2 ι) :
    D.peakSection_mul₂ k x e = D.sectionOfReading k x (peakFunction_mul₂ k e) :=
  (rfl)

/-- For `k₀ ≤ k`, the reading of `D.peakSection_mul₂ k x e` in the chart at `x` is
`peakFunction_mul₂ k e` on the ball of radius `ρ₀ * √k`. -/
theorem reading_peakSection_mul₂ {k : ℕ} (hk : k₀ ≤ k) (x : M) (e : Sym2 ι) :
    Set.EqOn (D.reading k x (D.peakSection_mul₂ k x e)) (peakFunction_mul₂ k e)
      (ball 0 (ρ₀ * √k)) :=
  D.reading_sectionOfReading hk x _

/-- The **quadratic peak section** at `x` with coefficients `w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)`:
`∑ i, w (.inl i) • D.peakSection_mul k x i + ∑ e, w (.inr e) • D.peakSection_mul₂ k x e`. -/
noncomputable def quadraticPeakSection (k : ℕ) (x : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    Π y, PowerBundle P k y :=
  ∑ i, w (.inl i) • D.peakSection_mul k x i + ∑ e, w (.inr e) • D.peakSection_mul₂ k x e

theorem quadraticPeakSection_def (k : ℕ) (x : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    D.quadraticPeakSection k x w =
      ∑ i, w (.inl i) • D.peakSection_mul k x i + ∑ e, w (.inr e) • D.peakSection_mul₂ k x e :=
  (rfl)

/-- The quadratic peak section with zero coefficients is the zero section. -/
@[simp]
theorem quadraticPeakSection_zero (k : ℕ) (x : M) :
    D.quadraticPeakSection k x (0 : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) = 0 := by
  simp [quadraticPeakSection_def]

/-- The quadratic peak section is additive in its coefficients. -/
theorem quadraticPeakSection_add (k : ℕ) (x : M) (w w' : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    D.quadraticPeakSection k x (w + w') =
      D.quadraticPeakSection k x w + D.quadraticPeakSection k x w' := by
  simp only [quadraticPeakSection_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- The quadratic peak section is homogeneous in its coefficients. -/
theorem quadraticPeakSection_smul (k : ℕ) (x : M) (c : ℂ) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    D.quadraticPeakSection k x (c • w) = c • D.quadraticPeakSection k x w := by
  simp only [quadraticPeakSection_def, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add,
    Finset.smul_sum]

/-- The quadratic peak section as a sum over `ι ⊕ Sym2 ι`: the coefficient `w (.inl i)`
multiplies `D.peakSection_mul k x i` and `w (.inr e)` multiplies `D.peakSection_mul₂ k x e`. -/
theorem quadraticPeakSection_eq_sum (k : ℕ) (x : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    D.quadraticPeakSection k x w =
      ∑ j : ι ⊕ Sym2 ι, w j • Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j := by
  simp [quadraticPeakSection_def, Fintype.sum_sum_type]

/-- For `k₀ ≤ k`, the reading of `D.quadraticPeakSection k x w` in the chart at `x` is
`quadraticPerturbation w` of the complex coordinates `(complexToRealEuclideanIsometry ι).symm z`
times the cut-off Gaussian, on the ball of radius `ρ₀ * √k`. -/
theorem reading_quadraticPeakSection {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
    Set.EqOn (D.reading k x (D.quadraticPeakSection k x w))
      (fun z ↦ quadraticPerturbation w ((complexToRealEuclideanIsometry ι).symm z) *
        peakFunction k z)
      (ball 0 (ρ₀ * √k)) := by
  intro z hz
  simp only [quadraticPeakSection_def, reading_add, reading_smul, reading_sum, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, D.reading_peakSection_mul hk x _ hz,
    D.reading_peakSection_mul₂ hk x _ hz, peakFunction_mul_def, peakFunction_mul₂_def,
    quadraticPerturbation_apply, complexToRealEuclideanIsometry_symm_apply,
    add_mul, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The reading of a section corrected by a quadratic peak section.** For `k₀ ≤ k` and `z` in
the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, near `z` the reading of
`s - D.quadraticPeakSection k x w` in the chart at `x` is `q - quadraticPerturbation w` of the
complex coordinates times the Gaussian `exp (-‖·‖ ^ 2 / 4)`, for `q` the quotient of the reading
of `s` by the cut-off Gaussian `peakFunction k`. -/
theorem reading_sub_quadraticPeakSection_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) :
    D.reading k x (s - D.quadraticPeakSection k x w) =ᶠ[𝓝 z]
      fun y ↦ (D.reading k x s y / peakFunction k y -
        quadraticPerturbation w ((complexToRealEuclideanIsometry ι).symm y)) *
          Real.exp (-‖y‖ ^ 2 / 4) :=
  D.reading_sub_eventuallyEq x s ((D.reading_quadraticPeakSection hk x w).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzρ))) hz6

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, near the complex
coordinates `(complexToRealEuclideanIsometry ι).symm z` of `z`, the reading of
`s - D.quadraticPeakSection k x w` divided by the cut-off Gaussian, in complex coordinates, is the
reading of `s` divided by the cut-off Gaussian, in complex coordinates, minus
`quadraticPerturbation w`. -/
theorem reading_sub_quadraticPeakSection_div_peakFunction_eventuallyEq {k : ℕ} (hk : k₀ ≤ k)
    (x : M) (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) :
    (fun v ↦ D.reading k x (s - D.quadraticPeakSection k x w)
        (complexToRealEuclideanIsometry ι v) /
        peakFunction k (complexToRealEuclideanIsometry ι v))
      =ᶠ[𝓝 ((complexToRealEuclideanIsometry ι).symm z)]
      fun v ↦ ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
        complexToRealEuclideanIsometry ι) v - quadraticPerturbation w v := by
  set e := complexToRealEuclideanIsometry ι
  have h1 := (D.reading_sub_quadraticPeakSection_eventuallyEq hk x s w hzρ hz6).comp_tendsto
    (e.continuous.tendsto' (e.symm z) z (by simp))
  have hm : e (e.symm z) ∈ ball (0 : StdSpace ι) ((k : ℝ) ^ (1 / 6 : ℝ)) := by
    rwa [e.apply_symm_apply, mem_ball_zero_iff]
  filter_upwards [h1, e.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)]
    with v hv hv1
  simp only [Function.comp_apply] at hv ⊢
  rw [hv, peakFunction_eqOn_ball k hv1,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  simp [e]

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, near `z` the reading
of `s - D.quadraticPeakSection k x w` divided by the Gaussian `exp (-‖·‖ ^ 2 / 4)` is the reading
of `s` divided by the cut-off Gaussian, minus `quadraticPerturbation w` of the complex
coordinates. -/
theorem reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) :
    (fun y ↦ D.reading k x (s - D.quadraticPeakSection k x w) y / (Real.exp (-‖y‖ ^ 2 / 4) : ℂ))
      =ᶠ[𝓝 z] fun y ↦ D.reading k x s y / peakFunction k y -
        quadraticPerturbation w ((complexToRealEuclideanIsometry ι).symm y) := by
  filter_upwards [D.reading_sub_quadraticPeakSection_eventuallyEq hk x s w hzρ hz6] with y hy
  rw [hy, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, if the reading of `s`
divided by the cut-off Gaussian is `C^n` at `z`, read in complex coordinates at
`(complexToRealEuclideanIsometry ι).symm z`, then the reading of
`s - D.quadraticPeakSection k x w` divided by the Gaussian `exp (-‖·‖ ^ 2 / 4)` is `C^n` at
`z`. -/
theorem contDiffAt_reading_sub_quadraticPeakSection_div_gaussian {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) {n : WithTop ℕ∞}
    (hs : ContDiffAt ℝ n ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z)) :
    ContDiffAt ℝ n (fun y ↦ D.reading k x (s - D.quadraticPeakSection k x w) y /
      (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z := by
  set e := complexToRealEuclideanIsometry ι
  have hq : ContDiffAt ℝ n (fun y ↦ D.reading k x s y / peakFunction k y) z := by
    have := hs.comp z e.symm.contDiff.contDiffAt
    simpa [Function.comp_def, e] using this
  exact (hq.sub (((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt.comp z
    e.symm.contDiff.contDiffAt)).congr_of_eventuallyEq
    (D.reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq hk x s w hzρ hz6)

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, if the reading of `s`
divided by the cut-off Gaussian, in complex coordinates, is `C^r` at
`v = (complexToRealEuclideanIsometry ι).symm z`, then the `r`-jet norm at `z` of the reading of
`s - D.quadraticPeakSection k x w` divided by the Gaussian `exp (-‖·‖ ^ 2 / 4)` is at most the
sum of the `r`-jet norms of that quotient and of `quadraticPerturbation w` at `v`. -/
theorem jetNormAt_reading_sub_quadraticPeakSection_div_gaussian_le {k : ℕ} (hk : k₀ ≤ k)
    (x : M) (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) {r : ℕ}
    (hs : ContDiffAt ℝ r ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z)) :
    jetNormAt ℝ r (fun y ↦ D.reading k x (s - D.quadraticPeakSection k x w) y /
        (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z ≤
      jetNormAt ℝ r ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
          complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z) +
        jetNormAt ℝ r (quadraticPerturbation w) ((complexToRealEuclideanIsometry ι).symm z) := by
  rw [jetNormAt_congr_of_eventuallyEq r
    (D.reading_sub_quadraticPeakSection_div_gaussian_eventuallyEq hk x s w hzρ hz6)]
  set e := complexToRealEuclideanIsometry ι
  set g := (fun y ↦ D.reading k x s y / peakFunction k y) ∘ e
  -- The quotient minus `quadraticPerturbation w`, read in the real coordinates.
  have hΦ : (fun y ↦ D.reading k x s y / peakFunction k y - quadraticPerturbation w (e.symm y)) =
      fun y ↦ (g ∘ e.symm) y - (quadraticPerturbation w ∘ e.symm) y := by
    funext y
    simp [g, e]
  rw [hΦ, ← jetNormAt_comp_linearIsometryEquiv e.symm r g,
    ← jetNormAt_comp_linearIsometryEquiv e.symm r (quadraticPerturbation w)]
  exact jetNormAt_sub_le (hs.comp z e.symm.contDiff.contDiffAt)
    ((((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt).comp z
      e.symm.contDiff.contDiffAt)

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, if the reading of `s`
divided by the cut-off Gaussian is `C^n` at `z`, read in complex coordinates at
`(complexToRealEuclideanIsometry ι).symm z`, then the reading of
`s - D.quadraticPeakSection k x w` is `C^n` at `z`. -/
theorem contDiffAt_reading_sub_quadraticPeakSection {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) {n : WithTop ℕ∞}
    (hs : ContDiffAt ℝ n ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z)) :
    ContDiffAt ℝ n (D.reading k x (s - D.quadraticPeakSection k x w)) z := by
  -- The reading is its quotient by the Gaussian, times the Gaussian.
  have hG : D.reading k x (s - D.quadraticPeakSection k x w) = fun y ↦
      D.reading k x (s - D.quadraticPeakSection k x w) y / (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) *
        (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) :=
    funext fun y ↦ (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')).symm
  rw [hG]
  exact (D.contDiffAt_reading_sub_quadraticPeakSection_div_gaussian hk x s w hzρ hz6 hs).mul
    contDiff_ofReal_gaussian.contDiffAt

/-- For `k₀ ≤ k` and `z` in the balls of radii `ρ₀ * √k` and `k ^ (1 / 6)`, if the reading of `s`
divided by the cut-off Gaussian, in complex coordinates, is `C^r` at
`v = (complexToRealEuclideanIsometry ι).symm z`, then the `r`-jet norm of the reading of
`s - D.quadraticPeakSection k x w` at `z` is at most `2 ^ r` times the sum of the `r`-jet norms
of that quotient and of `quadraticPerturbation w` at `v`, times the `r`-jet norm of the Gaussian
`exp (-‖·‖ ^ 2 / 4)` at `z`. -/
theorem jetNormAt_reading_sub_quadraticPeakSection_le {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)) {z : StdSpace ι}
    (hzρ : ‖z‖ < ρ₀ * √k) (hz6 : ‖z‖ < (k : ℝ) ^ (1 / 6 : ℝ)) {r : ℕ}
    (hs : ContDiffAt ℝ r ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
      complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z)) :
    jetNormAt ℝ r (D.reading k x (s - D.quadraticPeakSection k x w)) z ≤
      2 ^ r * (jetNormAt ℝ r ((fun y ↦ D.reading k x s y / peakFunction k y) ∘
          complexToRealEuclideanIsometry ι) ((complexToRealEuclideanIsometry ι).symm z) +
        jetNormAt ℝ r (quadraticPerturbation w) ((complexToRealEuclideanIsometry ι).symm z)) *
        jetNormAt ℝ r (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z := by
  -- The reading is its quotient by the Gaussian, times the Gaussian.
  have hG : D.reading k x (s - D.quadraticPeakSection k x w) = fun y ↦
      D.reading k x (s - D.quadraticPeakSection k x w) y / (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) *
        (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) :=
    funext fun y ↦ (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')).symm
  rw [hG]
  refine (jetNormAt_fun_mul_le
    (D.contDiffAt_reading_sub_quadraticPeakSection_div_gaussian hk x s w hzρ hz6 hs)
    contDiff_ofReal_gaussian.contDiffAt).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (D.jetNormAt_reading_sub_quadraticPeakSection_div_gaussian_le hk x s w hzρ hz6 hs)
    (by positivity)) (jetNormAt_nonneg _ _ _)

/-! ### Smoothness of the readings -/

/-- On a Hausdorff boundaryless manifold with `ρ₀ > 0`, for large `k`, at every point `y`, the
reading and the `∂̄` reading in the chart at `y` of `D.peakSection_mul₂ k x e` are smooth at `0`,
for every `x` and `e`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_peakSection_mul₂ [T2Space M]
    [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (e : Sym2 ι),
      ContDiffAt ℝ ∞ (D.reading k y (D.peakSection_mul₂ k x e)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (D.peakSection_mul₂ k x e)) 0 := by
  filter_upwards [Filter.eventually_ge_atTop k₀,
    eventually_tsupport_peakFunction_mul₂_subset_ball (ι := ι) hρ₀] with k hk hf x y e
  exact D.contDiffAt_reading_and_dbarReading_sectionOfReading hk x (hf e)
    (contDiff_peakFunction_mul₂ k e).contDiffOn y

/-- On a Hausdorff boundaryless manifold with `ρ₀ > 0`, for large `k`, the peak sections
`D.peakSection_mul k x i` and `D.peakSection_mul₂ k x e`, indexed together by `ι ⊕ Sym2 ι`, have
smooth readings and `∂̄` readings at `0` in the chart at every point `y`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ [T2Space M]
    [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (j : ι ⊕ Sym2 ι),
      ContDiffAt ℝ ∞
          (D.reading k y (Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j)) 0 ∧
        ContDiffAt ℝ ∞
          (D.dbarReading k y (Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j)) 0 := by
  filter_upwards [D.eventually_contDiffAt_reading_and_dbarReading_peakSection_mul hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_peakSection_mul₂ hρ₀] with k h₁ h₂ x y j
  cases j
  exacts [h₁ x y _, h₂ x y _]

/-- On a Hausdorff boundaryless manifold with `ρ₀ > 0`, for large `k`, at every point `y`, the
reading and the `∂̄` reading in the chart at `y` of `D.quadraticPeakSection k x w` are smooth at
`0`, for every centre `x` and all coefficients `w`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection [T2Space M]
    [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x y : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)),
      ContDiffAt ℝ ∞ (D.reading k y (D.quadraticPeakSection k x w)) 0 ∧
        ContDiffAt ℝ ∞ (D.dbarReading k y (D.quadraticPeakSection k x w)) 0 := by
  filter_upwards [D.eventually_contDiffAt_reading_and_dbarReading_sum_smul
    (D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀)] with k h x y w
  rw [quadraticPeakSection_eq_sum]
  exact h x y w

/-- On a Hausdorff boundaryless manifold with `ρ₀ > 0`, for large `k`, at every point `y`, the
reading and the `∂̄` reading in the chart at `y` of a finite sum of quadratic peak sections
`∑ x ∈ S, D.quadraticPeakSection k x (w x)` are smooth at `0`. -/
theorem eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection [T2Space M]
    [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) (y : M),
        ContDiffAt ℝ ∞ (D.reading k y (∑ x ∈ S, D.quadraticPeakSection k x (w x))) 0 ∧
          ContDiffAt ℝ ∞ (D.dbarReading k y (∑ x ∈ S, D.quadraticPeakSection k x (w x))) 0 :=
  D.eventually_contDiffAt_reading_and_dbarReading_sum
    (D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀)

/-! ### The estimates -/

section RiemannianEDist

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Gaussian decay of the peak sections times two coordinates.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_le`, for every order `r`
there are `C`, `N` and `c > 0` such that for large `k`, all points `x` and `y`, the `r`-jet norm
at `y` of `D.peakSection_mul₂ k x e` is at most `C * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the
rescaled distance `√(2π k) · d_g(x, y)`. -/
theorem exists_jetNorm_peakSection_mul₂_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ)
    (e : Sym2 ι) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.jetNorm k r (D.peakSection_mul₂ k x e) y ≤
        C * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2) :=
  let ⟨A, N, c, hc, h⟩ := exists_jetNormAt_peakFunction_mul₂_le (ι := ι) r
  D.exists_jetNorm_sectionOfReading_le hg hJ hα hρ₀ r
    (.of_forall fun k ↦ contDiff_peakFunction_mul₂ k e)
    (fun _ hε ↦ (eventually_tsupport_peakFunction_mul₂_subset_ball hε).mono fun _ h ↦ h e)
    ⟨A, N, c, hc, .of_forall fun k ↦ h k e⟩

/-- **Gaussian decay of `∂̄` of the peak sections times two coordinates.** Under the hypotheses
of `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_le`, for every order `r`
there are `C`, `N` and `c > 0` such that for large `k`, all points `x` and `y`, the `r`-jet norm
at `y` of `∂̄` of `D.peakSection_mul₂ k x e` is at most
`C * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the rescaled distance
`√(2π k) · d_g(x, y)`. -/
theorem exists_dbarJetNorm_peakSection_mul₂_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ)
    (e : Sym2 ι) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ x y : M,
      D.dbarJetNorm k r (D.peakSection_mul₂ k x e) y ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
          Real.exp (-c * rescaledDist I k x y ^ 2) :=
  let ⟨A, N, c, hc, h⟩ := exists_jetNormAt_peakFunction_mul₂_le (ι := ι) (r + 1)
  let ⟨A', N', c', hc', h'⟩ := exists_jetNormAt_modelDbar_peakFunction_mul₂_le (ι := ι) r
  D.exists_dbarJetNorm_sectionOfReading_le hg hJ hα hρ₀ r
    (.of_forall fun k ↦ contDiff_peakFunction_mul₂ k e)
    (fun _ hε ↦ (eventually_tsupport_peakFunction_mul₂_subset_ball hε).mono fun _ h ↦ h e)
    ⟨A, N, c, hc, .of_forall fun k ↦ h k e⟩
    ⟨A', N', c', hc', Filter.eventually_ge_atTop 1 |>.mono fun k hk ↦ h' k hk e⟩

/-- **Gaussian decay of the quadratic peak sections, linear in the coefficients.** Under the
hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_le`, for every
order `r` there are `C`, `N` and `c > 0` such that for large `k`, all points `x` and `y` and all
coefficients `w`, the `r`-jet norm at `y` of `D.quadraticPeakSection k x w` is at most
`C * ‖w‖ * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the rescaled distance
`√(2π k) · d_g(x, y)`. -/
theorem exists_jetNorm_quadraticPeakSection_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x y : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)),
        D.jetNorm k r (D.quadraticPeakSection k x w) y ≤
          C * ‖w‖ * (1 + rescaledDist I k x y) ^ N *
            Real.exp (-c * rescaledDist I k x y ^ 2) := by
  simp only [quadraticPeakSection_eq_sum]
  refine D.exists_jetNorm_sum_smul_le_of_forall_jetNorm_le
    ((D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀).mono
      fun _ h x y j ↦ (h x y j).1) ?_
  rintro (i | e)
  exacts [D.exists_jetNorm_peakSection_mul_le hg hJ hα hρ₀ r i,
    D.exists_jetNorm_peakSection_mul₂_le hg hJ hα hρ₀ r e]

/-- **Gaussian decay of `∂̄` of the quadratic peak sections, linear in the coefficients.** Under
the hypotheses of `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_le`, for
every order `r` there are `C`, `N` and `c > 0` such that for large `k`, all points `x` and `y`
and all coefficients `w`, the `r`-jet norm at `y` of `∂̄` of `D.quadraticPeakSection k x w` is at
most `C * ‖w‖ * k ^ (-1 / 2) * (1 + d) ^ N * exp (-c * d ^ 2)`, for `d` the rescaled distance
`√(2π k) · d_g(x, y)`. -/
theorem exists_dbarJetNorm_quadraticPeakSection_le [T2Space M] [I.Boundaryless]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x y : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)),
        D.dbarJetNorm k r (D.quadraticPeakSection k x w) y ≤
          C * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k x y) ^ N *
            Real.exp (-c * rescaledDist I k x y ^ 2) := by
  simp only [quadraticPeakSection_eq_sum]
  refine D.exists_dbarJetNorm_sum_smul_le_of_forall_dbarJetNorm_le
    (D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀) ?_
  rintro (i | e)
  exacts [D.exists_dbarJetNorm_peakSection_mul_le hg hJ hα hρ₀ r i,
    D.exists_dbarJetNorm_peakSection_mul₂_le hg hJ hα hρ₀ r e]

/-! ### Sums of quadratic peak sections -/

/-- **Quadratic peak sections vanish at infinite distance.** On a Hausdorff boundaryless manifold
with `ρ₀ > 0`, for large `k`, the `r`-jet norms at `y` of `D.quadraticPeakSection k x w` and of
its `∂̄` are `0`, for every order `r`, whenever `y` is at infinite rescaled extended distance from
`x`: the peak sections at `x` vanish off the image of a chart ball at `x`, whose points are all at
finite distance from `x`. -/
theorem eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top
    [T2Space M] [I.Boundaryless] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (r : ℕ) (x y : M) (w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)),
      rescaledEDist I k x y = ⊤ →
        D.jetNorm k r (D.quadraticPeakSection k x w) y = 0 ∧
          D.dbarJetNorm k r (D.quadraticPeakSection k x w) y = 0 := by
  filter_upwards [Filter.eventually_ge_atTop k₀,
    eventually_tsupport_peakFunction_mul_subset_ball (ι := ι) hρ₀,
    eventually_tsupport_peakFunction_mul₂_subset_ball (ι := ι) hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀]
    with k hk h₁ h₂ hs r x y w hxy
  have hj (j : ι ⊕ Sym2 ι) :
      D.jetNorm k r (Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j) y = 0 ∧
        D.dbarJetNorm k r (Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j) y =
          0 := by
    cases j with
    | inl i =>
      rw [Sum.elim_inl, peakSection_mul_def]
      exact ⟨D.jetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top hk r (h₁ i) hxy,
        D.dbarJetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top hk r (h₁ i) hxy⟩
    | inr e =>
      rw [Sum.elim_inr, peakSection_mul₂_def]
      exact ⟨D.jetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top hk r (h₂ e) hxy,
        D.dbarJetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top hk r (h₂ e) hxy⟩
  rw [quadraticPeakSection_eq_sum]
  exact ⟨D.jetNorm_sum_smul_eq_zero (fun j ↦ (hs x y j).1) (fun j ↦ (hj j).1) w,
    D.dbarJetNorm_sum_smul_eq_zero (hs x y) (fun j ↦ (hj j).2) w⟩

/-- **Sums of quadratic peak sections over a set of polynomial counting, in the
extended distance.** Let `M` be Hausdorff and boundaryless, with a metric whose inner product is
`⟪u, w⟫ = σ(u, J w)`. For every counting constant `C₀`, exponent `m` and order `r` there are `C`
and `c > 0` such that for large `k` the following holds. Let `y` be a point and `S` a finite set
of centres such that for every `ρ ≥ 0` at most `C₀ * (1 + ρ) ^ m` of them lie at rescaled
extended distance at most `ρ` from `y`, and let `w x` be coefficients of norm at most `δ` on `S`.
Then for `t = ∑ x ∈ S, quadraticPeakSection k x (w x)`:
* the `r`-jet norm of `t` at `y` is at most `C * δ`;
* the `r`-jet norm of `∂̄ t` at `y` is at most `C * δ * k ^ (-1 / 2)`;
* for every `R ≥ 0`, the `r`-jet norm at `y` of the part of the sum over the centres at rescaled
  extended distance at least `R` from `y` is at most `C * δ * exp (-c * R ^ 2)`.

The manifold need not be connected. -/
theorem exists_jetNorm_sum_quadraticPeakSection_le_of_rescaledEDist [T2Space M] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (C₀ : ℝ) (m r : ℕ) :
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      ∀ (δ : ℝ) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)), 0 ≤ δ → (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤ C * δ ∧
        D.dbarJetNorm k r (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤
          C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ∀ R : ℝ, 0 ≤ R →
          D.jetNorm k r (∑ x ∈ S with ENNReal.ofReal R ≤ rescaledEDist I k x y,
            D.quadraticPeakSection k x (w x)) y ≤ C * δ * Real.exp (-c * R ^ 2) :=
  D.exists_jetNorm_sum_le_of_forall_jetNorm_le
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    (D.exists_dbarJetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).2)
    (D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀) C₀ m

/-- **Sums of quadratic peak sections over a set of polynomial counting.** Let `M`
be Hausdorff and boundaryless, with a metric whose inner product is
`⟪u, w⟫ = σ(u, J w)`. For every counting constant `C₀`, exponent `m` and order `r` there are `C`
and `c > 0` such that for large `k` the following holds. Let `y` be a point and `S` a finite set
of centres such that for every `ρ ≥ 0` at most `C₀ * (1 + ρ) ^ m` of them lie at rescaled
distance at most `ρ` from `y`, and let `w x` be coefficients of norm at most `δ` on `S`. Then for
`t = ∑ x ∈ S, quadraticPeakSection k x (w x)`:
* the `r`-jet norm of `t` at `y` is at most `C * δ`;
* the `r`-jet norm of `∂̄ t` at `y` is at most `C * δ * k ^ (-1 / 2)`;
* for every `R ≥ 0`, the `r`-jet norm at `y` of the part of the sum over the centres at rescaled
  distance at least `R` from `y` is at most `C * δ * exp (-c * R ^ 2)`. -/
theorem exists_jetNorm_sum_quadraticPeakSection_le [T2Space M] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (C₀ : ℝ) (m r : ℕ) :
    ∃ C : ℝ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ → ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤
        C₀ * (1 + ρ) ^ m) →
      ∀ (δ : ℝ) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)), 0 ≤ δ → (∀ x ∈ S, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤ C * δ ∧
        D.dbarJetNorm k r (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤
          C * δ * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ∀ R : ℝ, 0 ≤ R →
          D.jetNorm k r (∑ x ∈ S with R ≤ rescaledDist I k x y,
            D.quadraticPeakSection k x (w x)) y ≤ C * δ * Real.exp (-c * R ^ 2) :=
  D.exists_jetNorm_sum_le_of_forall_jetNorm_le_of_rescaledDist
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    (D.exists_dbarJetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).2)
    (D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀) C₀ m

/-- **Uniform jet bounds for sums of quadratic peak sections over subsets.** Let `M` be Hausdorff
and boundaryless, with a metric whose inner product is `⟪u, w⟫ = σ(u, J w)`. For every counting
constant `C₀`, exponent `m` and order `r` there is `B` such that for large `k` the following
holds. Let `S` be a finite set of centres such that, for every point `y` and every `ρ ≥ 0`, at
most `C₀ * (1 + ρ) ^ m` of them lie at rescaled extended distance at most `ρ` from `y`. Then for
every `U ⊆ S`, all coefficients `w x` of norm at most `1` on `U` and every point `y`, the sum
`t = ∑ x ∈ U, quadraticPeakSection k x (w x)` has `r`-jet norm at most `B` at `y`, and `∂̄ t` has
`r`-jet norm at most `B * k ^ (-1 / 2)` at `y`. The manifold need not be connected. -/
theorem exists_jetNorm_sum_quadraticPeakSection_le_of_subset [T2Space M] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (C₀ : ℝ) (m r : ℕ) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ S : Finset M,
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      ∀ U ⊆ S, ∀ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ U, ‖w x‖ ≤ 1) → ∀ y : M,
        D.jetNorm k r (∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤ B ∧
          D.dbarJetNorm k r (∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤
            B * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  D.exists_jetNorm_sum_le_of_subset_of_forall_jetNorm_le
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    (D.exists_dbarJetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).2)
    (D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀) C₀ m


/-- **Quadratic peak sections at the other centres of a separated set, in the extended
distance.** Let `M` be Hausdorff and boundaryless, with the metric `σ(·, J ·)`. For every counting
constant `C₀`, exponent `m`, order `r` and radius `a` there are `C` and `c > 0` such that for all
large `k`: let `T` be a finite set of centres with at most `C₀ * (1 + ρ) ^ m` points at rescaled
extended distance at most `ρ` from any point, for every `ρ ≥ 0`, whose distinct points are at
rescaled extended distance at least `R ≥ 0`. Then for `x ∈ T`, every point `y` at rescaled
extended distance at most `a` from `x` and coefficients `w` of norm at most `δ ≥ 0` on `T`, the
`r`-jet norm at `y` of the sum of `D.quadraticPeakSection k x' (w x')` over `x' ∈ T.erase x` is
at most `C * δ * exp (-c * R ^ 2)`. The manifold need not be connected. -/
theorem exists_jetNorm_sum_erase_quadraticPeakSection_le_of_rescaledEDist [T2Space M]
    [I.Boundaryless] [DecidableEq M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (C₀ : ℝ) (m r : ℕ)
    (a : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((T.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
          C₀ * (1 + ρ) ^ m) →
      (T : Set M).Pairwise (fun x x' ↦ ENNReal.ofReal R ≤ rescaledEDist I k x x') →
      ∀ x ∈ T, ∀ y : M, rescaledEDist I k x y ≤ ENNReal.ofReal a →
      ∀ (δ : ℝ) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)), 0 ≤ δ → (∀ x ∈ T, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x' ∈ T.erase x, D.quadraticPeakSection k x' (w x')) y ≤
          C * δ * Real.exp (-c * R ^ 2) :=
  D.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    ((D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀).mono
      fun _ h x y w ↦ (h x y w).1) C₀ m a

/-- **Quadratic peak sections at the other centres of a separated set.** Let `M` be
Hausdorff and boundaryless, with the metric `σ(·, J ·)`. For every counting
constant `C₀`, exponent `m`, order `r` and radius `a` there are `C` and `c > 0` such that for all
large `k`: let `T` be a finite set of centres with at most `C₀ * (1 + ρ) ^ m` points at rescaled
distance at most `ρ` from any point, for every `ρ ≥ 0`, whose distinct points are at rescaled
distance at least `R ≥ 0`. Then for `x ∈ T`, every point `y` at rescaled distance at most `a`
from `x` and coefficients `w` of norm at most `δ ≥ 0` on `T`, the `r`-jet norm at `y` of the sum
of `D.quadraticPeakSection k x' (w x')` over `x' ∈ T.erase x` is at most
`C * δ * exp (-c * R ^ 2)`. The manifold need not be connected. -/
theorem exists_jetNorm_sum_erase_quadraticPeakSection_le [T2Space M] [I.Boundaryless]
    [DecidableEq M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (C₀ : ℝ) (m r : ℕ)
    (a : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
      (T : Set M).Pairwise (fun x x' ↦ R ≤ rescaledDist I k x x') →
      ∀ x ∈ T, ∀ y : M, rescaledDist I k x y ≤ a →
      ∀ (δ : ℝ) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)), 0 ≤ δ → (∀ x ∈ T, ‖w x‖ ≤ δ) →
        D.jetNorm k r (∑ x' ∈ T.erase x, D.quadraticPeakSection k x' (w x')) y ≤
          C * δ * Real.exp (-c * R ^ 2) :=
  D.exists_jetNorm_sum_erase_le_of_forall_jetNorm_le_of_rescaledDist
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀ r)
    ((eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    ((D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀).mono
      fun _ h x y w ↦ (h x y w).1) C₀ m a

/-- **Sums of quadratic peak sections are asymptotically holomorphic, in the extended
distance.** Let `M` be Hausdorff and boundaryless, with a metric whose inner product is
`⟪u, w⟫ = σ(u, J w)`. For finite sets `S k` of centres with at most `C₀ * (1 + ρ) ^ m` points at
rescaled extended distance at most `ρ` from any point, and coefficients `w k x` of norm at most
`δ` on `S k`, both for large `k`, the sequence of sections
`Σ_{x ∈ S k} D.quadraticPeakSection k x (w k x)` is asymptotically holomorphic. The manifold
need not be connected. -/
theorem isAsymptoticallyHolomorphic_sum_quadraticPeakSection_of_rescaledEDist [T2Space M]
    [I.Boundaryless] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {C₀ δ : ℝ} {m : ℕ}
    (S : ℕ → Finset M) (w : ℕ → M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) (hδ : 0 ≤ δ)
    (hS : ∀ᶠ k in Filter.atTop, ∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
      (((S k).filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤
        C₀ * (1 + ρ) ^ m)
    (hw : ∀ᶠ k in Filter.atTop, ∀ x ∈ S k, ‖w k x‖ ≤ δ) :
    D.IsAsymptoticallyHolomorphic fun k ↦ ∑ x ∈ S k, D.quadraticPeakSection k x (w k x) :=
  D.isAsymptoticallyHolomorphic_sum_of_forall_jetNorm_le
    (D.exists_jetNorm_quadraticPeakSection_le hg hJ hα hρ₀)
    (D.exists_dbarJetNorm_quadraticPeakSection_le hg hJ hα hρ₀)
    (fun r ↦
      (eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).1)
    (fun r ↦
      (eventually_jetNorm_and_dbarJetNorm_quadraticPeakSection_eq_zero_of_rescaledEDist_eq_top D
        hρ₀).mono fun _ h x y w hxy ↦ (h r x y w hxy).2)
    (D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀) S w hδ hS hw

/-- **Sums of quadratic peak sections are asymptotically holomorphic.** Let `M` be
Hausdorff and boundaryless, with a metric whose inner product is
`⟪u, w⟫ = σ(u, J w)`. For finite sets `S k` of centres with at most `C₀ * (1 + ρ) ^ m` points at
rescaled distance at most `ρ` from any point, and coefficients `w k x` of norm at most `δ` on
`S k`, both for large `k`, the sequence of sections
`Σ_{x ∈ S k} D.quadraticPeakSection k x (w k x)` is asymptotically holomorphic. -/
theorem isAsymptoticallyHolomorphic_sum_quadraticPeakSection [T2Space M] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {C₀ δ : ℝ} {m : ℕ}
    (S : ℕ → Finset M) (w : ℕ → M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) (hδ : 0 ≤ δ)
    (hS : ∀ᶠ k in Filter.atTop, ∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
      (((S k).filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m)
    (hw : ∀ᶠ k in Filter.atTop, ∀ x ∈ S k, ‖w k x‖ ≤ δ) :
    D.IsAsymptoticallyHolomorphic fun k ↦ ∑ x ∈ S k, D.quadraticPeakSection k x (w k x) :=
  D.isAsymptoticallyHolomorphic_sum_quadraticPeakSection_of_rescaledEDist hg hJ hα hρ₀ S w hδ
    (hS.mono fun _ h y ↦ card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le (h y))
    hw

end RiemannianEDist

end RescaledUnitaryCharts

end SymplecticGeometry

end

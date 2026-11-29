/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import SymplecticGeometry.Analysis.SpecialFunctions.Gaussian.Basic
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
cut-off Gaussian, and it has the bounds of `affinePeakSection` at one centre, with the same
proofs: the Gaussian decay of its jet norms and `∂̄` jet norms in the rescaled distance, with a
factor `‖w‖`, and `k ^ (-1 / 2)` for `∂̄`.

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
  Gaussian.
* `RescaledUnitaryCharts.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection`:
  for large `k` its readings and `∂̄` readings are smooth.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_quadraticPeakSection_le`,
  `SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_quadraticPeakSection_le`: the
  Gaussian decay of its jet norms and `∂̄` jet norms, linear in `‖w‖`, from those of the peak
  sections `peakSection_mul` and `peakSection_mul₂`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_peakSection_mul₂_le`,
  `SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_peakSection_mul₂_le`).

The proofs follow those of `SymplecticGeometry.exists_jetNormAt_peakFunction_mul_le`,
`SymplecticGeometry.exists_jetNormAt_modelDbar_peakFunction_mul_le`,
`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_affinePeakSection_le` and
`SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_affinePeakSection_le`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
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
  | h i j =>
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
  | h i j =>
    set L := complexToRealEuclideanCoord ι i
    rw [peakFunction_mul₂_mk]
    refine (jetNormAt_fun_smul_le L.contDiff.contDiffAt
      (contDiff_peakFunction_mul k j).contDiffAt).trans ?_
    calc (2 : ℝ) ^ r * jetNormAt ℝ r L z * jetNormAt ℝ r (peakFunction_mul k j) z
        ≤ 2 ^ r * (1 + ‖z‖) * (C * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (jetNormAt_continuousLinearMap_le_one_add_norm
            (norm_complexToRealEuclideanCoord_le i) r z) (by positivity)) (h k j z)
            (jetNormAt_nonneg _ _ _) (by positivity)
      _ = _ := by ring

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
  | h i j =>
    set L := complexToRealEuclideanCoord ι i
    have hEq : modelDbar (peakFunction_mul₂ k s(i, j)) =
        fun z ↦ L z • modelDbar (peakFunction_mul k j) z := by
      ext z : 1
      have hf : peakFunction_mul₂ k s(i, j) =
          fun y ↦ (complexToRealEuclidean ι).symm y i * peakFunction_mul k j y := by
        rw [peakFunction_mul₂_mk]
        simp only [complexToRealEuclideanCoord_apply, smul_eq_mul]
      rw [hf, modelDbar_coord_mul
        ((contDiff_peakFunction_mul (n := 1) k j).differentiable one_ne_zero z),
        complexToRealEuclideanCoord_apply]
    rw [hEq]
    refine (jetNormAt_fun_smul_le L.contDiff.contDiffAt
      (contDiff_modelDbar_peakFunction_mul (n := r) k j).contDiffAt).trans ?_
    calc (2 : ℝ) ^ r * jetNormAt ℝ r L z * jetNormAt ℝ r (modelDbar (peakFunction_mul k j)) z
        ≤ 2 ^ r * (1 + ‖z‖) *
            (C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖z‖) ^ N * Real.exp (-c * ‖z‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (jetNormAt_continuousLinearMap_le_one_add_norm
            (norm_complexToRealEuclideanCoord_le i) r z) (by positivity)) (h k hk j z)
            (jetNormAt_nonneg _ _ _) (by positivity)
      _ = _ := by ring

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
  filter_upwards [D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀]
    with k h x y w
  rw [quadraticPeakSection_eq_sum]
  exact D.contDiffAt_reading_and_dbarReading_sum fun j _ ↦
    D.contDiffAt_reading_and_dbarReading_const_smul (h x y j) (w j)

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
  have hb : ∀ j : ι ⊕ Sym2 ι, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ p : M × M,
      D.jetNorm k r (Sum.elim (D.peakSection_mul k p.1) (D.peakSection_mul₂ k p.1) j) p.2 ≤
        C * 1 * (1 + rescaledDist I k p.1 p.2) ^ N *
          Real.exp (-c * rescaledDist I k p.1 p.2 ^ 2) := by
    rintro (i | e)
    · obtain ⟨C, N, c, hc, h⟩ := D.exists_jetNorm_peakSection_mul_le hg hJ hα hρ₀ r i
      exact ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
    · obtain ⟨C, N, c, hc, h⟩ := D.exists_jetNorm_peakSection_mul₂_le hg hJ hα hρ₀ r e
      exact ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
  obtain ⟨C, -, N, c, hc, h⟩ := Real.exists_forall_le_one_add_pow_mul_exp_neg_mul_sq
    (w := fun _ _ ↦ 1) (fun k (p : M × M) ↦ rescaledDist_nonneg I k p.1 p.2)
    (fun _ _ ↦ zero_le_one) hb
  refine ⟨C * Fintype.card (ι ⊕ Sym2 ι), N, c, hc, ?_⟩
  filter_upwards [h, D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀]
    with k h hs x y w
  set W := (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2)
  rw [quadraticPeakSection_eq_sum]
  refine (D.jetNorm_sum_le fun j _ ↦ ?_).trans ?_
  · rw [reading_smul]
    exact ((hs x y j).1.of_le (m := r) (by simp)).const_smul (w j)
  · calc ∑ j : ι ⊕ Sym2 ι, D.jetNorm k r
            (w j • Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j) y
        ≤ ∑ _j : ι ⊕ Sym2 ι, ‖w‖ * (C * W) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [jetNorm_smul]
          exact mul_le_mul (PiLp.norm_apply_le w j) ((h j (x, y)).trans_eq (by ring))
            (D.jetNorm_nonneg _ _ _ _) (norm_nonneg _)
      _ = C * Fintype.card (ι ⊕ Sym2 ι) * ‖w‖ * W := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by simp only [W]; ring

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
  have hb : ∀ j : ι ⊕ Sym2 ι, ∃ C : ℝ, ∃ N : ℕ, ∃ c > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ p : M × M,
      D.dbarJetNorm k r (Sum.elim (D.peakSection_mul k p.1) (D.peakSection_mul₂ k p.1) j) p.2 ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * (1 + rescaledDist I k p.1 p.2) ^ N *
          Real.exp (-c * rescaledDist I k p.1 p.2 ^ 2) := by
    rintro (i | e)
    · obtain ⟨C, N, c, hc, h⟩ := D.exists_dbarJetNorm_peakSection_mul_le hg hJ hα hρ₀ r i
      exact ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
    · obtain ⟨C, N, c, hc, h⟩ := D.exists_dbarJetNorm_peakSection_mul₂_le hg hJ hα hρ₀ r e
      exact ⟨C, N, c, hc, h.mono fun k h p ↦ by simpa using h p.1 p.2⟩
  obtain ⟨C, -, N, c, hc, h⟩ := Real.exists_forall_le_one_add_pow_mul_exp_neg_mul_sq
    (w := fun _ (k : ℕ) ↦ (k : ℝ) ^ (-1 / 2 : ℝ))
    (fun k (p : M × M) ↦ rescaledDist_nonneg I k p.1 p.2) (fun _ _ ↦ by positivity) hb
  refine ⟨C * Fintype.card (ι ⊕ Sym2 ι), N, c, hc, ?_⟩
  filter_upwards [h, D.eventually_contDiffAt_reading_and_dbarReading_elim_peakSection_mul₂ hρ₀]
    with k h hs x y w
  set W := (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2)
  rw [quadraticPeakSection_eq_sum]
  refine (D.dbarJetNorm_sum_le (fun j _ ↦ ?_) (fun j _ ↦ ?_)).trans ?_
  · rw [reading_smul]
    exact ((hs x y j).1.eventually_differentiableAt (by exact_mod_cast le_top)).mono
      fun z hz ↦ hz.const_smul _
  · rw [funext (D.dbarReading_smul k y (w j) _)]
    exact ((hs x y j).2.of_le (m := r) (by simp)).const_smul (w j)
  · calc ∑ j : ι ⊕ Sym2 ι, D.dbarJetNorm k r
            (w j • Sum.elim (D.peakSection_mul k x) (D.peakSection_mul₂ k x) j) y
        ≤ ∑ _j : ι ⊕ Sym2 ι, ‖w‖ * (C * (k : ℝ) ^ (-1 / 2 : ℝ) * W) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [dbarJetNorm_smul]
          exact mul_le_mul (PiLp.norm_apply_le w j) ((h j (x, y)).trans_eq (by ring))
            (D.dbarJetNorm_nonneg _ _ _ _) (norm_nonneg _)
      _ = C * Fintype.card (ι ⊕ Sym2 ι) * ‖w‖ * (k : ℝ) ^ (-1 / 2 : ℝ) * W := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by simp only [W]; ring

end RiemannianEDist

end RescaledUnitaryCharts

end SymplecticGeometry

end

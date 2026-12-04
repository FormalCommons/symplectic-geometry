/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction

/-!
# The Lefschetz chart at a critical point of the pencil quotient

For rescaled unitary charts `D` and a point `x`, this file defines the chart at `x` in which a
pencil quotient whose reading is a constant plus `LefschetzModel.quadric ∘ A` is a Lefschetz
chart, and shows that it is one for the pencil map of a pair corrected at a critical point by
`SymplecticGeometry.RescaledUnitaryCharts.criticalPointCorrection`. For a pair
`s = (s⁰, s¹)` of sections of `PowerBundle P k`, `q = D.quotientReading k x s` is the reading of
its pencil quotient in the chart centred at `x`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.criticalPointChart`: for a radius `ρ` and a
  complex-linear automorphism `A` of `ι → ℂ`, the chart `D.chart k x` restricted to the
  preimage of the ball of radius `ρ`, followed by `(complexToRealEuclidean ι).symm` and `A`. Where
  the chart pushes an almost complex structure `J'` forward to `J₀`, it is pseudoholomorphic
  from `J'` (`SymplecticGeometry.RescaledUnitaryCharts.isPseudoholomorphicAt_criticalPointChart`,
  through `SymplecticGeometry.isPseudoholomorphicAt_comp_complexToRealEuclidean_symm_comp`).
* `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointChart`: where the
  reading of a pencil quotient is `b + quadric ∘ A` on the ball, this chart is a
  `SymplecticGeometry.IsLefschetzChart` of any map to `ℂℙ¹` whose affine coordinate is that
  pencil quotient, with critical value `b`.
* `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection`: for
  `ι = Fin 2`, with `A` as in
  `IsAsymptoticallyHolomorphic.exists_linearEquiv_quotientModel_eq`, in the namespace
  `SymplecticGeometry.RescaledUnitaryCharts`, and `J'` pushed forward to `J₀` on the ball of
  radius `r / 4`, the chart of radius `r / 4` is a Lefschetz chart, for the
  affine chart `affineChart 0` and with critical value `q 0 + c`, of the pencil map of the pair
  corrected by `criticalPointCorrection`: its affine coordinate is the pencil quotient
  (`SymplecticGeometry.affineChart_pencilMap`), whose reading is the model there.
  `SymplecticGeometry.RescaledUnitaryCharts.isLefschetzChart_criticalPointCorrection_swap` is the
  same for the swapped pair and `affineChart 1`
  (`SymplecticGeometry.affineChart_one_pencilMap`).

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10 and §7.4
-/

public section

open Bundle TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Matrix

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-! ### The Lefschetz chart at a critical point -/

section LefschetzChart

open Projectivization
open scoped LinearAlgebra.Projectivization

/-- The **chart at a critical point** `x`, of radius `ρ` and normalized by a complex-linear
automorphism `A` of `ι → ℂ`: the chart `D.chart k x`, restricted to the points it sends into
the open ball of radius `ρ` about `0`, followed by the identification
`(complexToRealEuclidean ι).symm` of `StdSpace ι` with `ι → ℂ` and by `A`. -/
noncomputable def criticalPointChart (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    PartialDiffeomorph I 𝓘(ℝ, ι → ℂ) M (ι → ℂ) ∞ :=
  -- `by exact` elaborates the proof of openness only after the set. Given as a plain term, its
  -- type, stated for `toOpenPartialHomeomorph`, takes part in elaborating the set, and the
  -- simp lemmas of `PartialDiffeomorph.restrOpen` then no longer apply to the result.
  ((D.chart k x).restrOpen ((D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ)
      (by exact (D.chart k x).toOpenPartialHomeomorph.isOpen_inter_preimage
            Metric.isOpen_ball)).trans
    ((complexToRealEuclidean ι).symm.trans
      (A.toContinuousLinearEquiv.restrictScalars ℝ)).toDiffeomorph.toPartialDiffeomorph

section

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]

theorem criticalPointChart_def (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    D.criticalPointChart k x ρ A =
      ((D.chart k x).restrOpen ((D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ)
          (by exact (D.chart k x).toOpenPartialHomeomorph.isOpen_inter_preimage
                Metric.isOpen_ball)).trans
        ((complexToRealEuclidean ι).symm.trans
          (A.toContinuousLinearEquiv.restrictScalars ℝ)).toDiffeomorph.toPartialDiffeomorph :=
  (rfl)

/-- The source of the chart at a critical point of radius `ρ` is the set of points of the
source of `D.chart k x` that this chart sends into the open ball of radius `ρ`. -/
@[simp]
theorem criticalPointChart_source (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).source =
      (D.chart k x).source ∩ D.chart k x ⁻¹' Metric.ball 0 ρ := by
  simp [criticalPointChart_def]

/-- For `ρ ≤ r`, the source of the chart at a critical point `x` of radius `ρ` lies in the
image under `(D.chart k x).symm` of the closed ball of radius `r`. -/
theorem criticalPointChart_source_subset_image_closedBall (k : ℕ) (x : M)
    {ρ r : ℝ} (hρr : ρ ≤ r) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).source ⊆ (D.chart k x).symm '' Metric.closedBall 0 r := by
  rw [criticalPointChart_source]
  rintro y ⟨hys, hyb⟩
  exact ⟨D.chart k x y, Metric.closedBall_subset_closedBall hρr
    (Metric.ball_subset_closedBall hyb), (D.chart k x).left_inv hys⟩

/-- The chart at a critical point sends `y` to `A w`, for `w` the complex coordinates
`(complexToRealEuclidean ι).symm` of the image of `y` under `D.chart k x`. -/
@[simp]
theorem criticalPointChart_apply (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (y : M) :
    D.criticalPointChart k x ρ A y = A ((complexToRealEuclidean ι).symm (D.chart k x y)) := by
  simp [criticalPointChart_def]

/-- The target of the chart at a critical point of radius `ρ` is the set of `w` whose image
`complexToRealEuclidean ι (A.symm w)` lies in the target of `D.chart k x` and in the open ball
of radius `ρ`. -/
@[simp]
theorem criticalPointChart_target (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (D.criticalPointChart k x ρ A).target =
      (fun w ↦ complexToRealEuclidean ι (A.symm w)) ⁻¹'
        ((D.chart k x).target ∩ Metric.ball 0 ρ) := by
  ext w
  simp +contextual [criticalPointChart_def, (D.chart k x).toPartialEquiv.right_inv,
    (D.chart k x).map_target]

/-- The inverse of the chart at a critical point sends `w` to the image under the inverse of
`D.chart k x` of `complexToRealEuclidean ι (A.symm w)`. -/
theorem criticalPointChart_symm_apply (k : ℕ) (x : M) (ρ : ℝ) (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (w : ι → ℂ) :
    (D.criticalPointChart k x ρ A).symm w =
      (D.chart k x).symm (complexToRealEuclidean ι (A.symm w)) := by
  simp [criticalPointChart_def]

/-- At a point `y` of the source of `D.chart k x` where `D.chart k x` pushes an almost complex
structure `J'` forward to the standard structure `J₀`, the chart at a critical point, of any
radius, is pseudoholomorphic at `y` from `J'` to multiplication by `i` on `ι → ℂ`. -/
theorem isPseudoholomorphicAt_criticalPointChart {k : ℕ} {x : M} {ρ : ℝ}
    {A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} {J' : SmoothAlmostComplexStructure I M} {y : M}
    (hy : y ∈ (D.chart k x).source)
    (hJ' : J'.chartPushforward (D.chart k x).toOpenPartialHomeomorph (D.chart k x y) =
      stdComplexStructureCLM ι) :
    IsPseudoholomorphicAt J' (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → ℂ))
      (D.criticalPointChart k x ρ A) y := by
  have h : ⇑(D.criticalPointChart k x ρ A) =
      ⇑(A.toContinuousLinearEquiv : (ι → ℂ) →L[ℂ] (ι → ℂ)) ∘ (complexToRealEuclidean ι).symm ∘
        D.chart k x :=
    funext fun y ↦ by simp [criticalPointChart_apply]
  exact h ▸ isPseudoholomorphicAt_comp_complexToRealEuclidean_symm_comp J' (D.chart k x) hy hJ' _

/-- For `k₀ ≤ k` and `0 < ρ`, the centre `x` lies in the source of the chart at `x`. -/
theorem mem_criticalPointChart_source_self {k : ℕ} (hk : k₀ ≤ k) (x : M) {ρ : ℝ} (hρ : 0 < ρ)
    (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : x ∈ (D.criticalPointChart k x ρ A).source := by
  simp [D.mem_source hk, D.apply_self hk, hρ]

/-- For `k₀ ≤ k`, the chart at `x` sends its centre `x` to `0`. -/
theorem criticalPointChart_apply_self {k : ℕ} (hk : k₀ ≤ k) (x : M) (ρ : ℝ)
    (A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : D.criticalPointChart k x ρ A x = 0 := by
  simp [D.apply_self hk]

/-- Where `D.chart k x` pushes `J'` forward to `J₀` on the ball of radius `ρ`, the chart at `x` of
radius `ρ` is pseudoholomorphic from `J'` to multiplication by `i` at each point of its source. -/
theorem isPseudoholomorphicAt_criticalPointChart_of_mem_source {k : ℕ} {x : M} {ρ : ℝ}
    {A : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ Metric.ball 0 ρ, J'.chartPushforward (D.chart k x).toOpenPartialHomeomorph z =
      stdComplexStructureCLM ι) {y : M} (hy : y ∈ (D.criticalPointChart k x ρ A).source) :
    IsPseudoholomorphicAt J' (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → ℂ))
      (D.criticalPointChart k x ρ A) y := by
  rw [criticalPointChart_source] at hy
  exact D.isPseudoholomorphicAt_criticalPointChart hy.1 (hJ' _ hy.2)

end

/-- **A chart in which the pencil quotient is the quadric is a Lefschetz chart.** Let `k₀ ≤ k`,
`ρ > 0`, `t` a pair of sections whose first component has a reading at `a` that does not vanish
on the ball of radius `ρ`, and on which the reading at `a` of the pencil quotient of `t` is
`z ↦ b + quadric (A w)`, for `w = (complexToRealEuclidean (Fin 2)).symm z`. Let `f` be a map to
the projective line that, wherever the first component of `t` does not vanish, lies in the
affine open `affineOpen i` with affine coordinate the pencil quotient of `t`. If
`D.chart k a` pushes `J'` forward to `J₀` on the ball, then the chart
`D.criticalPointChart k a ρ A` is a Lefschetz chart of `f` at `a` for `J'` and the affine chart
`affineChart i`, with critical value `b` in that chart. -/
theorem isLefschetzChart_criticalPointChart (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) {a : M} {ρ : ℝ} (hρ : 0 < ρ) {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    {J' : SmoothAlmostComplexStructure I M} {f : M → ℙ ℂ (Fin 2 → ℂ)} {i : Fin 2}
    {t : Π y, PowerBundle P k y × PowerBundle P k y} {b : ℂ}
    (hf : ∀ y, (t y).1 ≠ 0 → f y ∈ affineOpen i ∧ affineChart i (f y) 0 = pencilQuotient k t y)
    (ht : ∀ z ∈ Metric.ball 0 ρ, D.reading k a (fun y ↦ (t y).1) z ≠ 0)
    (hq : ∀ z ∈ Metric.ball 0 ρ, D.quotientReading k a t z =
      b + LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    (hJ' : ∀ z ∈ Metric.ball 0 ρ, J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
      stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' f a (D.criticalPointChart k a ρ A) i ∧ affineChart i (f a) 0 = b := by
  have hsymm {y : M} (hy : y ∈ (D.chart k a).source) : (D.chart k a).symm (D.chart k a y) = y :=
    (D.chart k a).left_inv hy
  -- On the source, the first component does not vanish, and the affine coordinate of `f` is the
  -- pencil quotient read in the chart.
  have hmem {y : M} (hy : y ∈ (D.criticalPointChart k a ρ A).source) :
      f y ∈ affineOpen i ∧ affineChart i (f y) 0 =
        b + LefschetzModel.quadric (D.criticalPointChart k a ρ A y) := by
    rw [criticalPointChart_source] at hy
    have ht' : (t y).1 ≠ 0 := by
      have h := ht _ hy.2
      rwa [Ne, reading_eq_zero_iff, hsymm hy.1] at h
    refine ⟨(hf y ht').1, ?_⟩
    rw [(hf y ht').2, criticalPointChart_apply, ← hq _ hy.2, quotientReading_eq_pencilQuotient,
      hsymm hy.1]
  have ha := D.mem_criticalPointChart_source_self hk a hρ A
  have hb : affineChart i (f a) 0 = b := by simpa [D.apply_self hk a] using (hmem ha).2
  exact ⟨⟨ha, D.criticalPointChart_apply_self hk a ρ A, fun y hy ↦ (hmem hy).1,
    fun y hy ↦ D.isPseudoholomorphicAt_criticalPointChart_of_mem_source hJ' hy,
    fun y hy ↦ by rw [hb, (hmem hy).2]⟩, hb⟩

/-- **The Lefschetz chart at a corrected critical point.** Let `k₀ ≤ k`, `0 < r` with
`r / 2 < ρ₀ * √k`, and `s` a pair of sections whose first component has a reading at `a` that
does not vanish on the closed ball of radius `r / 2`. Let `A` be a complex-linear automorphism
of `ℂ²` such that the quadratic model `D.quotientModel k a s c` is
`z ↦ q 0 + c + quadric (A w)`, for `q = D.quotientReading k a s` and
`w = (complexToRealEuclidean (Fin 2)).symm z`, and `J'` an almost complex structure that
`D.chart k a` pushes forward to `J₀` on the ball of radius `r / 4`. Then, for `π` the pencil
map of the pair `(s⁰, s¹ - D.criticalPointCorrection k a r c s)`, the chart
`D.criticalPointChart k a (r / 4) A` is a Lefschetz chart of `π` at `a` for `J'` and the affine
chart `affineChart 0`, and the critical value `π a` has affine coordinate `q 0 + c`. -/
theorem isLefschetzChart_criticalPointCorrection
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {a : M} {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k a (fun y ↦ (s y).1) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k a s c z = D.quotientReading k a s 0 + c +
      LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ Metric.ball 0 (r / 4),
      J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J'
        (pencilMap k fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) a
        (D.criticalPointChart k a (r / 4) A) 0 ∧
      affineChart 0
          (pencilMap k (fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) a)
          0 =
        D.quotientReading k a s 0 + c := by
  have hball : Metric.ball (0 : StdSpace (Fin 2)) (r / 4) ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  refine D.isLefschetzChart_criticalPointChart hk (by positivity)
    (t := fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y))
    (fun y hy ↦ ⟨pencilMap_mem_affineOpen hy, congrFun (affineChart_pencilMap
      (s := fun y ↦ ((s y).1, (s y).2 - D.criticalPointCorrection k a r c s y)) hy) 0⟩)
    (fun z hz ↦ hs z (hball hz)) (fun z hz ↦ ?_) hJ'
  rw [D.quotientReading_sub_criticalPointCorrection_eqOn hk a hrk c hs (hball hz), hA]

/-- **The Lefschetz chart at a corrected critical point, where the second component
dominates.** `isLefschetzChart_criticalPointCorrection` for the swapped pair
`fun y ↦ (s y).swap`: if the reading at `a` of the second component of `s` does not vanish on
the closed ball of radius `r / 2`, and `A` puts the quadratic model of the swapped pair in the
form `z ↦ q 0 + c + quadric (A w)`, for `q` the reading at `a` of the pencil quotient of the
swapped pair, then for `π` the pencil map of
`(s⁰ - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap), s¹)` the chart
`D.criticalPointChart k a (r / 4) A` is a Lefschetz chart of `π` at `a` for `J'` and the affine
chart `affineChart 1`, and `π a` has affine coordinate `q 0 + c` there. -/
theorem isLefschetzChart_criticalPointCorrection_swap
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {a : M} {r : ℝ}
    (hr : 0 < r) (hrk : r / 2 < ρ₀ * √k) (c : ℂ) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin 2)) (r / 2),
      D.reading k a (fun y ↦ (s y).2) z ≠ 0)
    {A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hA : ∀ z, D.quotientModel k a (fun y ↦ (s y).swap) c z =
      D.quotientReading k a (fun y ↦ (s y).swap) 0 + c +
        LefschetzModel.quadric (A ((complexToRealEuclidean (Fin 2)).symm z)))
    {J' : SmoothAlmostComplexStructure I M}
    (hJ' : ∀ z ∈ Metric.ball 0 (r / 4),
      J'.chartPushforward (D.chart k a).toOpenPartialHomeomorph z =
        stdComplexStructureCLM (Fin 2)) :
    IsLefschetzChart J' (pencilMap k fun y ↦
          ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) a
        (D.criticalPointChart k a (r / 4) A) 1 ∧
      affineChart 1 (pencilMap k (fun y ↦
          ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) a) 0 =
        D.quotientReading k a (fun y ↦ (s y).swap) 0 + c := by
  have hball : Metric.ball (0 : StdSpace (Fin 2)) (r / 4) ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  -- The swap of the corrected pair is the corrected swapped pair, up to `Prod.swap` reducing on
  -- a pair.
  refine D.isLefschetzChart_criticalPointChart hk (by positivity)
    (t := fun y ↦ ((s y).2, (s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y))
    (fun y hy ↦ ⟨pencilMap_mem_affineOpen_one hy, congrFun (affineChart_one_pencilMap (s := fun y ↦
      ((s y).1 - D.criticalPointCorrection k a r c (fun y ↦ (s y).swap) y, (s y).2)) hy) 0⟩)
    (fun z hz ↦ hs z (hball hz)) (fun z hz ↦ ?_) hJ'
  exact (D.quotientReading_sub_criticalPointCorrection_eqOn (s := fun y ↦ (s y).swap) hk a hrk c
    hs (hball hz)).trans (hA z)

end LefschetzChart

end RescaledUnitaryCharts

end SymplecticGeometry

end

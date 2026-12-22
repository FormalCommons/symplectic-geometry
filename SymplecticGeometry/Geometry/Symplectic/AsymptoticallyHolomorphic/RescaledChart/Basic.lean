/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Analysis.Normed.Module.Ball.Pointwise
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TransAffine
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.LinearAlgebra.Symplectic.UnitaryNormalForm
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Centred Darboux charts with uniform bounds, and their rescalings

Let `σ` be a two-form on a boundaryless manifold `M`, `J` a smooth almost complex structure
compatible with `σ`, and `φ` a smooth chart of `M` into the standard model `StdSpace ι` that pulls
the standard form `stdForm ι` back to `σ`. For a compact set `K` in the source of `φ`, this file
recentres `φ` at every point `x ∈ K`: the chart at `x` is `φ` followed by `z ↦ A x (z - φ x)`,
where `(A x)⁻¹` is a unitary normal form of the structure `J` read in `φ` at `φ x`. The new chart
sends `x` to `0`, still pulls `stdForm ι` back to `σ`, and reads `J` at `0` as the standard complex
structure. One radius `ρ > 0` works for all `x ∈ K`: the ball of radius `ρ` about `0` lies in the
target of each of these charts, and for each `r` one constant bounds the `r`-th derivatives of `J`
read in all of them on that ball.

The uniformity comes from two inputs: the uniform bound on the normal forms,
`SymplecticGeometry.exists_forall_isSymplectomorphism_stdForm_norm_le`, applied to the structures
`φ.pushforwardAt J` on the compact set `φ '' K`; and the radius and derivative bounds that
`SmoothAlmostComplexStructure.exists_forall_norm_iteratedFDeriv_chartPushforward_transAffine_le`
gives for any family of recentred charts whose linear parts are bounded with their inverses.

On a compact manifold of dimension `2 * card ι` with `σ` closed, the structure
`CenteredDarbouxCharts σ J ι` collects such charts centred at every point, with one radius and one
bound for each order of derivative. They exist: Darboux charts into `StdSpace ι` at every point
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq` for
`stdForm ι`) give compact neighbourhoods of every point on which the recentred charts have
uniform bounds, finitely many of these cover `M`, and the smallest of their radii and the largest
of their bounds work for all centres. Taking each Darboux chart with source inside a given
neighbourhood `U p` of its point `p` puts the source of every centred chart inside one of the
sets `U p`.

Rescaling a centred chart `D.chart x` by a nonzero real `c`, that is, following it by
`z ↦ c • z`, gives the chart `D.rescaledChart c x`. It is still centred at `x`, its target contains
the ball of radius `|c| * D.radius`, and it pulls `stdForm ι` back to `c ^ 2` times `σ`. The
structure `J` read in it at `z` is `J` read in `D.chart x` at `c⁻¹ • z`, so each derivative of
order `r` gains a factor `|c|⁻¹ ^ r`. With the mean value inequality and the value
`stdComplexStructure ι` at `0`, this bounds the distance from `J` read in the rescaled chart to
`stdComplexStructure ι` by a constant times `|c|⁻¹ * ‖z‖`, the constant not depending on `x` or
`c`. For `c = √(2π k)` the rescaled chart pulls `stdForm ι` back to `k` times `2π σ`.

## Main definitions

* `SymplecticGeometry.CenteredDarbouxCharts`: centred Darboux charts at every point of `M`, with
  derivative at the centre complex linear for `J`, one radius, and uniform bounds on the
  derivatives of `J` read in them.
* `SymplecticGeometry.CenteredDarbouxCharts.rescaledChart`: the centred chart at a point followed by
  the scaling by a unit `c : ℝˣ`.

## Main results

* `SymplecticGeometry.exists_transAffine_darbouxCharts_of_isCompact`: the recentred charts on a
  compact subset of the source of one Darboux chart, with the uniform radius and the uniform
  bounds.
* `SymplecticGeometry.exists_centeredDarbouxCharts_source_subset`: centred Darboux charts with
  uniform bounds whose sources lie in the sets of a given family of neighbourhoods.
* `SymplecticGeometry.nonempty_centeredDarbouxCharts`: centred Darboux charts with uniform bounds
  exist on a compact manifold.
* `SymplecticGeometry.CenteredDarbouxCharts.eval₂_rescaledChart`: the rescaled chart pulls
  `stdForm ι` back to `c ^ 2` times `σ`.
* `SymplecticGeometry.CenteredDarbouxCharts.chartPushforward_rescaledChart`: `J` read in the
  rescaled chart, as `J` read in the centred chart at the scaled point.
* `SymplecticGeometry.CenteredDarbouxCharts.norm_chartPushforward_rescaledChart_sub_le`,
  `SymplecticGeometry.CenteredDarbouxCharts.norm_iteratedFDeriv_chartPushforward_rescaledChart_le`
  and its corollary for `c ≥ 1` and `r ≥ 1`: the bounds on `J` read in the rescaled charts.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 2.5, 2.7, 3.2 and 7.4.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.SymplecticForm Metric

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
/-- **Recentred Darboux charts on a compact set, with uniform bounds.** Let `J` be a smooth almost
complex structure compatible with the two-form `σ` on a boundaryless manifold `M`, and `φ` a
smooth chart of `M` into `StdSpace ι` that pulls `stdForm ι` back to `σ`. Let `K` be a compact
subset of the source of `φ`. Then there are linear symplectomorphisms `A x` of
`(StdSpace ι, stdForm ι)`, for `x : M`, with `‖A x‖` and `‖(A x)⁻¹‖` bounded on `K`, and a
radius `ρ > 0`, such that for every `x ∈ K` the chart `ψ x := φ.transAffine (φ x) (A x)`, which
is `φ` followed by `z ↦ A x (z - φ x)`,
* contains `x` in its source and sends it to `0`;
* contains the ball of radius `ρ` about `0` in its target;
* pulls `stdForm ι` back to `σ` on its source;
* reads `J` at `0` as `stdComplexStructure ι`;

and for every `r` the `r`-th iterated derivatives of `J` read in the charts `ψ x` are bounded on
that ball, uniformly in `x ∈ K`. -/
theorem exists_transAffine_darbouxCharts_of_isCompact {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Compatible J)
    (φ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞)
    (hφ : ∀ x ∈ φ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdForm ι (mvfderiv I φ x v) (mvfderiv I φ x w))
    {K : Set M} (hK : IsCompact K) (hKφ : K ⊆ φ.source) :
    ∃ A : M → StdSpace ι ≃L[ℝ] StdSpace ι, ∃ C₀ : ℝ, ∃ ρ > 0,
      (∀ x ∈ K,
        IsSymplectomorphism (stdForm ι) (stdForm ι) (A x).toLinearEquiv ∧
        ‖(A x : StdSpace ι →L[ℝ] StdSpace ι)‖ ≤ C₀ ∧
        ‖((A x).symm : StdSpace ι →L[ℝ] StdSpace ι)‖ ≤ C₀ ∧
        x ∈ (φ.transAffine (φ x) (A x)).source ∧ φ.transAffine (φ x) (A x) x = 0 ∧
        ball 0 ρ ⊆ (φ.transAffine (φ x) (A x)).target ∧
        (∀ y ∈ (φ.transAffine (φ x) (A x)).source, ∀ v w : TangentSpace I y,
          σ.eval₂ y v w = stdForm ι (mvfderiv I (φ.transAffine (φ x) (A x)) y v)
            (mvfderiv I (φ.transAffine (φ x) (A x)) y w)) ∧
        ∀ w, J.chartPushforward (φ.transAffine (φ x) (A x)).toOpenPartialHomeomorph 0 w =
          stdComplexStructure ι w) ∧
      ∀ r : ℕ, ∃ C, ∀ x ∈ K, ∀ z ∈ ball (0 : StdSpace ι) ρ,
        ‖iteratedFDeriv ℝ r (J.chartPushforward (φ.transAffine (φ x) (A x)).toOpenPartialHomeomorph)
          z‖ ≤ C := by
  classical
  -- Unitary normal forms of `J` read in `φ`, with norms bounded on `φ '' K`.
  have hLt : φ '' K ⊆ φ.target := Set.image_subset_iff.2 fun x hx ↦ φ.map_source (hKφ hx)
  have hLX : IsCompact ((↑) ⁻¹' (φ '' K) : Set φ.target) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hLt]
    exact hK.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hKφ)
  obtain ⟨C₁, hC₁⟩ := exists_forall_isSymplectomorphism_stdForm_norm_le
    (J := fun p : φ.target ↦ φ.pushforwardAt J p.property) finrank_stdSpace hLX
    (φ.continuous_toContinuousLinearMap_pushforwardAt J).continuousOn
    fun p _ ↦ hJ.compatible_pushforwardAt φ hφ p.property
  have hex (x : M) : ∃ Ψ : StdSpace ι ≃L[ℝ] StdSpace ι, x ∈ K →
      IsSymplectomorphism (stdForm ι) (stdForm ι) Ψ.toLinearEquiv ∧
      (∀ w, Ψ (stdComplexStructure ι w) =
        J.chartPushforward φ.toOpenPartialHomeomorph (φ x) (Ψ w)) ∧
      ‖(Ψ : StdSpace ι →L[ℝ] StdSpace ι)‖ ≤ C₁ ∧
      ‖(Ψ.symm : StdSpace ι →L[ℝ] StdSpace ι)‖ ≤ C₁ := by
    by_cases hx : x ∈ K
    · obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := hC₁ ⟨φ x, φ.map_source (hKφ hx)⟩ (Set.mem_image_of_mem φ hx)
      refine ⟨Ψ, fun _ ↦ ⟨h₁, fun w ↦ ?_, h₃, h₄⟩⟩
      exact (LinearMap.congr_fun h₂ w).trans
        (φ.pushforwardAt_apply_eq_chartPushforward_apply J _ (Ψ w))
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun h ↦ absurd h hx⟩
  choose Ψ hΨ using hex
  -- The radius and the derivative bounds, from the bounds on `Ψ x` and its inverse.
  obtain ⟨ρ, hρ, hball, hbound⟩ :=
    J.exists_forall_norm_iteratedFDeriv_chartPushforward_transAffine_le φ hK hKφ
      (fun x ↦ (Ψ x).symm) (C := C₁) fun x hx ↦ by
        simpa only [ContinuousLinearEquiv.symm_symm] using ⟨(hΨ x hx).2.2.2, (hΨ x hx).2.2.1⟩
  refine ⟨fun x ↦ (Ψ x).symm, C₁, ρ, hρ, fun x hx ↦ ?_, hbound⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hΨ x hx
  have hA : IsSymplectomorphism (stdForm ι) (stdForm ι) (Ψ x).symm.toLinearEquiv := by
    rw [ContinuousLinearEquiv.toLinearEquiv_symm]
    exact h₁.symm
  refine ⟨hA, h₄, by rwa [ContinuousLinearEquiv.symm_symm], by simpa using hKφ hx, by simp,
    hball x hx, fun y hy v w ↦
      (SmoothTwoForm.transAffine_darbouxChart ⟨hφ⟩ (φ x) hA).eval₂_eq y (by simpa using hy) v w,
    fun w ↦ ?_⟩
  rw [J.chartPushforward_transAffine φ _ _ (hball x hx (mem_ball_self hρ))]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_symm, map_zero, zero_add, ← h₂,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Centred Darboux charts with uniform bounds on `M`, for a two-form `σ` and an almost complex
structure `J`: for every point `x`, a chart `chart x` of `M` into `StdSpace ι` that sends `x` to
`0`, pulls `stdForm ι` back to `σ` on its source, and reads `J` at `0` as `stdComplexStructure ι`,
that is, whose derivative at `x` is complex linear from `J` to `stdComplexStructure ι`. One radius
works for every centre: the ball of that radius about `0` lies in the target of every chart, and
on it the `r`-th iterated derivatives of `J` read in any of the charts are at most `bound r`. -/
@[ext]
structure CenteredDarbouxCharts (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (ι : Type*) [Fintype ι] where
  /-- The chart centred at a point. -/
  chart : M → PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞
  /-- The radius of a ball about `0` in the target of every chart. -/
  radius : ℝ
  /-- The bound on the `r`-th iterated derivatives of `J` read in the charts. -/
  bound : ℕ → ℝ
  radius_pos : 0 < radius
  mem_source (x : M) : x ∈ (chart x).source
  apply_self (x : M) : chart x x = 0
  ball_subset_target (x : M) : ball 0 radius ⊆ (chart x).target
  eval₂_eq (x : M) : ∀ y ∈ (chart x).source, ∀ v w : TangentSpace I y,
    σ.eval₂ y v w = stdForm ι (mvfderiv I (chart x) y v) (mvfderiv I (chart x) y w)
  chartPushforward_zero (x : M) (w : StdSpace ι) :
    J.chartPushforward (chart x).toOpenPartialHomeomorph 0 w = stdComplexStructure ι w
  norm_iteratedFDeriv_le (r : ℕ) (x : M) : ∀ z ∈ ball (0 : StdSpace ι) radius,
    ‖iteratedFDeriv ℝ r (J.chartPushforward (chart x).toOpenPartialHomeomorph) z‖ ≤ bound r

/-- **Centred Darboux charts with sources in given neighbourhoods.** On a compact boundaryless
manifold `M` of dimension `2 * card ι`, with a closed two-form `σ` and a smooth almost complex
structure `J` compatible with `σ`, let `U x` be a neighbourhood of each point `x`. Then there
are centred Darboux charts `D` into `StdSpace ι` with one radius and uniform bounds on the
derivatives of `J` read in them, and a map `c : M → M` such that the source of the chart centred
at `x` lies in `U (c x)` for every `x`. -/
theorem exists_centeredDarbouxCharts_source_subset [FiniteDimensional ℝ E] [CompactSpace M]
    (hE : Module.finrank ℝ E = 2 * Fintype.card ι) {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Compatible J) {U : M → Set M}
    (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (D : CenteredDarbouxCharts σ J ι) (c : M → M), ∀ x, (D.chart x).source ⊆ U (c x) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- A Darboux chart `φ p` at every point `p`, with source in `U p`, and a compact neighbourhood
  -- `K p` of `p` in its source, on which the charts recentred from `φ p` have uniform bounds.
  choose φ hpφ hφU _ hφ using fun p ↦
    SmoothTwoForm.IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq
      (finrank_stdSpace.trans hE.symm) ⟨hσ, hJ.isNondegenerate⟩ (stdForm ι) (hU p)
  choose K hK hpK hKφ using fun p ↦ exists_compact_subset (φ p).open_source (hpφ p)
  choose A C₀ ρ hρ hA hC using fun p ↦
    exists_transAffine_darbouxCharts_of_isCompact hJ (φ p) (hφ p).eval₂_eq (hK p) (hKφ p)
  choose C hC using hC
  -- Finitely many of the `K p` cover `M`.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ interior (K p))
    (fun _ ↦ isOpen_interior) fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpK p⟩
  have hcov (x : M) : ∃ p ∈ t, x ∈ K p := by
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨p, hp, interior_subset hx⟩
  choose c hct hcK using hcov
  -- The smallest radius and the largest bounds over `t`.
  set ρ₀ := (insert 1 (t.image ρ)).min' (Finset.insert_nonempty _ _)
  have hρ₀ : 0 < ρ₀ := by
    rw [Finset.lt_min'_iff]
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨p, -, rfl⟩)
    exacts [one_pos, hρ p]
  have hρ₀le (x : M) : ball (0 : StdSpace ι) ρ₀ ⊆ ball 0 (ρ (c x)) :=
    ball_subset_ball <| Finset.min'_le _ _ <|
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hct x))
  choose B hB using fun r ↦ (t.image fun p ↦ C p r).bddAbove
  refine ⟨{
    chart x := (φ (c x)).transAffine (φ (c x) x) (A (c x) x)
    radius := ρ₀
    bound := B
    radius_pos := hρ₀
    mem_source x := (hA _ x (hcK x)).2.2.2.1
    apply_self x := (hA _ x (hcK x)).2.2.2.2.1
    ball_subset_target x := (hρ₀le x).trans (hA _ x (hcK x)).2.2.2.2.2.1
    eval₂_eq x := (hA _ x (hcK x)).2.2.2.2.2.2.1
    chartPushforward_zero x := (hA _ x (hcK x)).2.2.2.2.2.2.2
    norm_iteratedFDeriv_le r x z hz := (hC _ r x (hcK x) z (hρ₀le x hz)).trans
      (hB r (Finset.mem_image_of_mem _ (hct x))) }, c, fun x ↦ ?_⟩
  rw [PartialDiffeomorph.transAffine_source]
  exact hφU (c x)

/-- **Centred Darboux charts with uniform bounds.** On a compact boundaryless manifold `M` of
dimension `2 * card ι`, with a closed two-form `σ` and a smooth almost complex structure `J`
compatible with `σ`, there are centred Darboux charts into `StdSpace ι` with one radius and
uniform bounds on the derivatives of `J` read in them. -/
theorem nonempty_centeredDarbouxCharts [FiniteDimensional ℝ E] [CompactSpace M]
    (hE : Module.finrank ℝ E = 2 * Fintype.card ι) {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Compatible J) :
    Nonempty (CenteredDarbouxCharts σ J ι) :=
  let ⟨D, _⟩ := exists_centeredDarbouxCharts_source_subset hE hσ hJ (U := fun _ ↦ Set.univ)
    fun _ ↦ Filter.univ_mem
  ⟨D⟩

namespace CenteredDarbouxCharts

omit [I.Boundaryless]

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (D : CenteredDarbouxCharts σ J ι) (c : ℝˣ) (x : M)

/-- On a nonempty manifold, each bound of centred Darboux charts is nonnegative, since it bounds
a norm. -/
theorem bound_nonneg [Nonempty M] (r : ℕ) : 0 ≤ D.bound r :=
  (norm_nonneg _).trans
    (D.norm_iteratedFDeriv_le r (Classical.arbitrary M) 0 (mem_ball_self D.radius_pos))

/-- At the centre `0`, the structure `J` pushed forward by the chart centred at `x` is `J₀`. -/
theorem chartPushforward_zero_eq :
    J.chartPushforward (D.chart x).toOpenPartialHomeomorph 0 = stdComplexStructureCLM ι :=
  ContinuousLinearMap.ext fun w ↦ by rw [D.chartPushforward_zero x w, stdComplexStructureCLM_apply]

/-- The centred chart at `x` rescaled by `c`: the chart `D.chart x` followed by `z ↦ c • z`. -/
noncomputable def rescaledChart : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞ :=
  (D.chart x).transAffine 0 (ContinuousLinearEquiv.smulLeft c)

theorem rescaledChart_def :
    D.rescaledChart c x = (D.chart x).transAffine 0 (ContinuousLinearEquiv.smulLeft c) :=
  (rfl)

@[simp]
theorem rescaledChart_source : (D.rescaledChart c x).source = (D.chart x).source := by
  rw [rescaledChart_def, PartialDiffeomorph.transAffine_source]

theorem mem_rescaledChart_source : x ∈ (D.rescaledChart c x).source := by
  simpa using D.mem_source x

@[simp]
theorem rescaledChart_apply (y : M) : D.rescaledChart c x y = (c : ℝ) • D.chart x y := by
  simp [rescaledChart_def, Units.smul_def]

theorem rescaledChart_apply_self : D.rescaledChart c x x = 0 := by
  simp [D.apply_self x]

theorem rescaledChart_symm_apply (z : StdSpace ι) :
    (D.rescaledChart c x).symm z = (D.chart x).symm ((c : ℝ)⁻¹ • z) := by
  rw [rescaledChart_def, PartialDiffeomorph.transAffine_symm_apply,
    ContinuousLinearEquiv.smulLeft_symm_apply, add_zero, Units.smul_def, Units.val_inv_eq_inv_val]

/-- The form of `rescaledChart_symm_apply` that `simp` uses, since `simp` writes the inverse of a
partial diffeomorphism through its underlying partial equivalence. -/
@[simp]
theorem rescaledChart_toPartialEquiv_symm_apply (z : StdSpace ι) :
    (D.rescaledChart c x).toPartialEquiv.symm z =
      (D.chart x).toPartialEquiv.symm ((c : ℝ)⁻¹ • z) := by
  simp [rescaledChart_def, Units.smul_def]

@[simp]
theorem mem_rescaledChart_target_iff {z : StdSpace ι} :
    z ∈ (D.rescaledChart c x).target ↔ (c : ℝ)⁻¹ • z ∈ (D.chart x).target := by
  simp [rescaledChart_def, Units.smul_def]

/-- The derivative of the chart rescaled by `c` is `c` times that of `D.chart x`, at every
point. -/
theorem mvfderiv_rescaledChart (y : M) :
    mvfderiv I (D.rescaledChart c x) y = (c : ℝ) • mvfderiv I (D.chart x) y := by
  rw [rescaledChart_def, PartialDiffeomorph.mvfderiv_transAffine,
    ContinuousLinearEquiv.coe_smulLeft, Units.smul_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp]

/-- The target of the chart rescaled by `c` contains the ball of radius `|c| * D.radius`
about `0`. -/
theorem ball_subset_rescaledChart_target :
    ball 0 (|(c : ℝ)| * D.radius) ⊆ (D.rescaledChart c x).target := fun _ hz ↦
  (D.mem_rescaledChart_target_iff c x).2 (D.ball_subset_target x
    ((inv_smul_mem_ball_zero_iff c.ne_zero).2 (by rwa [Real.norm_eq_abs])))

/-- The chart rescaled by `c` pulls `stdForm ι` back to `c ^ 2 • σ` on its source. -/
theorem eval₂_rescaledChart (y : M) (hy : y ∈ (D.rescaledChart c x).source)
    (v w : TangentSpace I y) :
    (c : ℝ) ^ 2 * σ.eval₂ y v w =
      stdForm ι (mvfderiv I (D.rescaledChart c x) y v)
        (mvfderiv I (D.rescaledChart c x) y w) := by
  rw [mvfderiv_rescaledChart, D.eval₂_eq x y (by simpa using hy) v w]
  simp only [smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- At a point `z` of the target of the chart rescaled by `c`, the pull-back of a form along its
inverse is the pull-back, along the dilation `w ↦ c⁻¹ • w`, of the pull-back along the inverse of
`D.chart x`. -/
theorem mpullback_rescaledChart_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (η : RoughForm I M F k) {z : StdSpace ι} (hz : z ∈ (D.rescaledChart c x).target) :
    mpullback 𝓘(ℝ, StdSpace ι) I (D.rescaledChart c x).symm η z =
      mpullback 𝓘(ℝ, StdSpace ι) 𝓘(ℝ, StdSpace ι) ((c : ℝ)⁻¹ • ·)
        (mpullback 𝓘(ℝ, StdSpace ι) I (D.chart x).symm η) z := by
  rw [mem_rescaledChart_target_iff] at hz
  have hsymm : ⇑(D.rescaledChart c x).symm = ⇑(D.chart x).symm ∘ ((c : ℝ)⁻¹ • ·) :=
    funext (D.rescaledChart_symm_apply c x)
  rw [hsymm]
  exact mpullback_comp_at
    ((hasFDerivAt_id z).const_smul (c : ℝ)⁻¹).differentiableAt.mdifferentiableAt
    ((D.chart x).symm.mdifferentiableAt (by simp) hz) η

/-- `J` read in the chart rescaled by `c`, at a point `z` of its target, is `J` read in
`D.chart x` at `c⁻¹ • z`. -/
theorem chartPushforward_rescaledChart {z : StdSpace ι}
    (hz : z ∈ (D.rescaledChart c x).target) :
    J.chartPushforward (D.rescaledChart c x).toOpenPartialHomeomorph z =
      J.chartPushforward (D.chart x).toOpenPartialHomeomorph ((c : ℝ)⁻¹ • z) := by
  rw [rescaledChart_def] at hz ⊢
  rw [J.chartPushforward_transAffine _ _ _ hz]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [Units.smul_def]

/-- On the ball of radius `|c| * D.radius` about `0`, `J` read in the chart rescaled by `c`
differs from `stdComplexStructure ι` by at most `D.bound 1 * |c|⁻¹ * ‖z‖` at `z`. -/
theorem norm_chartPushforward_rescaledChart_sub_le [I.Boundaryless] {z : StdSpace ι}
    (hz : z ∈ ball 0 (|(c : ℝ)| * D.radius)) :
    ‖J.chartPushforward (D.rescaledChart c x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ ≤
      D.bound 1 * |(c : ℝ)|⁻¹ * ‖z‖ := by
  set ψ := (D.chart x).toOpenPartialHomeomorph
  have hz' : (c : ℝ)⁻¹ • z ∈ ball (0 : StdSpace ι) D.radius :=
    (inv_smul_mem_ball_zero_iff c.ne_zero).2 (by rwa [Real.norm_eq_abs])
  have h0 : J.chartPushforward ψ 0 = stdComplexStructureCLM ι := D.chartPushforward_zero_eq x
  have hdiff : ∀ y ∈ ball (0 : StdSpace ι) D.radius, DifferentiableAt ℝ (J.chartPushforward ψ) y :=
    fun y hy ↦ (J.contDiffAt_chartPushforward (D.chart x)
      (D.ball_subset_target x hy)).differentiableAt (by simp)
  rw [D.chartPushforward_rescaledChart c x (D.ball_subset_rescaledChart_target c x hz), ← h0]
  calc ‖J.chartPushforward ψ ((c : ℝ)⁻¹ • z) - J.chartPushforward ψ 0‖
      ≤ D.bound 1 * ‖(c : ℝ)⁻¹ • z - 0‖ :=
        (convex_ball 0 D.radius).norm_image_sub_le_of_norm_fderiv_le hdiff
          (fun y hy ↦ by
            simpa only [norm_iteratedFDeriv_one] using D.norm_iteratedFDeriv_le 1 x y hy)
          (mem_ball_self D.radius_pos) hz'
    _ = D.bound 1 * |(c : ℝ)|⁻¹ * ‖z‖ := by
        rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, mul_assoc]

/-- For every `r`, on the ball of radius `|c| * D.radius` about `0`, the `r`-th iterated
derivative of `J` read in the chart rescaled by `c` has norm at most `D.bound r * |c|⁻¹ ^ r`. -/
theorem norm_iteratedFDeriv_chartPushforward_rescaledChart_le (r : ℕ) {z : StdSpace ι}
    (hz : z ∈ ball 0 (|(c : ℝ)| * D.radius)) :
    ‖iteratedFDeriv ℝ r (J.chartPushforward (D.rescaledChart c x).toOpenPartialHomeomorph) z‖ ≤
      D.bound r * |(c : ℝ)|⁻¹ ^ r := by
  have hc : 0 < |(c : ℝ)| := abs_pos.2 c.ne_zero
  have hz' : (c : ℝ)⁻¹ • z ∈ ball (0 : StdSpace ι) D.radius :=
    (inv_smul_mem_ball_zero_iff c.ne_zero).2 (by rwa [Real.norm_eq_abs])
  have h := J.norm_iteratedFDeriv_chartPushforward_transAffine_le (D.chart x) 0
    (ContinuousLinearEquiv.smulLeft c) r (D.ball_subset_rescaledChart_target c x hz)
  rw [← rescaledChart_def, ContinuousLinearEquiv.smulLeft_symm, ContinuousLinearEquiv.coe_smulLeft,
    ContinuousLinearEquiv.coe_smulLeft, ContinuousLinearEquiv.smulLeft_apply_apply, add_zero] at h
  simp only [Units.smul_def, Units.val_inv_eq_inv_val] at h
  calc _ ≤ _ := h
    _ ≤ |(c : ℝ)| * |(c : ℝ)|⁻¹ ^ (r + 1) * D.bound r := by
        gcongr
        · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
            (by simpa using ContinuousLinearMap.norm_id_le)
        · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
            (by simpa using ContinuousLinearMap.norm_id_le)
        · exact D.norm_iteratedFDeriv_le r x _ hz'
    _ = D.bound r * |(c : ℝ)|⁻¹ ^ r * (|(c : ℝ)| * |(c : ℝ)|⁻¹) := by ring
    _ = D.bound r * |(c : ℝ)|⁻¹ ^ r := by rw [mul_inv_cancel₀ hc.ne', mul_one]

/-- For a scale `c ≥ 1` and every order `r ≥ 1`, on the ball of radius `c * D.radius` about `0`,
the `r`-th iterated derivative of `J` read in the chart rescaled by `c` has norm at most
`D.bound r * c⁻¹`. -/
theorem norm_iteratedFDeriv_chartPushforward_rescaledChart_le_of_one_le {r : ℕ} (hr : r ≠ 0)
    (hc : 1 ≤ (c : ℝ)) {z : StdSpace ι} (hz : z ∈ ball 0 ((c : ℝ) * D.radius)) :
    ‖iteratedFDeriv ℝ r (J.chartPushforward (D.rescaledChart c x).toOpenPartialHomeomorph) z‖ ≤
      D.bound r * (c : ℝ)⁻¹ := by
  have hc₀ : 0 < (c : ℝ) := zero_lt_one.trans_le hc
  rw [← abs_of_pos hc₀] at hz ⊢
  refine (D.norm_iteratedFDeriv_chartPushforward_rescaledChart_le c x r hz).trans ?_
  have : Nonempty M := ⟨x⟩
  gcongr
  · exact D.bound_nonneg r
  exact pow_le_of_le_one (inv_nonneg.2 (abs_nonneg _))
    (inv_le_one_of_one_le₀ (by rwa [abs_of_pos hc₀])) hr

end CenteredDarbouxCharts

end SymplecticGeometry

end

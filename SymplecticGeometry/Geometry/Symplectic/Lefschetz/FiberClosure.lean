/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.FiberZeroSet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.FiberConnectivity
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Existence
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.ZeroSet
public import SymplecticGeometry.AlgebraicTopology.Cohomology.RealImage
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.RealChernClass
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LineBundle
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.Topology.VectorBundle.OrthonormalFrame
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.SymplecticSurface
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.IntegralKronecker
import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# The fibre closures of Donaldson's pencils

Let `M` be a closed connected four-manifold with a nondegenerate two-form `σ`. This file
puts together the pencils of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap` and what the files
under `Lefschetz/Perturbation/` prove about their fibre closures.

* `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap`: for a principal
  `Circle`-bundle `P → M` with a connection form of curvature `-2π σ`, for all large `k` there
  are a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, a structure `J` tamed by `σ`, and
  the finite zero set `B` of `s`, such that the pencil map of `s` is a Lefschetz pencil with base
  locus `B`, and:
  - `B` has `k² m` points, where `m` is the self-intersection of the Euler class of
    `PowerBundle P 1` (`SymplecticGeometry.IsUniformlyTransversePair.zeroSet_card_eq`);
  - the fibre closure over `[a : b]` is the zero set of `b s⁰ - a s¹`
    (`SymplecticGeometry.fiberClosure_pencilMap_mk_eq`);
  - over a regular value, the fibre closure is the image of a symplectic embedding of a closed
    surface whose fundamental class is pushed forward to the cap product of the Euler class of
    `PowerBundle P k` with `[M]`
    (`RescaledUnitaryCharts.exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue`);
  - the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected
    (`RescaledUnitaryCharts.exists_isPathConnected_fiberClosure_pencilMap`);
  - `J` is compatible with `σ`, and each base point `b` has a normalization: a symplectic
    embedding `ψ b` of a small ball of `StdSpace (Fin 2)`, centred at `b`, pseudoholomorphic from
    the standard structure to `J`, in which the pencil is `g b • [w]`, with disjoint images for
    distinct base points
    (`SymplecticGeometry.RescaledUnitaryCharts.exists_basePoint_normalizations`). This is what
    blowing up the base points needs, as a symplectic blowup along a ball embedding in which the
    structure is standard.
* `SymplecticGeometry.eventually_exists_isLefschetzPencil_of_isConnectionCurvature`: the same,
  stated without the sections, for the circle bundle of unit vectors of a Hermitian line bundle
  `V` with a unitary connection of curvature `-2π σ`: the base locus has `k² ⟨e(V) ⌣ e(V), [M]⟩`
  points, and the fibre closures over regular values represent `(k e(V)) ⌢ [M]`.
* `SymplecticGeometry.eventually_exists_isLefschetzPencil_of_integral`: the same for the
  prequantum line bundle of an integral lift `a` of `[σ]`
  (`SymplecticGeometry.exists_prequantumLineBundle`): the base locus has `k² ⟨a ⌣ a, [M]⟩`
  points, and the fibre closures over regular values represent
  `(-k a) ⌢ [M]`.
* `SymplecticGeometry.two_mul_genus_sub_two`: a closed connected symplectic surface `Z` in `M`
  with `i_*[Z] = (-k a) ⌢ [M]`, such as a connected fibre closure over a regular value, has genus
  `g` with `2 g - 2 = k² ⟨a ⌣ a, [M]⟩ - k ⟨K ⌣ a, [M]⟩`, where `K = -c₁(TM, J)` for any `J`
  tamed by `σ`. It is the adjunction formula
  `IsSymplecticSubmanifoldEmbedding.two_mul_surfaceGenus_sub_two` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`) for the class `-k a`, with
  `⟨c₁, i_*[Z]⟩ = ⟨(-k a) ⌣ c₁, [M]⟩`
  (`TopCat.singularKronecker_singularCup_integralCoeffComul`) and the graded commutativity of the
  cup product (`TopCat.singularCup_gradedComm`). Because of the sign of the class, the last term
  has the sign opposite to the usual one; `ERRATA.md` records this.

The class `-k a` is the Euler class of the `k`-th power of the prequantum bundle
(`SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`), and the sign is needed.
The real image of `a` is `deRhamHom [σ]`, which pairs with the fundamental class of a closed
oriented surface as minus the integral of `σ` over it
(`TauCeti.Manifold.Orientation.integralTopForm_eq_closedFormHomologyPeriod`). On a symplectic
fibre closure that integral is positive, so the class of the fibre closure is not zero in real
homology, and it cannot equal both `(-k a) ⌢ [M]` and `(k a) ⌢ [M]` there. So, in real homology,
the fibre closures represent `(-k [σ]) ⌢ [M]` and not `(k [σ]) ⌢ [M]`; `ERRATA.md` records this
sign convention.

The normalization at a base point `b` is the inverse of the rescaled unitary chart `D.chart k b`
composed with the dilation by `√(2π k)`: the chart pulls `ω₀` back to `2π k σ`, so this composite
pulls `ω₀` back to `σ`
(`SymplecticGeometry.RescaledUnitaryCharts.isSymplecticBallEmbedding_chart_symm_smul`), and,
where the chart pushes `J` forward to the standard structure, it is pseudoholomorphic
(`PartialDiffeomorph.isPseudoholomorphicAt_symm_comp_smul`). The balls are made disjoint by
shrinking their common radius, since `B` is finite.

The proofs follow those of
`SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding`,
`SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding_of_isConnectionCurvature`
and `SymplecticGeometry.exists_symplecticHypersurface`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle Module TauCeti CategoryTheory MonoidalCategory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-! ### Normalizations at the base points -/

section Normalization

open Metric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Let `χ` be a smooth chart from `M` into `StdSpace (Fin n)`, `c` a real number, and `z` a point
with `c • z` in the target of `χ`, at which `χ` pushes `J` forward to the standard structure
`J₀`. Then `z ↦ χ⁻¹ (c • z)` is pseudoholomorphic at `z` from the constant structure `J₀` to
`J`. -/
theorem _root_.PartialDiffeomorph.isPseudoholomorphicAt_symm_comp_smul
    (χ : PartialDiffeomorph I 𝓘(ℝ, StdSpace (Fin n)) M (StdSpace (Fin n)) ∞)
    {J : SmoothAlmostComplexStructure I M} (c : ℝ) {z : StdSpace (Fin n)}
    (hz : c • z ∈ χ.target)
    (hJ : J.chartPushforward χ.toOpenPartialHomeomorph (c • z) = stdComplexStructureCLM (Fin n)) :
    IsPseudoholomorphicAt (stdComplexStructure (Fin n)).constSmooth J
      (fun z ↦ χ.symm (c • z)) z := by
  have h₁ : IsPseudoholomorphicAt (stdComplexStructure (Fin n)).constSmooth J χ.symm (c • z) := by
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      ((χ.symm.mdifferentiableAt (by simp) hz).hasMFDerivAt) fun w ↦ ?_
    have h := J.mfderiv_symm_apply_chartPushforward_apply χ hz w
    rw [hJ] at h
    refine (congrArg _ ?_).trans h
    exact (AlmostComplexStructure.constSmooth_apply _ (c • z) w).trans
      (stdComplexStructureCLM_apply (ι := Fin n) w).symm
  have h₂ : IsPseudoholomorphicAt (stdComplexStructure (Fin n)).constSmooth
      (stdComplexStructure (Fin n)).constSmooth (fun z : StdSpace (Fin n) ↦ c • z) z := by
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id z).const_smul c)) fun w ↦ ?_
    have e (x v : StdSpace (Fin n)) :
        (stdComplexStructure (Fin n)).constSmooth x v = stdComplexStructure (Fin n) v :=
      AlmostComplexStructure.constSmooth_apply _ x v
    refine (congrArg (⇑(c • ContinuousLinearMap.id ℝ (StdSpace (Fin n)))) (e z w)).trans
      (Eq.trans ?_ (e (c • z) _).symm)
    exact (map_smul (stdComplexStructure (Fin n)).toLinearMap c w).symm
  exact h₁.comp h₂

variable {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

namespace RescaledUnitaryCharts

/-- **Rescaled unitary charts are Darboux up to scale.** For rescaled unitary charts `D`, a power
`k ≥ max k₀ 1` and a radius `δ` with `√(2π k) δ < ρ₀ √k`, the map
`z ↦ (D.chart k x)⁻¹ (√(2π k) • z)` is a symplectic embedding of the closed ball of radius `δ`
into `(M, σ)`: since the chart pulls `ω₀` back to `2π k σ`, its composite with the dilation by
`(2π k)^(-1/2)` pulls `ω₀` back to `σ`. -/
theorem isSymplecticBallEmbedding_chart_symm_smul [T2Space M]
    (D : RescaledUnitaryCharts P σ J α (Fin n) k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk₁ : 1 ≤ k)
    (x : M) {δ : ℝ} (hδ : √(2 * Real.pi * k) * δ < ρ₀ * √k) :
    IsSymplecticBallEmbedding σ δ fun z ↦ (D.chart k x).symm (√(2 * Real.pi * k) • z) := by
  set c := √(2 * Real.pi * k)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * Real.pi * k := Real.sq_sqrt (by positivity)
  -- The chart followed by the dilation by `c⁻¹`, which pulls `ω₀` back to `σ`.
  set χ := (D.chart k x).transAffine 0 (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')⁻¹)
  have hsymm : ⇑χ.symm = fun z ↦ (D.chart k x).symm (c • z) := funext fun z ↦ by
    rw [PartialDiffeomorph.transAffine_symm_apply, ContinuousLinearEquiv.smulLeft_symm_apply,
      inv_inv, add_zero, Units.smul_def, Units.val_mk0]
  have hχ : ∀ y ∈ χ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = stdForm (Fin n) (mvfderiv I χ y v) (mvfderiv I χ y w) := by
    intro y hy v w
    rw [PartialDiffeomorph.transAffine_source] at hy
    rw [PartialDiffeomorph.mvfderiv_transAffine]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ← D.eval₂_eq hk x y hy v w]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← hc2]
    field_simp
  have hball : closedBall (0 : StdSpace (Fin n)) δ ⊆ χ.target := fun z hz ↦ by
    rw [PartialDiffeomorph.mem_transAffine_target_iff]
    refine D.ball_subset_target hk x (mem_ball_zero_iff.2 ?_)
    simp only [ContinuousLinearEquiv.smulLeft_symm_apply, inv_inv, Units.smul_def,
      Units.val_mk0, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hc.le).trans_lt hδ
  rw [← hsymm]
  refine (isSymplecticBallEmbedding_def _ _ _).2 ⟨⟨χ.target, χ.open_target, hball,
    χ.symm.contMDiffOn⟩,
    χ.toPartialEquiv.symm.injOn.mono hball, fun z hz ↦ ?_⟩
  exact SmoothTwoForm.mpullback_symm_apply_eq_constSmooth hχ (hball (ball_subset_closedBall hz))

/-- **Normalizations at the base points.** Let `D` be rescaled unitary charts on a Hausdorff
manifold, `k ≥ max k₀ 1`, `B` a finite set, `J'` an almost complex structure and
`f : M → ℙ¹`. Suppose that for some `r > 0`, at each `b ∈ B`, the chart `D.chart k b` pushes `J'`
forward to the standard structure `J₀` on the ball of radius `r`, and that `f` reads there as
`g • [w]` off the centre, for some `g : GL (Fin 2) ℂ`, `w` the point of `ℂ²` of the chart.
Then there are `δ > 0`, and for each `b ∈ B` a map `ψ b` and `g b : GL (Fin 2) ℂ`, such that the
images under `ψ b` of the closed balls of radius `δ` are pairwise disjoint, and each `ψ b` is a
symplectic embedding of that ball into `(M, σ)` with `ψ b 0 = b`, pseudoholomorphic on the open
ball from `J₀` to `J'`, which misses `B` off the centre, where `f ∘ ψ b` is `g b • [w]`.

The map `ψ b` is `(D.chart k b)⁻¹` composed with the dilation by `√(2π k)`. -/
theorem exists_basePoint_normalizations [T2Space M]
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk₁ : 1 ≤ k)
    (B : Finset M) {J' : SmoothAlmostComplexStructure I M} {f : M → ℙ ℂ (Fin 2 → ℂ)} {r : ℝ}
    (hr : 0 < r)
    (h : ∀ b ∈ B, ∃ g : GL (Fin 2) ℂ,
      (∀ z ∈ ball (0 : StdSpace (Fin 2)) r,
        J'.chartPushforward (D.chart k b).toOpenPartialHomeomorph z =
          stdComplexStructureCLM (Fin 2)) ∧
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) r, ∀ hz : z ≠ 0,
        f ((D.chart k b).symm z) =
          g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz)) :
    ∃ δ > 0, ∃ (ψ : M → StdSpace (Fin 2) → M) (g : M → GL (Fin 2) ℂ),
      (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
      ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
        IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J' (ψ b) (ball 0 δ) ∧
        ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0, ψ b z ∉ B ∧
          f (ψ b z) = g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  choose! g hJ' hg using h
  set c := √(2 * Real.pi * k)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  set ψ : M → StdSpace (Fin 2) → M := fun b z ↦ (D.chart k b).symm (c • z) with hψ
  have hψ0 (b : M) : ψ b 0 = b := by
    simp only [hψ, smul_zero]
    exact D.chart_symm_zero hk b
  obtain ⟨U, hU, hUd⟩ := (B : Set M).toFinite.t2_separation
  -- The radii `δ` for which `ψ b` maps the closed ball of radius `δ` into `U b`, for every `b`.
  have hψU : ∀ b, ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ψ b '' closedBall 0 δ ⊆ U b := by
    intro b
    have hcont : ContinuousAt (ψ b) 0 :=
      ((D.chart k b).symm.contMDiffOn.continuousOn.continuousAt
        ((D.chart k b).symm.open_source.mem_nhds (D.zero_mem_chart_target hk b))).comp_of_eq
        (continuous_const_smul c).continuousAt (smul_zero c)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      ((hU b).2.mem_nhds (by rw [hψ0 b]; exact (hU b).1)))
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact Set.image_subset_iff.2 ((closedBall_subset_ball hδ.2).trans hεU)
  have hsmall : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c * δ < min (ρ₀ * √k) r := by
    have : Filter.Tendsto (fun δ : ℝ ↦ c * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds (lt_min (by positivity) hr))
  obtain ⟨δ, ⟨hδU, hδc⟩, hδ₀⟩ :=
    (((Finset.eventually_all B).2 fun b _ ↦ hψU b).and hsmall |>.and self_mem_nhdsWithin).exists
  have hcδ := lt_min_iff.1 hδc
  have hball (b : M) (z : StdSpace (Fin 2)) (hz : z ∈ ball 0 δ) :
      c • z ∈ ball (0 : StdSpace (Fin 2)) r ∧ c • z ∈ (D.chart k b).target := by
    have hz' : ‖c • z‖ < c * δ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hc
    exact ⟨mem_ball_zero_iff.2 (hz'.trans hcδ.2),
      D.ball_subset_target hk b (mem_ball_zero_iff.2 (hz'.trans hcδ.1))⟩
  have hemb (b : M) : IsSymplecticBallEmbedding σ δ (ψ b) :=
    D.isSymplecticBallEmbedding_chart_symm_smul hk hk₁ b hcδ.1
  refine ⟨δ, hδ₀, ψ, g, fun b hb b' hb' hbb' ↦
    ((hUd hb hb' hbb').mono (hδU b hb) (hδU b' hb')), fun b hb ↦
    ⟨hemb b, hψ0 b, isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_,
      fun z hz hz0 ↦ ⟨fun hzB ↦ ?_, ?_⟩⟩⟩
  · exact ((D.chart k b).isPseudoholomorphicAt_symm_comp_smul c (hball b z hz).2
      (hJ' b hb _ (hball b z hz).1)).isPseudoholomorphicWithinAt
  · -- Off the centre, `ψ b z` is neither `b`, by injectivity, nor another base point, which lies
    -- in a set disjoint from `U b`.
    by_cases hzb : ψ b z = b
    · exact (hemb b).apply_ne_apply_zero (ball_subset_closedBall hz) hz0 (by rw [hψ0, hzb])
    · exact Set.disjoint_left.1 (hUd hzB hb hzb) (hU _).1
        (hδU b hb ⟨z, ball_subset_closedBall hz, rfl⟩)
  · rw [hg b hb _ (hball b z hz).1 (smul_ne_zero hc.ne' hz0)]
    congr 1
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(c : ℂ), ?_⟩
    rw [map_smul, Complex.coe_smul]

end RescaledUnitaryCharts

end Normalization

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The fibre closures of Donaldson's pencils.** Let `M` be a closed connected four-manifold,
modelled on `E`, with a nondegenerate two-form `σ`, and let `α` be a connection form on a
principal `Circle`-bundle `P → M` with curvature `-2π σ`. Then for all large `k` there are a
pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, an almost complex structure `J` and a finite
set `B` such that:

* `B` is the zero set of `s`, with `k ^ 2 * m` points, where `m` is the evaluation on `[M]` of
  the cup square of the Euler class of `PowerBundle P 1`;
* the pencil map of `s` on the complement of `B` is a Lefschetz pencil for `σ` and `J`;
* `J` is compatible with `σ`, and the pencil has normalizations at the base points: for some
  `δ > 0` there are, for each `b ∈ B`, a symplectic embedding `ψ b` into `(M, σ)` of the closed
  ball of radius `δ` about `0` in `StdSpace (Fin 2)`, with `ψ b 0 = b`, pseudoholomorphic on the
  open ball from the standard structure `J₀` to `J`, and some `g b : GL (Fin 2) ℂ`, such that
  the images of these closed balls are pairwise disjoint, and at each `z ≠ 0` of the open ball,
  `ψ b z` lies off `B` and the pencil there is `g b • [w]`, where `w ∈ ℂ²` corresponds to `z`;
* for every `[a : b]`, its fibre closure is the zero set of `b • s⁰ - a • s¹`;
* for every regular value `[a : b]`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure, such that, for
  the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to the cap
  product of the Euler class of `PowerBundle P k` with `[M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected. -/
theorem eventually_exists_isLefschetzPencil_pencilMap (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2)
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (s : Π y, PowerBundle P k y × PowerBundle P k y)
      (J : SmoothAlmostComplexStructure I M) (B : Finset M),
      (B : Set M) = {y | s y = 0} ∧
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
          ).evalFundamentalClass
          hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _))
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _)))).down ∧
      IsLefschetzPencil σ J B (fun y : B.complOpens ↦ pencilMap k s y) ∧
      σ.Compatible J ∧
      (∃ δ > 0, ∃ (ψ : M → StdSpace (Fin 2) → M) (g : M → GL (Fin 2) ℂ),
        (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' Metric.closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b)
            (Metric.ball 0 δ) ∧
          ∀ z ∈ Metric.ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
            ∃ y : B.complOpens, (y : M) = ψ b z ∧ pencilMap k s y =
              g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz)) ∧
      (∀ (a b : ℂ) (hab : ![a, b] ≠ 0),
        fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![a, b] hab) = {y | b • (s y).1 - a • (s y).2 = 0}) ∧
      (∀ (a b : ℂ) (hab : ![a, b] ≠ 0),
        IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![a, b] hab) →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
            (Projectivization.mk ℂ ![a, b] hab) ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl
              (complexEulerClass (PowerModel k) (PowerBundle P k) (r := 0)
                (PowerModel.finrank_eq_one k))).hom
            (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  obtain ⟨J, hc⟩ := hσ.exists_compatible
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨ρ₀, hρ₀, ⟨D⟩⟩ :=
    exists_rescaledUnitaryCharts (ι := Fin 2) (by simpa using hE) hc hα hασ
  obtain ⟨s₀, hs₁, hs₂, η, hη, ht, ht₁, ht₂, hpencil⟩ :=
    D.exists_isLefschetzPencil_pencilMap hc.inner_eq_eval₂ hc hα hρ₀
  obtain ⟨lam, hlam, hconn⟩ := D.exists_isPathConnected_fiberClosure_pencilMap (n := 0)
    (by omega) hc.inner_eq_eval₂ hσ hα hασ hρ₀ hη hs₁ hs₂ ht₁ ht₂
  obtain ⟨r, hr, hpencil⟩ := hpencil lam hlam
  filter_upwards [hpencil, hconn, ht.zeroSet_card_eq D hc hα hρ₀ hη hs₁ hs₂ hE,
    Filter.eventually_ge_atTop 1] with k hk' hconnk hcard hk
  obtain ⟨s, J', B, hB₀, hB, hJ', hsr, hj₁, hj₂, hL, hlt₁, hlt₂, hbase, hnorm⟩ := hk'
  rw [← hB₀, Set.ncard_coe_finset] at hcard
  -- The normalizations at the base points: rescalings of the charts of `D`.
  obtain ⟨δ, hδ, ψ, g, hdisj, hψ⟩ := D.exists_basePoint_normalizations hρ₀ hk hk B hr hnorm
  have hnorm' : ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
      IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J' (ψ b)
        (Metric.ball 0 δ) ∧
      ∀ z ∈ Metric.ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
        ∃ y : B.complOpens, (y : M) = ψ b z ∧ pencilMap k s y =
          g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz) := fun b hb ↦ by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hψ b hb
    exact ⟨h₁, h₂, h₃, fun z hz hz0 ↦
      ⟨⟨ψ b z, Finset.mem_complOpens.2 (h₄ z hz hz0).1⟩, rfl, (h₄ z hz hz0).2⟩⟩
  refine ⟨s, J', B, hB, hcard, hL, hJ', ⟨δ, hδ, ψ, g, hdisj, hnorm'⟩,
    fun a b hab ↦ fiberClosure_pencilMap_mk_eq hB hab, fun a b hab hreg ↦ ?_,
    hconnk s B hB hsr hj₁ hj₂⟩
  exact D.exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue hρ₀ hk
    (by omega) hc hc.inner_eq_eval₂ hB hsr hlt₁ hlt₂ hbase (j := 0) (by omega) (by omega) hab
    hreg

section LineBundle

open scoped VectorBundle.ComplexToReal SymplecticGeometry.Bundle.ContMDiffHermitianMetric

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

attribute [local instance] finrank_real_complex_fact'

/-- **Donaldson's pencils for a Hermitian line bundle.** Let `M` be a closed connected
four-manifold, modelled on `E`, with a nondegenerate two-form `σ`, and let `V` be a smooth complex
line bundle over `M` with a smooth metric `g`, invariant under multiplication by `i`, such that
`-2π σ` is the curvature of a unitary connection on `(V, g)`. Then for all large `k` there are an
almost complex structure `J`, a finite set `B` of `k ^ 2 * ⟨e(V) ⌣ e(V), [M]⟩` points, where
`e(V)` is the Euler class of `V`, and a Lefschetz pencil `p` for `σ` and `J` with base locus `B`
such that:

* `J` is compatible with `σ`, and the pencil has normalizations at the base points: for some
  `δ > 0` there are, for each `b ∈ B`, a symplectic embedding `ψ b` into `(M, σ)` of the closed
  ball of radius `δ` about `0` in `StdSpace (Fin 2)`, with `ψ b 0 = b`, pseudoholomorphic on the
  open ball from the standard structure `J₀` to `J`, and some `g b : GL (Fin 2) ℂ`, such that
  the images of these closed balls are pairwise disjoint, and at each `z ≠ 0` of the open ball,
  `ψ b z` lies off `B` and the pencil there is `g b • [w]`, where `w ∈ ℂ²` corresponds to `z`;
* for every regular value `t` of `p`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure over `t`, such
  that, for the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to
  `(k e(V)) ⌢ [M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected.

The pencil is that of `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` for the
circle bundle of unit vectors of `V`. -/
theorem eventually_exists_isLefschetzPencil_of_isConnectionCurvature (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hcurv : g.IsConnectionCurvature hI (-(2 * Real.pi) • σ)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (J : SmoothAlmostComplexStructure I M) (B : Finset M)
      (p : B.complOpens → ℙ ℂ (Fin 2 → ℂ)),
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3)
            hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
            (complexEulerClass (r := 0) F V Fact.out)
            (complexEulerClass (r := 0) F V Fact.out))).down ∧
      IsLefschetzPencil σ J B p ∧
      σ.Compatible J ∧
      (∃ δ > 0, ∃ (ψ : M → StdSpace (Fin 2) → M) (g : M → GL (Fin 2) ℂ),
        (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' Metric.closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b)
            (Metric.ball 0 δ) ∧
          ∀ z ∈ Metric.ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
            ∃ y : B.complOpens, (y : M) = ψ b z ∧ p y =
              g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz)) ∧
      (∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) p t →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B p t ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl
              ((k : ℤ) • complexEulerClass (r := 0) F V Fact.out)).hom
            (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  let : Bundle.ContMDiffHermitianMetric I ∞ F V := ⟨g, hI⟩
  obtain ⟨α, hα, hασ⟩ := hcurv.exists_isCircleConnectionForm
  filter_upwards [eventually_exists_isLefschetzPencil_pencilMap hE hE' hσ hα hασ] with k hk
  obtain ⟨s, J, B, -, hcard, hL, hJc, hN, -, hreg, h₀, h₁⟩ := hk
  refine ⟨J, B, _, ?_, hL, hJc, hN, fun t ht ↦ ?_, h₀, h₁⟩
  · rwa [PowerBundle.complexEulerClass_eq_of_metric g hI]
  · induction t using Projectivization.ind with
    | h v hv =>
      obtain ⟨x, y, rfl⟩ : ∃ x y : ℂ, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
      rw [PowerBundle.zsmul_complexEulerClass_eq_of_metric g hI]
      exact hreg x y hv ht

end LineBundle

open scoped VectorBundle.ComplexToReal in
/-- **Donaldson's pencils for an integral lift.** Let `(M, σ)` be a closed connected symplectic
four-manifold, modelled on `E`, and let `a ∈ H²(M; ℤ)` (with `ULift ℤ` values) be an integral lift
of `[σ]`: its image in real singular cohomology is the image of `[σ]` under the de Rham
homomorphism. Then for all large `k` there are an almost complex structure `J`, a finite set `B`
of `k ^ 2 * ⟨a ⌣ a, [M]⟩` points and a Lefschetz pencil `p` for `σ` and `J` with base locus `B`
such that:

* `J` is compatible with `σ`, and the pencil has normalizations at the base points: for some
  `δ > 0` there are, for each `b ∈ B`, a symplectic embedding `ψ b` into `(M, σ)` of the closed
  ball of radius `δ` about `0` in `StdSpace (Fin 2)`, with `ψ b 0 = b`, pseudoholomorphic on the
  open ball from the standard structure `J₀` to `J`, and some `g b : GL (Fin 2) ℂ`, such that
  the images of these closed balls are pairwise disjoint, and at each `z ≠ 0` of the open ball,
  `ψ b z` lies off `B` and the pencil there is `g b • [w]`, where `w ∈ ℂ²` corresponds to `z`;
* for every regular value `t` of `p`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure over `t`, such
  that, for the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to
  `(-k a) ⌢ [M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected.

The pencil is that of `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` for the
prequantum bundle of `a` (`SymplecticGeometry.exists_prequantumLineBundle`), whose Euler class is
`-a`. The sign cannot be dropped: the fibre closures are not zero in real homology, so they do
not also represent `(k a) ⌢ [M]` (see the module docstring). -/
theorem eventually_exists_isLefschetzPencil_of_integral (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2) {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (ha : (TopCat.of M).singularCohomologyRealImageAddMonoidHom 2 a =
      deRhamHom I M 2 (deRhamCohomology.mk I 2 ⟨σ, hσ.isClosed.mem_closedForms⟩)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (J : SmoothAlmostComplexStructure I M) (B : Finset M)
      (p : B.complOpens → ℙ ℂ (Fin 2 → ℂ)),
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3)
            hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a a)).down ∧
      IsLefschetzPencil σ J B p ∧
      σ.Compatible J ∧
      (∃ δ > 0, ∃ (ψ : M → StdSpace (Fin 2) → M) (g : M → GL (Fin 2) ℂ),
        (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' Metric.closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b)
            (Metric.ball 0 δ) ∧
          ∀ z ∈ Metric.ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
            ∃ y : B.complOpens, (y : M) = ψ b z ∧ p y =
              g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz)) ∧
      (∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) p t →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B p t ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-((k : ℤ) • a))).hom
            (((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  refine exists_prequantumLineBundle_elim σ hσ.isClosed.mem_closedForms a ha
    fun F ↦ fun V ↦ fun g hI hcurv ↦ ?_
  filter_upwards [eventually_exists_isLefschetzPencil_of_isConnectionCurvature hE hE'
    hσ.isNondegenerate g hI hcurv] with k hk
  simpa only [map_neg, LinearMap.neg_apply, neg_neg, zsmul_neg] using hk

omit [ConnectedSpace M] in
/-- **The genus of a fibre closure.** Let `M` be a closed four-manifold, modelled on
`E`, with a nondegenerate two-form `σ`, let `a ∈ H²(M; ℤ)` (with `ULift ℤ` values) and `k ∈ ℤ`,
and let `i : Z → M` be a symplectic submanifold embedding of a closed connected surface `Z` with
`(-k a) ⌢ [M] = i_*[Z]`, both fundamental classes taken for the symplectic orientations. Let
`J` be a smooth almost complex structure tamed by `σ`, `G` a complex model of its tangent bundle,
and `K = -c₁(TM, J)`. Then the genus `g` of `Z` satisfies
`2 g - 2 = k ^ 2 * ⟨a ⌣ a, [M]⟩ - k * ⟨K ⌣ a, [M]⟩`.

This applies to the fibre closures over regular values of the pencils of
`SymplecticGeometry.eventually_exists_isLefschetzPencil_of_integral`, where `a` is an integral
lift of `[σ]` and the fibre closures represent `(-k a) ⌢ [M]`. With that class, the last term
has the sign opposite to that of the usual `2 g - 2 = k² m + k ⟨K ⌣ a, [M]⟩`; `ERRATA.md`
records this. -/
theorem two_mul_genus_sub_two (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 2)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z]
    [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] {i : Z → M}
    (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (k : ℤ)
    (hk : ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-(k • a))).hom
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE).fundamentalClass
          hE) =
      ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
        (n := 1) hE').mapFundamentalClass hE' ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] :
    2 * (surfaceGenus Z : ℤ) - 2 =
      k ^ 2 * (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl a a)).down -
      k * (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)
          a)).down := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hc : ∀ c, ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE'
      ).toHomologicalOrientation (n := 1) hE').evalFundamentalClass hE' (ModuleCat.of ℤ (ULift ℤ))
        ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ c =
      ((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl (-(k • a)) c) := fun c ↦ by
    rw [HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.mapFundamentalClass_id, ← hk]
    exact (TopCat.singularKronecker_singularCup_integralCoeffComul _ _ _ _ _).symm
  rw [hi.two_mul_surfaceGenus_sub_two hE hE' hk hJ G, hc]
  set ev := ((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
    ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
  set cup := (TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
    2 2 4 rfl
  have hl : ∀ c, ev (cup (-(k • a)) c) = -(k • ev (cup a c)) := fun c ↦ by
    -- `ev (cup x c)` is additive in `x`; the bilinear lemmas `LinearMap.map_smul₂` and
    -- `LinearMap.flip` would need an instance `SMulCommClass ℤ ℤ` that is not found here
    simpa using map_zsmul (AddMonoidHom.mk' (fun x ↦ ev (cup x c)) (by simp)) (-k) a
  have hr : ev (cup a (-(k • a))) = -(k • ev (cup a a)) := by
    rw [map_neg, map_zsmul, map_neg, map_zsmul]
  have hK : cup (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) a =
      cup a (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
    simpa using (TopCat.of M).singularCup_gradedComm ℤ integralCoeffComul_comm
      (μ := (ModuleCat.uliftTensorSelfIso ℤ).hom) (μ' := (ModuleCat.uliftTensorSelfIso ℤ).hom)
      (IsCommMonObj.mul_comm _) rfl a _
  rw [hK, hl, hl, hr, map_neg (cup a), map_neg ev]
  simp only [ULift.neg_down, ULift.smul_down, smul_eq_mul]
  ring

end SymplecticGeometry

end

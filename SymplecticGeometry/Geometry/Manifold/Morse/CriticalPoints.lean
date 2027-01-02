/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.RegularValue.Open
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Jet
import SymplecticGeometry.Order.SuccPred.LinearLocallyFinite
import SymplecticGeometry.Topology.DiscreteSubset
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Finiteness of isolated critical points, and critical points in charts

If each critical point of a `C¹` function `f` in a compact set `K` is isolated among the critical
points of `f`, then `K` holds only finitely many critical points
(`TauCeti.finite_criticalPoints_inter_of_forall_eventually_notMem`), since the critical set is
closed (`TauCeti.isClosed_criticalPoints`). On a compact manifold, a function whose critical
points are each isolated in this way has only finitely many
(`TauCeti.finite_criticalPoints_of_forall_eventually_eq`). No Morse condition is assumed, so this
serves Morse functions, whose critical points are isolated because they are nondegenerate, as well
as generalized Morse functions, whose degenerate critical points are of birth–death type.

## Implementation notes

The statement is Tau Ceti's
`TauCeti.finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint`, with the
isolation of each critical point as the hypothesis in place of its nondegeneracy. The proof applies
`IsClosed.finite_inter_of_forall_eventually_notMem`, which holds for every closed set, to the
critical set.

The same isolation makes the critical set of a Morse function discrete
(`TauCeti.IsMorse.isDiscrete_criticalPoints`), and a level inside a compact band holds finitely
many of them (`TauCeti.IsMorse.finite_criticalPoints_level`), by Tau Ceti's
`TauCeti.IsMorse.finite_criticalPoints_inter`. On a manifold without boundary, a smooth function
that agrees with a Morse function near each of its own critical points is Morse
(`TauCeti.IsMorse.of_forall_eventuallyEq`), the counterpart for Morse functions of
`SymplecticGeometry.IsGeneralizedMorse.of_forall_eventuallyEq`.

On a manifold modelled on a zero-dimensional space, every point is a nondegenerate critical point
of every function (`TauCeti.isManifoldNondegenerateCriticalPoint_of_subsingleton`), from Tau
Ceti's `TauCeti.isMorse_of_subsingleton`.

A point where the derivative of `f` along some tangent vector is nonzero, or positive, is not a
critical point (`TauCeti.notMem_criticalPoints_of_mvfderiv_apply_ne_zero`,
`TauCeti.notMem_criticalPoints_of_mvfderiv_apply_pos`).

A function with no critical point in `f ⁻¹' t` has none in `f ⁻¹' s` for `s ⊆ t`
(`TauCeti.criticalPoints_inter_preimage_eq_empty_of_subset`).

The critical values of a `C¹` real function that is a closed map, such as a proper one, keep a
positive distance from each regular value, since its regular values form an open set (Tau Ceti's
`TauCeti.isOpen_setOf_isRegularValue_of_isClosedMap`). So below a regular value `c` there is an
interval `[c - s, c)` with no critical value
(`TauCeti.IsRegularValue.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq`). For the same
reason, if every critical value of such a function lies below `c`, then all lie below some
`c' < c` (`TauCeti.exists_lt_criticalPoints_subset_preimage_Iio`). For a Morse function on a compact
manifold, every value close enough to a given one, other than that value, is regular
(`TauCeti.IsMorse.exists_pos_isRegularValue`).

By the chain rule, if `φ y` is a critical point of `f` and `f` and `φ` are differentiable there,
then `y` is a critical point of `f ∘ φ` (`TauCeti.mem_criticalPoints_comp`).

A differentiable real function `g` with no zero has the same critical points as `-log ∘ g`
(`TauCeti.criticalPoints_neg_log_comp`), by Tau Ceti's `TauCeti.mem_criticalPoints_scalar_comp_iff`,
since the derivative `-1/s` of `s ↦ -log s` vanishes nowhere.

Adding a constant to `f`, or subtracting one, does not change its critical points
(`TauCeti.criticalPoints_add_const`, `TauCeti.criticalPoints_sub_const`), by Tau Ceti's
`TauCeti.mvfderiv_add_const`.

On a boundaryless manifold, criticality at the point over `z` in the target of an extended chart
is the vanishing of the first chart jet `ContMDiffMap.chartIteratedFDeriv g a 1` at `z`
(`TauCeti.extChartAt_symm_mem_criticalPoints_iff`), by Tau Ceti's
`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`. This is how the open conditions on
critical points of `PositiveDirection.lean` and `ComplexNegativity.lean` are read on jets.

On a boundaryless `C²` manifold, for a set `s` in the source of one chart, `f` has only
nondegenerate critical points in `s` exactly when its coordinate expression in that chart has only
nondegenerate critical points in the image of `s`
(`TauCeti.hasNondegenerateCriticalPointsOn_comp_extChartAt_symm_image_iff`), by Tau Ceti's
`TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source` and
`TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas`.

Read in a partial diffeomorphism `ψ` onto an open subset of a normed space, a real function has
zero derivative at `ψ x` exactly when `x` is one of its critical points
(`PartialDiffeomorph.fderiv_comp_symm_eq_zero_iff`), by Tau Ceti's
`IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff` applied to `ψ.symm`.

The critical points of a proper Morse function that is bounded below and injective on its critical
points can be listed as `p k`, `k < N`, by strictly increasing value, starting with a minimum
point of the function (`TauCeti.IsMorse.exists_strictMono_criticalPoints`). The list comes from
`Set.InjOn.exists_equiv_strictMono_of_finite_inter_preimage_Iic` and Tau Ceti's
`TauCeti.IsMorse.finite_criticalPoints_inter_preimage_Iic`, and its first point from
`IsProperMap.exists_isMinOn_of_bddBelow` and Tau Ceti's `IsMinOn.mem_criticalPoints`.
-/

public section

open Set Filter ContMDiffMap
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {f : M → ℝ}

/-- If every critical point of a `C¹` function `f` in a compact set `K` has a punctured
neighbourhood free of critical points, then `K` contains only finitely many critical points
of `f`. Nothing is assumed about the critical points outside `K`. -/
theorem finite_criticalPoints_inter_of_forall_eventually_notMem (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ criticalPoints I f ∩ K, ∀ᶠ y in 𝓝[≠] x, y ∉ criticalPoints I f) :
    (criticalPoints I f ∩ K).Finite :=
  (isClosed_criticalPoints hf).finite_inter_of_forall_eventually_notMem hK h

/-- On a compact manifold, if near each critical point `q` of a `C¹` function `f` the only critical
point of `f` is `q` itself, then `f` has only finitely many critical points. -/
theorem finite_criticalPoints_of_forall_eventually_eq [CompactSpace M]
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (h : ∀ q ∈ criticalPoints I f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints I f → y = q) :
    (criticalPoints I f).Finite := by
  simpa using finite_criticalPoints_inter_of_forall_eventually_notMem hf isCompact_univ
    fun q hq ↦ by
      filter_upwards [nhdsWithin_le_nhds (h q hq.1), self_mem_nhdsWithin] with z hz hzq hc
      exact hzq (hz hc)

/-- The critical points of a Morse function form a discrete set. -/
theorem IsMorse.isDiscrete_criticalPoints (hf : IsMorse I f) : IsDiscrete (criticalPoints I f) :=
  isDiscrete_iff_nhdsNE.2 fun _ hx ↦ inf_principal_eq_bot.2
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hx).eventually_notMem_criticalPoints

omit [IsManifold I 1 M] in
/-- On a manifold modelled on a zero-dimensional space, every point is a nondegenerate critical
point of every function: every point is critical (`TauCeti.criticalPoints_eq_univ_of_subsingleton`)
and every function is Morse (`TauCeti.isMorse_of_subsingleton`). -/
theorem isManifoldNondegenerateCriticalPoint_of_subsingleton [Subsingleton E] (x : M) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  isMorse_of_subsingleton.isManifoldNondegenerateCriticalPoint (Subsingleton.elim _ _)

/-- A Morse function whose band `f⁻¹[a, b]` is compact has finitely many critical points on each
level `c ∈ [a, b]`. -/
theorem IsMorse.finite_criticalPoints_level (hf : IsMorse I f) {a b c : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (hc : c ∈ Icc a b) :
    Finite {p : criticalPoints I f // f p = c} := by
  have := ((hf.finite_criticalPoints_inter hcompact).subset
    (inter_subset_inter_right _ (preimage_mono (singleton_subset_iff.2 hc)))).to_subtype
  refine Finite.of_injective (fun p : {p : criticalPoints I f // f p = c} ↦
    (⟨p, p.val.property, p.property⟩ : ↥(criticalPoints I f ∩ f ⁻¹' {c})))
    fun p q h ↦ ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

omit [IsManifold I 1 M] in
open scoped ContDiff in
/-- **Changing a Morse function away from the critical points of the new function.** If `f` is a
Morse function on a manifold without boundary, and the smooth function `g` agrees with `f` near
each critical point of `g`, then `g` is a Morse function. -/
theorem IsMorse.of_forall_eventuallyEq [I.Boundaryless] (hf : IsMorse I f) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hfg : ∀ x ∈ criticalPoints I g, g =ᶠ[𝓝 x] f) : IsMorse I g :=
  isMorseOn_univ.1 <| isMorseOn_iff_criticalPoints.2 ⟨hg.contMDiffOn, fun x _ hx ↦
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      ((hfg x hx).mem_criticalPoints_iff.1 hx)).congr_of_eventuallyEq (hfg x hx).symm⟩

omit [IsManifold I 1 M] in
/-- A point at which the derivative of `f` along some tangent vector is nonzero is not a critical
point of `f`. -/
theorem notMem_criticalPoints_of_mvfderiv_apply_ne_zero {x : M} {v : TangentSpace I x}
    (h : mvfderiv I f x v ≠ 0) : x ∉ criticalPoints I f :=
  fun hx ↦ h (by rw [mem_criticalPoints.1 hx, zero_apply])

omit [IsManifold I 1 M] in
/-- A point at which the derivative of `f` along some tangent vector is positive is not a critical
point of `f`. -/
theorem notMem_criticalPoints_of_mvfderiv_apply_pos {x : M} {v : TangentSpace I x}
    (h : 0 < mvfderiv I f x v) : x ∉ criticalPoints I f :=
  notMem_criticalPoints_of_mvfderiv_apply_ne_zero h.ne'

omit [IsManifold I 1 M] in
/-- If `f` has no critical point in `f ⁻¹' t`, then it has none in `f ⁻¹' s` for `s ⊆ t`. -/
theorem criticalPoints_inter_preimage_eq_empty_of_subset {s t : Set ℝ} (hst : s ⊆ t)
    (hc : criticalPoints I f ∩ f ⁻¹' t = ∅) : criticalPoints I f ∩ f ⁻¹' s = ∅ :=
  eq_empty_of_subset (inter_subset_inter_right _ (preimage_mono hst)) hc

/-- If `c` is a regular value of a `C¹` function `f : M → ℝ` that is a closed map, then for some
`s > 0` and every `b`, the critical points of `f` with value in `[c - s, b]` are those with value
in `[c, b]`. -/
theorem IsRegularValue.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c) {n : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ) n f) (hn : 1 ≤ n)
    (hcl : IsClosedMap f) :
    ∃ s, 0 < s ∧ ∀ b, criticalPoints I f ∩ f ⁻¹' Icc (c - s) b =
      criticalPoints I f ∩ f ⁻¹' Icc c b := by
  obtain ⟨s, hs, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_setOf_isRegularValue_of_isClosedMap hf hn hcl) c hc
  refine ⟨s / 2, half_pos hs, fun b ↦ ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Icc]
  refine ⟨fun hx ↦ ⟨hx.1, ?_, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩⟩
  by_contra! h
  refine isRegularValue_iff_notMem_image_criticalPoints.1 (hball ?_) ⟨x, hx.1, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.2.1]

/-- If every critical point of a `C¹` function `f : M → ℝ` that is a closed map takes a value
below `c`, then every critical point takes a value below some `c' < c`. -/
theorem exists_lt_criticalPoints_subset_preimage_Iio (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hcl : IsClosedMap f) {c : ℝ} (hc : criticalPoints I f ⊆ f ⁻¹' Iio c) :
    ∃ c' < c, criticalPoints I f ⊆ f ⁻¹' Iio c' := by
  have hc' : c ∈ (f '' criticalPoints I f)ᶜ := by
    rintro ⟨x, hx, rfl⟩
    exact lt_irrefl _ (hc hx)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (hcl _ (isClosed_criticalPoints hf)).isOpen_compl c hc'
  refine ⟨c - r / 2, by linarith, fun x hx ↦ mem_Iio.2 ?_⟩
  by_contra! h
  refine hball ?_ ⟨x, hx, rfl⟩
  have : f x < c := hc hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For a Morse function on a compact manifold, every value close enough to `v`, other than `v`
itself, is a regular value. -/
theorem IsMorse.exists_pos_isRegularValue [CompactSpace M] (hf : IsMorse I f) (v : ℝ) :
    ∃ ε > 0, ∀ w, w ≠ v → |w - v| < ε → IsRegularValue I 𝓘(ℝ) f w := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((hf.finite_criticalPoints.image f).sdiff (t := {v})).isClosed.isOpen_compl v (by simp)
  refine ⟨ε, hε, fun w hwv hw ↦ isRegularValue_iff_notMem_image_criticalPoints.2 fun hwC ↦ ?_⟩
  exact hball (by rwa [Metric.mem_ball, Real.dist_eq]) ⟨hwC, hwv⟩

omit [IsManifold I 1 M] in
/-- If `φ y` is a critical point of `f`, where `f` is differentiable, and `φ` is differentiable
at `y`, then `y` is a critical point of `f ∘ φ`. -/
theorem mem_criticalPoints_comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {φ : M' → M} {y : M'} (hf : MDifferentiableAt I 𝓘(ℝ) f (φ y))
    (hφ : MDifferentiableAt I' I φ y) (hcrit : φ y ∈ criticalPoints I f) :
    y ∈ criticalPoints I' (f ∘ φ) := by
  rw [mem_criticalPoints_iff_mfderiv_eq_zero] at hcrit ⊢
  rw [mfderiv_comp y hf hφ, hcrit, ContinuousLinearMap.zero_comp]

omit [IsManifold I 1 M] in
/-- If `g` is differentiable and has no zero, then `y ↦ -log (g y)` has the same critical points
as `g`. -/
theorem criticalPoints_neg_log_comp {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ) g)
    (hg₀ : ∀ x, g x ≠ 0) :
    criticalPoints I (fun y ↦ -Real.log (g y)) = criticalPoints I g :=
  Set.ext fun x ↦ mem_criticalPoints_scalar_comp_iff (φ := fun t ↦ -Real.log t) (hg x)
    (by simpa [Real.deriv_log] using hg₀ x)

omit [IsManifold I 1 M] in
/-- Adding a constant to a function does not change its critical points. -/
@[simp]
theorem criticalPoints_add_const (f : M → ℝ) (c : ℝ) :
    criticalPoints I (fun y ↦ f y + c) = criticalPoints I f :=
  Set.ext fun x ↦ by simp only [mem_criticalPoints, mvfderiv_add_const]

omit [IsManifold I 1 M] in
/-- Subtracting a constant from a function does not change its critical points. -/
@[simp]
theorem criticalPoints_sub_const (f : M → ℝ) (c : ℝ) :
    criticalPoints I (fun y ↦ f y - c) = criticalPoints I f := by
  simp only [sub_eq_add_neg, criticalPoints_add_const]

/-- **The critical points of a proper Morse function, listed by value.** Let `f` be a proper Morse
function, bounded below, on a nonempty boundaryless manifold, and injective on its critical points.
Then there are `N : ℕ∞` with `0 < N` and points `p k` such that
* the `p k` with `k < N` are nondegenerate critical points, and every critical point is one of
  them;
* `k ↦ f (p k)` is strictly increasing below `N`, and `f (p 0)` is the minimum of `f`;
* for `k < N`, a critical value above `f (p k)` is at least `f (p (k + 1))`, and then
  `k + 1 < N`.

The values `p k` with `k ≥ N` carry no information. -/
theorem IsMorse.exists_strictMono_criticalPoints [BoundarylessManifold I M] [Nonempty M]
    (hf : IsMorse I f) (hp : IsProperMap f) (hbdd : BddBelow (range f))
    (hinj : InjOn f (criticalPoints I f)) :
    ∃ (N : ℕ∞) (p : ℕ → M), 0 < N ∧
      (∀ k : ℕ, (k : ℕ∞) < N → IsManifoldNondegenerateCriticalPoint I f (p k)) ∧
      (∀ x ∈ criticalPoints I f, ∃ k : ℕ, (k : ℕ∞) < N ∧ p k = x) ∧
      (∀ i j : ℕ, i < j → (j : ℕ∞) < N → f (p i) < f (p j)) ∧
      (∀ x, f (p 0) ≤ f x) ∧
      ∀ k : ℕ, (k : ℕ∞) < N → ∀ x ∈ criticalPoints I f, f (p k) < f x →
        ((k + 1 : ℕ) : ℕ∞) < N ∧ f (p (k + 1)) ≤ f x := by
  classical
  -- The enumeration of the critical points by value, extended to `ℕ` by a minimum point.
  obtain ⟨N, e, he⟩ := hinj.exists_equiv_strictMono_of_finite_inter_preimage_Iic
    (hf.finite_criticalPoints_inter_preimage_Iic hp hbdd)
  obtain ⟨x₀, hx₀⟩ := hp.exists_isMinOn_of_bddBelow hbdd
  have hx₀C : x₀ ∈ criticalPoints I f :=
    hx₀.mem_criticalPoints BoundarylessManifold.isInteriorPoint
  let p : ℕ → M := fun k ↦ if h : (k : ℕ∞) < N then (e ⟨k, h⟩ : M) else x₀
  have hpe {k : ℕ} (h : (k : ℕ∞) < N) : p k = e ⟨k, h⟩ := by simp [p, h]
  have hlt {i j : ℕ} (hij : i < j) (hj : (j : ℕ∞) < N) : f (p i) < f (p j) := by
    have hi : (i : ℕ∞) < N := (Nat.cast_lt.2 hij).trans hj
    rw [hpe hi, hpe hj]
    exact he (Subtype.mk_lt_mk.2 hij)
  have hsurj : ∀ x ∈ criticalPoints I f, ∃ k : ℕ, (k : ℕ∞) < N ∧ p k = x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    exact ⟨k, k.property, by rw [hpe k.property, hk]⟩
  refine ⟨N, p, zero_le.trans_lt (hsurj x₀ hx₀C).choose_spec.1, fun k hk ↦
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hpe hk ▸ (e ⟨k, hk⟩).property),
    hsurj, fun i j hij hj ↦ hlt hij hj, fun x ↦ ?_, fun k hk x hx hkx ↦ ?_⟩
  · obtain ⟨i, hi, hix⟩ := hsurj x₀ hx₀C
    refine le_trans ?_ (hix ▸ hx₀ (mem_univ x))
    rcases i.eq_zero_or_pos with rfl | h
    · rfl
    · exact (hlt h hi).le
  · obtain ⟨i, hi, rfl⟩ := hsurj x hx
    have hki : k < i := not_le.1 fun h ↦ by
      rcases h.lt_or_eq with h | rfl
      · exact (hlt h hk).not_gt hkx
      · exact hkx.false
    refine ⟨(Nat.cast_le.2 hki).trans_lt hi, ?_⟩
    rcases (Nat.succ_le_of_lt hki).lt_or_eq with h | h
    · exact (hlt h hi).le
    · subst h; exact le_rfl

section Chart

omit [IsManifold I 1 M]

variable [I.Boundaryless] {n : WithTop ℕ∞} [IsManifold I n M]

/-- On a boundaryless manifold, the point of `M` over a point `z` of the target of the extended
chart at `a` is a critical point of a `C^n` function `g`, `n ≥ 1`, exactly when the first chart
jet of `g` at `a` vanishes at `z`. -/
theorem extChartAt_symm_mem_criticalPoints_iff (hn : ((1 : ℕ) : WithTop ℕ∞) ≤ n)
    (g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) (a : M) (z : (extChartAt I a).target) :
    (extChartAt I a).symm z ∈ criticalPoints I g ↔ chartIteratedFDeriv g a 1 hn z = 0 := by
  rw [mem_criticalPoints, mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn)
      (IsManifold.chart_mem_maximalAtlas a)) (extChartAt_symm_mem_chart_source z.property),
    ← extChartAt.eq_1, (extChartAt I a).right_inv z.property, chartIteratedFDeriv_one_eq_zero_iff]

omit [IsManifold I n M] in
/-- On a boundaryless `C²` manifold, for a set `s` in the source of the chart at `x`, every
critical point of `f` in `s` is nondegenerate exactly when every critical point of the coordinate
expression `f ∘ (extChartAt I x).symm` in the image of `s` is nondegenerate. -/
theorem hasNondegenerateCriticalPointsOn_comp_extChartAt_symm_image_iff [IsManifold I 2 M]
    {x : M} {s : Set M} (hs : s ⊆ (chartAt H x).source) :
    HasNondegenerateCriticalPointsOn (f ∘ (extChartAt I x).symm) (extChartAt I x '' s) ↔
      ∀ y ∈ s, y ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f y := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  rw [hasNondegenerateCriticalPointsOn_iff, forall_mem_image]
  refine forall₂_congr fun y hy ↦ ?_
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source
      (by rw [extChartAt_source]; exact hs hy),
    isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (hs hy), ← extChartAt.eq_1]

end Chart

end TauCeti

/-- Read in a partial diffeomorphism `ψ` of class `C^n`, `n ≠ 0`, a real function `h` has zero
derivative at `ψ x`, for `x ∈ ψ.source`, exactly when its differential at `x` is zero. -/
theorem PartialDiffeomorph.fderiv_comp_symm_eq_zero_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {h : M → ℝ} {x : M} (hx : x ∈ ψ.source) :
    fderiv ℝ (h ∘ ψ.symm) (ψ x) = 0 ↔ mfderiv I 𝓘(ℝ) h x = 0 := by
  rw [← TauCeti.mem_criticalPoints_iff_fderiv_eq_zero,
    (ψ.symm.isLocalDiffeomorphAt _ _ _ (ψ.map_source hx)).mem_criticalPoints_comp_iff
      (ENat.one_le_iff_ne_zero_withTop.2 hn),
    TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero]
  exact iff_of_eq (congrArg (fun z ↦ mfderiv I 𝓘(ℝ) h z = 0) (ψ.left_inv hx))

end

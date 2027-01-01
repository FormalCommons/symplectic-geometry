/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Reparam
import SymplecticGeometry.Topology.Compactness.Compact

/-!
# Completeness of rescaled and perturbed vector fields

Let `X` be a complete `C¹` vector field on a Hausdorff boundaryless manifold, and `a` a continuous
real function that is bounded and never zero. Then `a • X` is complete. Along a global integral
curve `γ` of `X`, the field `a • X` is `(a ∘ γ) • X`, and Tau Ceti's reparametrization
`IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp_of_abs_le` turns `γ` into a global
integral curve `γ ∘ ψ` of `a • X` through the same point, since `ψ 0 = 0`. No regularity of `a`
beyond continuity is needed, and `a • X` need not be `C¹`.

A second criterion concerns compact perturbations. If, moreover, the model space is complete and
a `C¹` field `w` agrees with the complete `C¹` field `v` off a compact set `K`, then `w` is
complete. Let `γ` be the maximal integral curve of `w` through `x`, and `t ≥ 0` a time of its
domain. Let `σ` be the last time in `[0, t]` at which `γ` lies in `K ∪ {x}`. After `σ` the curve
avoids `K`, so it is an integral curve of `v` there; by uniqueness, which holds up to the end
point `σ`, the trajectory of `v` through `γ t` reaches `γ σ` at time `σ - t`
(`IsMIntegralCurveOn.exists_mem_of_eqOn_compl`). Hence for `|t| ≤ T` the point `γ t` lies in the
image of `[-T, T] × (K ∪ {x})` under the flow of `v`, a compact set, and the escape lemma
`TauCeti.maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo` shows that `γ` is
defined for all time. Negative times reduce to positive ones by reversing time, which replaces
`v` and `w` by `-v` and `-w`. This extends the argument of Tau Ceti's
`TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`, the case of a field
vanishing off `K`, where `v = 0`. The argument only uses that `w = v` at the points of the curve
outside `K` at times in `[-T, T]`, and `K` may depend on the curve and on `T`
(`TauCeti.IsCompleteVectorField.of_forall_exists_isCompact`).

This gives a third criterion, for changes on infinitely many compact sets `K i`, contained in
pairwise disjoint open sets `U i` that the trajectories of `v` starting in `K i` do not leave
before time `1`. A curve `γ` of `w` that lies in `K i` at time `a` and outside `U i` at a later
time `b` has, between the last visit to `K i` and the first exit from `U i`, followed `v` from a
point of `K i` out of `U i`, so `b - a > 1` (`IsMIntegralCurveOn.lt_sub_of_eqOn_diff`). Hence
the times of `[-T, T]` at which `γ` visits distinct sets `K i` are more than `1` apart, `γ` meets
only finitely many of them, and the previous criterion applies to their union. Some condition is
needed: on `ℝ`, a field equal to `1` off disjoint intervals whose complement has finite length,
and large enough on them, is not complete. Near a zero of `v`, the condition holds for small
neighbourhoods by continuity of the flow and the tube lemma
(`TauCeti.eventually_forall_mem_of_eq_zero`).

## Main results

* `TauCeti.IsCompleteVectorField.smul_of_ne_zero_of_abs_le`: `a • X` is complete when `a` is
  continuous, nowhere zero and `|a| ≤ c`.
* `TauCeti.IsCompleteVectorField.smul_of_pos_of_le`: `a • X` is complete when `a` is continuous
  and `0 < a ≤ c`.
* `IsMIntegralCurveOn.exists_mem_of_eqOn_compl`: if `w = v` off a closed set `K`, an integral
  curve of `w` on `[a, b]` that starts in `K` ends at a point whose trajectory under `v` meets `K`
  at some time in `[a - b, 0]`.
* `TauCeti.IsCompleteVectorField.of_forall_exists_isCompact`: a `C¹` field is complete if each of
  its maximal integral curves agrees with a complete `C¹` field outside a compact set on each
  bounded time interval.
* `TauCeti.IsCompleteVectorField.of_eqOn_compl`: a `C¹` field that agrees with a complete `C¹`
  field off a compact set is complete.
* `TauCeti.IsCompleteVectorField.subset_of_forall_isMIntegralCurve`: a set whose trajectories
  stay in `U` for times in `[0, c]`, with `0 ≤ c`, lies in `U`.
* `IsMIntegralCurveOn.lt_sub_of_eqOn_diff`: the time needed to go from `K` out of `U`.
* `TauCeti.IsCompleteVectorField.of_eqOn_compl_iUnion`: a `C¹` field that agrees with a complete
  `C¹` field off the union of compact sets `K i ⊆ U i` as above is complete.
* `TauCeti.eventually_forall_mem_of_eq_zero`: near a zero of a `C¹` field, integral curves stay in
  a given neighbourhood for times in a given compact set.
* `TauCeti.isCompleteVectorField_of_subsingleton`: on a manifold modelled on a zero-dimensional
  space, every vector field is complete.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.1 (i), whose rescaled Liouville field is such a multiple, with `0 < a ≤ 1`.
* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Lemma 9.19 (the escape lemma) and Theorem 9.16 (compactly supported fields
  are complete).
-/

public section

open Set
open Filter Function
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Let the vector field `w` agree with the `C¹` vector field `v` off a closed set `K`, and let
`γ` be an integral curve of `w` on `[a, b]` with `γ a ∈ K`. Then a global integral curve `δ` of
`v` with `δ 0 = γ b` lies in `K` at some time in `[a - b, 0]`. -/
theorem IsMIntegralCurveOn.exists_mem_of_eqOn_compl [T2Space M] [IsManifold I 1 M]
    {v w : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsClosed K) (hvw : EqOn w v Kᶜ) {γ δ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsMIntegralCurveOn γ w (Icc a b)) (ha : γ a ∈ K) (hδ : IsMIntegralCurve δ v)
    (hδb : δ 0 = γ b) : ∃ s ∈ Icc (a - b) 0, δ s ∈ K := by
  -- `σ` is the last time in `[a, b]` at which `γ` lies in `K`.
  set A := Icc a b ∩ γ ⁻¹' K
  have hbdd : BddAbove A := ⟨b, fun _ h ↦ h.1.2⟩
  have hσ : sSup A ∈ A :=
    (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK).csSup_mem
      ⟨a, ⟨le_rfl, hab⟩, ha⟩ hbdd
  set σ := sSup A
  refine ⟨σ - b, ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩, ?_⟩
  rcases hσ.1.2.eq_or_lt with h | h
  · rw [h, sub_self, hδb, ← h]
    exact hσ.2
  -- After `σ` the curve `γ` avoids `K`, so it is an integral curve of `v` on `(σ, b]`.
  have hγv : IsMIntegralCurveOn γ v (Ioc σ b) := fun r hr ↦ by
    have hrK : γ r ∉ K := fun hrK ↦
      (not_le.2 hr.1) (le_csSup hbdd ⟨⟨hσ.1.1.trans hr.1.le, hr.2⟩, hrK⟩)
    have := (hγ r ⟨hσ.1.1.trans hr.1.le, hr.2⟩).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hσ.1.1 le_rfl))
    rwa [hvw hrK] at this
  -- It agrees there with the translate of `δ`, and so does its value at `σ`, by continuity.
  have hδ' : IsMIntegralCurve (δ ∘ (· + -b)) v := hδ.comp_add (-b)
  have heq : EqOn (δ ∘ (· + -b)) γ (Ioc σ b) :=
    (hδ'.isMIntegralCurveOn _).eqOn_of_isPreconnected hγv isPreconnected_Ioc
      (right_mem_Ioc.2 h) (fun _ _ ↦ hv _) (by simp [hδb])
  have heq' : EqOn (δ ∘ (· + -b)) γ (Icc σ b) :=
    heq.of_subset_closure hδ'.continuous.continuousOn
      (hγ.continuousOn.mono (Icc_subset_Icc hσ.1.1 le_rfl)) Ioc_subset_Icc_self
      (closure_Ioc h.ne).ge
  have hσb := heq' ⟨le_rfl, h.le⟩
  simp only [Function.comp_apply, ← sub_eq_add_neg] at hσb
  rw [hσb]
  exact hσ.2

/-- If every global integral curve of a complete `C¹` vector field `v` that starts in `K` lies in
`U` for times in `[0, c]`, where `0 ≤ c`, then `K ⊆ U`: the integral curve through a point of `K`
lies in `U` at time `0`. -/
theorem TauCeti.IsCompleteVectorField.subset_of_forall_isMIntegralCurve [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
    (hv : TauCeti.IsCompleteVectorField v)
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {K U : Set M}
    {c : ℝ} (hc : 0 ≤ c)
    (hvU : ∀ δ : ℝ → M, IsMIntegralCurve δ v → δ 0 ∈ K → ∀ t ∈ Icc (0 : ℝ) c, δ t ∈ U) :
    K ⊆ U := fun y hy ↦ by
  obtain ⟨δ, hδ0, hδ⟩ := hv.exists_isMIntegralCurve hvd y
  exact hδ0 ▸ hvU δ hδ (hδ0 ▸ hy) 0 ⟨le_rfl, hc⟩

/-- Let the vector field `w` agree with the complete `C¹` vector field `v` on `U \ K`, where `K`
is closed and `U` is open, and let every global integral curve of `v` that starts in `K` stay in
`U` for times in `[0, c]`. If an integral curve `γ` of `w` on `[a, b]` starts in `K` and ends
outside `U`, then `c < b - a`. -/
theorem IsMIntegralCurveOn.lt_sub_of_eqOn_diff [T2Space M] [BoundarylessManifold I M]
    [IsManifold I 1 M] {v w : (x : M) → TangentSpace I x} (hv : TauCeti.IsCompleteVectorField v)
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hvw : EqOn w v (U \ K)) {c : ℝ}
    (hKU : ∀ δ : ℝ → M, IsMIntegralCurve δ v → δ 0 ∈ K → ∀ t ∈ Icc 0 c, δ t ∈ U)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsMIntegralCurveOn γ w (Icc a b)) (ha : γ a ∈ K)
    (hb : γ b ∉ U) : c < b - a := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · linarith
  have hKU' : K ⊆ U := hv.subset_of_forall_isMIntegralCurve hvd hc0 hKU
  have hc := hγ.continuousOn
  -- `σ` is the last time in `[a, b]` at which `γ` lies in `K`.
  set A := Icc a b ∩ γ ⁻¹' K
  have hbddA : BddAbove A := ⟨b, fun _ h ↦ h.1.2⟩
  have hσ : sSup A ∈ A := (hc.preimage_isClosed_of_isClosed isClosed_Icc hK).csSup_mem
    ⟨a, ⟨le_rfl, hab⟩, ha⟩ hbddA
  set σ := sSup A
  -- `τ` is the first time in `[σ, b]` at which `γ` lies outside `U`.
  set B := Icc σ b ∩ γ ⁻¹' Uᶜ
  have hbddB : BddBelow B := ⟨σ, fun _ h ↦ h.1.1⟩
  have hτ : sInf B ∈ B := ((hc.mono (Icc_subset_Icc hσ.1.1 le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc hU.isClosed_compl).csInf_mem ⟨b, ⟨hσ.1.2, le_rfl⟩, hb⟩ hbddB
  set τ := sInf B
  have hστ : σ < τ := hτ.1.1.lt_of_ne fun h ↦ hτ.2 (h ▸ hKU' hσ.2)
  -- Between `σ` and `τ`, the curve `γ` lies in `U \ K`, so it is an integral curve of `v` there.
  have hsub : Ioo σ τ ⊆ Icc a b := fun r hr ↦ ⟨hσ.1.1.trans hr.1.le, hr.2.le.trans hτ.1.2⟩
  have hγv : IsMIntegralCurveOn γ v (Ioo σ τ) := fun r hr ↦ by
    have hrK : γ r ∉ K := fun hrK ↦ (not_le.2 hr.1) (le_csSup hbddA ⟨hsub hr, hrK⟩)
    have hrU : γ r ∈ U := by
      by_contra hrU
      exact (not_le.2 hr.2) (csInf_le hbddB ⟨⟨hr.1.le, hr.2.le.trans hτ.1.2⟩, hrU⟩)
    have := (hγ r (hsub hr)).mono hsub
    rwa [hvw ⟨hrU, hrK⟩] at this
  -- It agrees there with a translate `δ` of the trajectory of `v` through `γ m`, and so it does at
  -- `σ` and at `τ`, by continuity.
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hστ
  obtain ⟨δ₀, hδ₀, hδ₀v⟩ := hv.exists_isMIntegralCurve hvd (γ m)
  have hδ : IsMIntegralCurve (δ₀ ∘ (· + -m)) v := hδ₀v.comp_add (-m)
  have heq : EqOn (δ₀ ∘ (· + -m)) γ (Ioo σ τ) :=
    (hδ.isMIntegralCurveOn _).eqOn_of_isPreconnected hγv isPreconnected_Ioo hm
      (fun _ _ ↦ hvd _) (by simp [hδ₀])
  have heq' : EqOn (δ₀ ∘ (· + -m)) γ (Icc σ τ) :=
    heq.of_subset_closure hδ.continuous.continuousOn (hc.mono (Icc_subset_Icc hσ.1.1 hτ.1.2))
      Ioo_subset_Icc_self (closure_Ioo hστ.ne).ge
  -- The trajectory of `v` through `γ σ ∈ K` stays in `U` up to time `c`, but leaves it at `τ - σ`.
  by_contra! h
  refine hτ.2 ?_
  have h0 : ((δ₀ ∘ (· + -m)) ∘ (· + σ)) 0 ∈ K := by
    rw [Function.comp_apply, zero_add, heq' ⟨le_rfl, hστ.le⟩]
    exact hσ.2
  have := hKU _ (hδ.comp_add σ) h0 (τ - σ) ⟨by linarith, by linarith [hσ.1.1, hτ.1.2]⟩
  rwa [Function.comp_apply, sub_add_cancel, heq' ⟨hστ.le, le_rfl⟩] at this

/-- On a manifold modelled on a zero-dimensional space, every vector field is complete: it
vanishes, so each constant curve is a global integral curve. -/
theorem TauCeti.isCompleteVectorField_of_subsingleton [Subsingleton E]
    (v : (x : M) → TangentSpace I x) : TauCeti.IsCompleteVectorField v :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun _ ↦ x, rfl, isMIntegralCurve_const (Subsingleton.elim (α := E) _ _)⟩

namespace TauCeti

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]

namespace IsCompleteVectorField

omit [BoundarylessManifold I M] in
/-- A complete `C¹` vector field `X` multiplied by a continuous nowhere vanishing function `a`
with `|a| ≤ c` is complete. -/
theorem smul_of_ne_zero_of_abs_le {X : (x : M) → TangentSpace I x}
    (hX : IsCompleteVectorField X)
    (hXd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {a : M → ℝ} (ha : Continuous a) (ha0 : ∀ x, a x ≠ 0) {c : ℝ} (hc : ∀ x, |a x| ≤ c) :
    IsCompleteVectorField fun x ↦ a x • X x :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    let ⟨γ, hγ0, hγ⟩ := hX.exists_isMIntegralCurve hXd x
    let ⟨ψ, hψ0, hψ⟩ := hγ.exists_homeomorph_isMIntegralCurve_comp_of_abs_le
      (ha.comp hγ.continuous) (fun t ↦ ha0 (γ t)) (fun t ↦ hc (γ t)) fun _ ↦ rfl
    ⟨γ ∘ ψ, by simp [hψ0, hγ0], hψ⟩

omit [BoundarylessManifold I M] in
/-- A complete `C¹` vector field `X` multiplied by a continuous function `a` with `0 < a ≤ c` is
complete. -/
theorem smul_of_pos_of_le {X : (x : M) → TangentSpace I x}
    (hX : IsCompleteVectorField X)
    (hXd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {a : M → ℝ} (ha : Continuous a) (hpos : ∀ x, 0 < a x) {c : ℝ} (hc : ∀ x, a x ≤ c) :
    IsCompleteVectorField fun x ↦ a x • X x :=
  hX.smul_of_ne_zero_of_abs_le hXd ha (fun x ↦ (hpos x).ne') fun x ↦
    (abs_of_pos (hpos x)).trans_le (hc x)

/-- A `C¹` vector field `w` is complete if, for every point `x` and every `T`, there is a compact
set `K` such that `w` agrees with a complete `C¹` vector field `v` at each point of the maximal
integral curve of `w` through `x`, at times in `[-T, T]`, that lies outside `K`. -/
theorem of_forall_exists_isCompact [CompleteSpace E] {v w : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v)
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hwd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    (h : ∀ (x : M) (T : ℝ), ∃ K : Set M, IsCompact K ∧
      ∀ t ∈ maximalIntegralCurveInterval w x ∩ Icc (-T) T, maximalIntegralCurve w x t ∉ K →
        w (maximalIntegralCurve w x t) = v (maximalIntegralCurve w x t)) :
    IsCompleteVectorField w := by
  classical
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  -- The flow of `v`, as a function of time and initial point, is continuous.
  have hΦ : Continuous fun p : ℝ × M ↦ flowOf v p.1 p.2 := by
    rw [flowOf_eq_globalFlow hvd hv]
    exact (globalFlow v hvd hv).cont'
  -- The trajectories of `v` are global integral curves.
  have hδ (y : M) : IsMIntegralCurve (fun s ↦ flowOf v s y) v := hv.isMIntegralCurve_flowOf hvd y
  have hγ := isMIntegralCurveOn_maximalIntegralCurve (x := x) hwd
  have h0 := zero_mem_maximalIntegralCurveInterval (x := x) hwd.contMDiffAt
  refine maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo hwd fun T ↦ ?_
  obtain ⟨K, hK, hKw⟩ := h x T
  refine ⟨_, (isCompact_Icc (a := -T) (b := T)).prod (hK.insert x) |>.image hΦ, ?_⟩
  have hK' : IsClosed (insert x K) := (hK.insert x).isClosed
  -- Up to time `T`, the curve is an integral curve of the field `w'` equal to `w` on `K ∪ {x}`
  -- and to `v` elsewhere.
  set w' : (y : M) → TangentSpace I y := (insert x K).piecewise w v
  have hvw' : EqOn w' v (insert x K)ᶜ := fun y hy ↦ piecewise_eq_of_notMem _ _ _ hy
  have hγ' : IsMIntegralCurveOn (maximalIntegralCurve w x) w'
      (maximalIntegralCurveInterval w x ∩ Icc (-T) T) := fun r hr ↦ by
    have hr' : w' (maximalIntegralCurve w x r) = w (maximalIntegralCurve w x r) := by
      by_cases hmem : maximalIntegralCurve w x r ∈ insert x K
      · exact piecewise_eq_of_mem _ _ _ hmem
      · exact (piecewise_eq_of_notMem _ _ _ hmem).trans
          (hKw r hr fun hK ↦ hmem (mem_insert_of_mem x hK)).symm
    rw [hr']
    exact (hγ r hr.1).mono inter_subset_left
  rintro t ⟨ht, htT, htT'⟩
  -- It is enough that the trajectory of `v` through `γ t` meets `K ∪ {x}` within time `T`.
  suffices ∃ s ∈ Icc (-T) T, flowOf v (-s) (maximalIntegralCurve w x t) ∈ insert x K by
    obtain ⟨s, hs, hsK⟩ := this
    exact ⟨(s, _), ⟨hs, hsK⟩, flowOf_flowOf_neg hvd hv s _⟩
  rcases le_total 0 t with h | h
  · obtain ⟨s, hs, hsK⟩ := (hγ'.mono fun r hr ↦
      ⟨ordConnected_maximalIntegralCurveInterval.out h0 ht hr, by linarith [hr.1], by
        linarith [hr.2]⟩).exists_mem_of_eqOn_compl hvd hK' hvw' h
      (by simp [maximalIntegralCurve_zero]) (hδ _) (flowOf_zero v _)
    exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rwa [neg_neg]⟩
  -- For negative times, reverse time, replacing `v` and `w'` by `-v` and `-w'`.
  have hγ'' : IsMIntegralCurveOn (fun r ↦ maximalIntegralCurve w x (-r)) (-w') (Icc 0 (-t)) :=
    hγ'.comp_neg.mono fun r hr ↦ mem_neg.2
      ⟨ordConnected_maximalIntegralCurveInterval.out ht h0 ⟨by linarith [hr.2], by
        linarith [hr.1]⟩, by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨s, hs, hsK⟩ := hγ''.exists_mem_of_eqOn_compl hvd.neg_section hK'
    (fun y hy ↦ congrArg Neg.neg (hvw' hy)) (neg_nonneg.2 h) (by simp [maximalIntegralCurve_zero])
    (δ := fun s ↦ flowOf v (-s) (maximalIntegralCurve w x t)) (hδ _).comp_neg (by simp)
  exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hsK⟩

/-- A `C¹` vector field `w` that agrees with a complete `C¹` vector field `v` off a compact set
is complete. -/
theorem of_eqOn_compl [CompleteSpace E] {v w : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v)
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hwd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hvw : EqOn w v Kᶜ) :
    IsCompleteVectorField w :=
  hv.of_forall_exists_isCompact hvd hwd fun _ _ ↦ ⟨K, hK, fun _ _ ht ↦ hvw ht⟩

/-- Let `v` be a complete `C¹` vector field, `U i` pairwise disjoint open sets and `K i` compact
sets such that every global integral curve of `v` that starts in `K i` stays in `U i` for times in
`[0, 1]`; in particular `K i ⊆ U i`. Then a `C¹` vector field `w` that agrees with `v` off
`⋃ i, K i` is complete. The sets need not be finitely many, nor locally finite. -/
theorem of_eqOn_compl_iUnion [CompleteSpace E] {v w : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v)
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hwd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    {ι : Type*} {U K : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U))
    (hK : ∀ i, IsCompact (K i))
    (hvU : ∀ i, ∀ δ : ℝ → M, IsMIntegralCurve δ v → δ 0 ∈ K i → ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ U i)
    (hvw : EqOn w v (⋃ i, K i)ᶜ) :
    IsCompleteVectorField w := by
  have hKU : ∀ i, K i ⊆ U i := fun i ↦
    hv.subset_of_forall_isMIntegralCurve hvd zero_le_one (hvU i)
  refine hv.of_forall_exists_isCompact hvd hwd fun x T ↦ ?_
  set J := maximalIntegralCurveInterval w x ∩ Icc (-T) T
  set γ := maximalIntegralCurve w x
  have hγ : IsMIntegralCurveOn γ w (maximalIntegralCurveInterval w x) :=
    isMIntegralCurveOn_maximalIntegralCurve hwd
  -- The indices of the sets `K i` that `γ` meets at times in `J`.
  set S := {i | ∃ t ∈ J, γ t ∈ K i}
  choose! τ hτ using fun i (hi : i ∈ S) ↦ hi
  -- Times at which `γ` lies in two different sets `K i` are more than `1` apart.
  have hsep {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hle : τ i ≤ τ j) :
      1 < τ j - τ i := by
    refine IsMIntegralCurveOn.lt_sub_of_eqOn_diff hv hvd (hK i).isClosed (hU i)
      (fun y hy ↦ hvw fun hy' ↦ ?_) (hvU i) hle (hγ.mono ?_) (hτ i hi).2
      fun h ↦ (hUd hij).ne_of_mem h (hKU j (hτ j hj).2) rfl
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
      rcases eq_or_ne k i with rfl | hki
      · exact hy.2 hk
      · exact (hUd hki).ne_of_mem (hKU k hk) hy.1 rfl
    · exact ordConnected_maximalIntegralCurveInterval.out (hτ i hi).1.1 (hτ j hj).1.1
  -- So `γ` meets finitely many of them: their times have pairwise distinct integer parts.
  have hS : S.Finite := by
    refine Finite.of_finite_image (f := fun i ↦ ⌊τ i⌋) ((finite_Icc ⌊-T⌋ ⌊T⌋).subset ?_)
      fun i hi j hj hij ↦ ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Int.floor_mono (hτ i hi).1.2.1, Int.floor_mono (hτ i hi).1.2.2⟩
    by_contra hne
    have := Int.abs_sub_lt_one_of_floor_eq_floor hij
    rcases le_total (τ i) (τ j) with hle | hle
    · linarith [hsep hi hj hne hle, neg_abs_le (τ i - τ j)]
    · linarith [hsep hj hi (Ne.symm hne) hle, le_abs_self (τ i - τ j)]
  refine ⟨⋃ i ∈ S, K i, hS.isCompact_biUnion fun i _ ↦ hK i, fun t ht htK ↦ hvw fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact htK (mem_biUnion ⟨t, ht, hi⟩ hi)

end IsCompleteVectorField

/-- Near a zero `p` of a `C¹` vector field `v`, every global integral curve of `v` stays in a
given neighbourhood `U` of `p` for times in a given compact set `S`: for `y` near `p`, every
global integral curve `γ` of `v` with `γ 0 = y` satisfies `γ t ∈ U` for `t ∈ S`. The field need
not be complete. -/
theorem eventually_forall_mem_of_eq_zero [CompleteSpace E]
    {v : (x : M) → TangentSpace I x}
    (hvd : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M}
    (hp : v p = 0) {U : Set M} (hU : U ∈ 𝓝 p) {S : Set ℝ} (hS : IsCompact S) :
    ∀ᶠ y in 𝓝 p, ∀ γ : ℝ → M, IsMIntegralCurve γ v → γ 0 = y → ∀ t ∈ S, γ t ∈ U := by
  have hO := (isOpen_setOf_mem_flowDomain_and_flowOf_mem hvd (U := interior U)
    isOpen_interior).preimage continuous_swap
  -- By the tube lemma, for `y` near `p` the flow lines through `y` stay in `interior U` on `S`.
  filter_upwards [(hS.isOpen_setOfPred_forall_prodMk_mem hO).mem_nhds
    fun t _ ↦ ⟨mem_flowDomain_of_eq_zero hp t, by
      rw [Prod.fst_swap, Prod.snd_swap, hvd.contMDiffAt.flowOf_eq_self_of_eq_zero hp]
      exact mem_interior_iff_mem_nhds.2 hU⟩] with y hy γ hγ hγ0 t ht
  rw [← hγ.flowOf_eq (fun _ ↦ hvd.contMDiffAt) t, hγ0]
  exact interior_subset (hy t ht).2

end TauCeti

end

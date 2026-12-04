/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.NumberTheory.Real.Irrational
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Manifold.Morse.ConvexCombination
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Topology.Compactness.Paracompact

/-!
# Distinct critical values of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold and `b` a strictly increasing
sequence of regular values of `f` tending to infinity. This file builds a Weinstein homotopy
`t ↦ (ω, X, F t)`, with the form and the field fixed, that starts at `f`, moves the function by
less than a given `ε`, keeps each `b k` a regular value, creates no critical point, keeps `f`
Morse if it is, and ends at a function whose values at its critical points are pairwise distinct.

The construction follows that of `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`
(`Handle/Homotopy/BirthDeath.lean`). The critical points of `f` are isolated, so their singletons
form a locally finite family (`IsGeneralizedMorse.locallyFinite_singleton_criticalPoints`), which
is countable on the σ-compact manifold `M`. Around each critical point `p` take an open set, the
sets pairwise disjoint and locally finite, inside a window of values around `f p` that misses
the `b k`, and small enough that the flow of `X` does not leave it within a unit of time.
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_add_const_eq_nhds` gives, inside each such set,
a bound `δ₀ p > 0` such that the value at `p` can be shifted by any `δ` with `|δ| < δ₀ p`. The new
values `c p ∈ (f p - δ₀ p, f p + δ₀ p)` are chosen pairwise distinct
(`Real.exists_injective_forall_mem_Ioo`), and the local homotopies are glued by
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite`, the field fixed. A critical
point of the end lies at a critical point `p` of `f`, near which the end is `f` plus a constant,
with value `c p`.

The shifts are not chosen one at a time in the order of the critical values: since the
critical points are countable, one choice gives them all.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_injOn_criticalPoints`:
  a Weinstein homotopy, the form and the field fixed, to a function that is injective on its
  critical points.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Metric Filter Function TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Distinct critical values.** Let `(ω, X, f)` be a Weinstein structure on a Hausdorff
manifold, `b` a strictly increasing sequence of regular values of `f` tending to infinity, and
`ε > 0`. There is a Weinstein homotopy `t ↦ (ω, X, F t)`, with the form and the field fixed, such
that `F 0 = f`, `|F t - f| < ε`, each `b k` is a regular value of every `F t`, every critical
point of an `F t` is one of `f`, `F 1` is Morse if `f` is, and `F 1` takes pairwise distinct
values at its critical points. -/
theorem exists_isWeinsteinHomotopy_injOn_criticalPoints (hW : IsWeinsteinStructure ω X f)
    {b : ℕ → ℝ} (hb : StrictMono b) (hb' : Tendsto b atTop atTop)
    (hbf : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (b k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F ∧ F 0 = f ∧
      (∀ t x, |F t x - f x| < ε) ∧ (∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) (b k)) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (F t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (IsMorse 𝓘(ℝ, E) f → IsMorse 𝓘(ℝ, E) (F 1)) ∧
      InjOn (F 1) (criticalPoints 𝓘(ℝ, E) (F 1)) := by
  have := hW.isProperMap.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hfc := hW.isGeneralizedMorse.contMDiff.continuous
  set P : Set M := criticalPoints 𝓘(ℝ, E) f
  -- The barrier has finitely many terms below each level, and none at a critical value, so a
  -- window around the value at each critical point misses it.
  have hbfin (c : ℝ) : (range b ∩ Iic c).Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb'.eventually_gt_atTop c)
    refine ((finite_Iio N).image b).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hc⟩
    exact ⟨k, not_le.1 fun hk ↦ (hN k hk).not_ge hc, rfl⟩
  have hwin (p : M) (hp : p ∈ P) :
      ∃ w > 0, w ≤ ε / 4 ∧ ∀ k, b k ∉ Ioo (f p - w) (f p + w) := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (hbfin (f p + 1)).isClosed.isOpen_compl (f p)
      fun h ↦ by
        obtain ⟨k, hk⟩ := h.1
        exact isRegularValue_iff_notMem_image_criticalPoints.1 (hbf k) ⟨p, hp, hk.symm⟩
    have h₁ := min_le_left (min δ 1) (ε / 4)
    have h₂ := min_le_left δ 1
    have h₃ := min_le_right δ 1
    refine ⟨min (min δ 1) (ε / 4), lt_min (lt_min hδ one_pos) (by positivity), min_le_right _ _,
      fun k hk ↦ hδs ?_ ⟨⟨k, rfl⟩, mem_Iic.2 (by linarith [hk.2])⟩⟩
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hk.1, hk.2]
  choose! w hw hwε hbw using hwin
  -- The critical points are countable, and have pairwise disjoint, locally finite open
  -- neighbourhoods inside the windows.
  have hlf := hW.isGeneralizedMorse.locallyFinite_singleton_criticalPoints
  have : Countable P := countable_univ_iff.1 (hlf.countable_univ fun _ ↦ singleton_nonempty _)
  obtain ⟨O, hOo, hOp, hOd, -, hOlf⟩ := hlf.exists_isOpen_superset_pairwise_disjoint
    (fun _ ↦ isClosed_singleton)
    (fun i j hij ↦ disjoint_singleton.2 (Subtype.coe_injective.ne hij)) isClosed_empty
    (fun _ ↦ disjoint_empty _)
  set V : P → Set M := fun i ↦ f ⁻¹' Ioo (f i - w i) (f i + w i) ∩ O i
  have hVo (i : P) : IsOpen (V i) := (isOpen_Ioo.preimage hfc).inter (hOo i)
  have hpV (i : P) : (i : M) ∈ V i := ⟨by simpa using hw i i.property, hOp i rfl⟩
  have hVd : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    (hOd hij).mono inter_subset_right inter_subset_right
  have hVlf : LocallyFinite V := hOlf.subset fun i ↦ inter_subset_right
  -- Near each critical point, the integral curves of `X` stay in its open set for a unit of time.
  have hflow (i : P) : ∀ᶠ y in 𝓝 (i : M), ∀ γ : ℝ → M, IsMIntegralCurve γ X → γ 0 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V i :=
    eventually_forall_mem_of_eq_zero (hW.contMDiff_field.of_le (by simp))
      (hW.isGradientLike.eq_zero_iff.2 i.property) ((hVo i).mem_nhds (hpV i)) isCompact_Icc
  -- The shifts allowed at each critical point, and pairwise distinct new values.
  have hloc (i : P) := hW.exists_isWeinsteinHomotopy_add_const_eq_nhds (i : M)
    (isOpen_interior.inter (hVo i)) ⟨mem_interior_iff_mem_nhds.2 (hflow i), hpV i⟩
    (hw i i.property)
  choose δ₀ hδ₀ K hK hKV hpK hFδ using hloc
  obtain ⟨c, hci, hc⟩ := Real.exists_injective_forall_mem_Ioo
    (a := fun i : P ↦ f i - δ₀ i) (b := fun i ↦ f i + δ₀ i) fun i ↦ by linarith [hδ₀ i]
  have hδ (i : P) : |c i - f i| < δ₀ i :=
    abs_sub_lt_iff.2 ⟨by linarith [(hc i).2], by linarith [(hc i).1]⟩
  choose Fi hi hFi0 hFi hFi1 hFiK hcrit hreg using fun i ↦ hFδ i (c i - f i) (hδ i)
  have hKV' (i : P) : K i ⊆ V i := (hKV i).trans inter_subset_right
  have hFlt (i : P) (t : unitInterval) (x : M) : |Fi i t x - f x| < ε / 2 := by
    by_cases hx : x ∈ K i
    · have h1 := hFiK i t ⟨x, hx, rfl⟩
      have h2 := (hKV' i hx).1
      simp only [mem_preimage, mem_Ioo] at h1 h2
      rw [abs_sub_lt_iff]
      constructor <;> linarith [hwε i i.property]
    · rw [hFi i t x hx, sub_self, abs_zero]
      exact half_pos hε
  -- Glue the local homotopies, the field fixed.
  obtain ⟨Xt, Ft, hH, -, -, hFV, hFf, hX0, hF0, hFbd, hbreg⟩ :=
    hW.exists_isWeinsteinHomotopy_of_locallyFinite (U := V) hVo hVd hK (hVlf.subset hKV')
      (fun i γ hγ h0 t ht ↦ interior_subset (hKV i h0).1 γ hγ rfl t ht) hi
      (fun _ _ _ _ ↦ rfl) hFi (fun i t x ↦ (hFlt i t x).le) hb hb' hbf
      (fun i k t ↦ hreg i (b k) (hbf k) (hbw i i.property k) t)
  obtain rfl : Xt = fun _ ↦ X := funext fun t ↦ hX0 t fun _ ↦ rfl
  -- Every critical point of an `Ft t` is one of `f`.
  have hcritP (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (Ft t) ⊆ P := fun x hx ↦ by
    by_cases hxK : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxK
      exact (hcrit i t x hi ((hFV i t x hi).mem_criticalPoints_iff.1 hx)).2
    · exact (hFf t x hxK).mem_criticalPoints_iff.1 hx
  -- At the end, the value at a critical point `i` of `f` is `c i`.
  have hF1 (i : P) : Ft 1 i = c i := by
    rw [(hFV i 1 i (interior_subset (hpK i))).eq_of_nhds, (hFi1 i).eq_of_nhds, add_sub_cancel]
  have hW1 := hH.isWeinsteinStructure 1
  refine ⟨Ft, hH, hF0 0 hFi0, fun t x ↦ (hFbd t x).trans_lt (max_lt (half_lt_self hε) hε),
    hbreg, hcritP, fun hM ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · -- A critical point of `Ft 1` is a nondegenerate critical point of `f`, and `X` is
    -- gradient-like for both functions.
    refine isMorseOn_univ.1 <| isMorseOn_iff_criticalPoints.2
      ⟨hW1.isGeneralizedMorse.contMDiff.contMDiffOn, fun x _ hx ↦ ?_⟩
    exact (hM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (hcritP 1 hx)).of_isGradientLikeAt
      ((hW1.isGeneralizedMorse.contMDiff.contMDiffAt.contDiffAt_comp_extChartAt_symm).of_le
        (by simp))
      (hW.isGradientLike.isGradientLikeAt x) (hW1.isGradientLike.isGradientLikeAt x)
      (hW.mdifferentiableAt_field x)
  · have h := (hF1 ⟨x, hcritP 1 hx⟩).symm.trans (hxy.trans (hF1 ⟨y, hcritP 1 hy⟩))
    exact congrArg Subtype.val (hci h)

end IsWeinsteinStructure

end SymplecticGeometry

end

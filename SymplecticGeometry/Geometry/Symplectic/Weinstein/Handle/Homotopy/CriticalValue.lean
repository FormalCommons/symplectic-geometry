/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Topology.Instances.Real
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Manifold.Morse.ConvexCombination
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.BirthDeath

/-!
# Distinct critical values of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `b` a strictly increasing
sequence of regular values of `f` tending to infinity, and `U` an open set containing every
critical point of `f`. This file builds a Weinstein homotopy `t ↦ (ω, X, F t)`, with the form and
the field fixed, that starts at `f`, changes the function only inside `U` and there by less than
a given `ε`, keeps each `b k` a regular value, creates no critical point, keeps `f`
Morse if it is, and ends at a function whose values at its critical points are pairwise distinct.

The construction follows that of `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`
(`Handle/Homotopy/BirthDeath.lean`). The critical points of `f` are isolated, so their singletons
form a locally finite family (`IsGeneralizedMorse.locallyFinite_singleton_criticalPoints`), which
is countable on the σ-compact manifold `M`. Around each critical point `p`,
`IsWeinsteinStructure.exists_isOpen_pairwise_disjoint_window` gives an open set, the sets
pairwise disjoint and locally finite, inside `U` and inside a window of values around `f p` that
misses the `b k`, and small enough that the flow of `X` does not leave it within a unit of time.
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_add_const_eq_nhds` gives, inside each such set,
a bound `δ₀ p > 0` such that the value at `p` can be shifted by any `δ` with `|δ| < δ₀ p`. The new
values `c p ∈ (f p - δ₀ p, f p + δ₀ p)` are chosen pairwise distinct
(`Real.exists_injective_forall_mem_Ioo`), and the local homotopies are glued by
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite`, the field fixed. A critical
point of the end lies at a critical point `p` of `f`, near which the end is `f` plus a constant,
with value `c p`. Off `U` none of the local homotopies changes `f`, so neither does the glued
one.

The shifts are not chosen one at a time in the order of the critical values: since the
critical points are countable, one choice gives them all.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_injOn_criticalPoints`:
  a Weinstein homotopy, the form and the field fixed and the function fixed off a given open set
  containing the critical points, to a function that is injective on its critical points.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints`:
  for a Weinstein structure with every critical point below a level `a`, the removal of the
  birth–death points (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`) followed by the
  homotopy above, both inside `{f < a}`: the form fixed, nothing moved on `{f ≥ a}`, ending at a
  Morse function with distinct critical values.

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
manifold, `b` a strictly increasing sequence of regular values of `f` tending to infinity, `U` an
open set containing every critical point of `f`, and `ε > 0`. There is a Weinstein homotopy
`t ↦ (ω, X, F t)`, with the form and the field fixed, such that `F 0 = f`, every `F t` equals `f`
off `U`, `|F t - f| < ε`, each `b k` is a regular value of every `F t`, every critical
point of an `F t` is one of `f`, `F 1` is Morse if `f` is, and `F 1` takes pairwise distinct
values at its critical points. -/
theorem exists_isWeinsteinHomotopy_injOn_criticalPoints (hW : IsWeinsteinStructure ω X f)
    {b : ℕ → ℝ} (hb : StrictMono b) (hb' : Tendsto b atTop atTop)
    (hbf : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (b k)) {U : Set M} (hU : IsOpen U)
    (hPU : criticalPoints 𝓘(ℝ, E) f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : unitInterval → M → ℝ, IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) F ∧ F 0 = f ∧
      (∀ t, ∀ x ∉ U, F t x = f x) ∧ (∀ t x, |F t x - f x| < ε) ∧
      (∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) (b k)) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (F t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (IsMorse 𝓘(ℝ, E) f → IsMorse 𝓘(ℝ, E) (F 1)) ∧
      InjOn (F 1) (criticalPoints 𝓘(ℝ, E) (F 1)) := by
  have := hW.isProperMap.sigmaCompactSpace
  set P : Set M := criticalPoints 𝓘(ℝ, E) f
  -- The critical points are countable.
  have : Countable P := countable_univ_iff.1
    (hW.isGeneralizedMorse.locallyFinite_singleton_criticalPoints.countable_univ
      fun _ ↦ singleton_nonempty _)
  -- Pairwise disjoint, locally finite open sets around the critical points, inside `U` and
  -- windows of values that miss the barrier, which the flow of `X` does not leave within a unit
  -- of time.
  obtain ⟨w, V, hVo, hVd, hVlf, hpV, hVw, hwε, hbw, hflow⟩ :=
    hW.exists_isOpen_pairwise_disjoint_window hb' hbf (by positivity : 0 < ε / 4) hU
      subset_rfl hPU
  -- The shifts allowed at each critical point, and pairwise distinct new values.
  have hloc (i : P) := hW.exists_isWeinsteinHomotopy_add_const_eq_nhds (i : M)
    (isOpen_interior.inter (hVo i)) ⟨mem_interior_iff_mem_nhds.2 (hflow i), hpV i⟩
    (hwε i).1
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
      have h2 := (hVw i (hKV' i hx)).2
      simp only [mem_preimage, mem_Ioo] at h1 h2
      rw [abs_sub_lt_iff]
      constructor <;> linarith [(hwε i).2]
    · rw [hFi i t x hx, sub_self, abs_zero]
      exact half_pos hε
  -- Glue the local homotopies, the field fixed.
  obtain ⟨Xt, Ft, hH, -, hoff, hFV, hFf, hX0, hF0, hFbd, hbreg⟩ :=
    hW.exists_isWeinsteinHomotopy_of_locallyFinite (U := V) hVo hVd hK (hVlf.subset hKV')
      (fun i γ hγ h0 t ht ↦ interior_subset (hKV i h0).1 γ hγ rfl t ht) hi
      (fun _ _ _ _ ↦ rfl) hFi (fun i t x ↦ (hFlt i t x).le) hb hb' hbf
      (fun i k t ↦ hreg i (b k) (hbf k) (hbw i k) t)
  obtain rfl : Xt = fun _ ↦ X := funext fun t ↦ hX0 t fun _ ↦ rfl
  -- Off `U`, no local homotopy changes `f`.
  have hUK {x : M} (hx : x ∉ U) : x ∉ ⋃ i, K i := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hx (hVw i (hKV' i hi)).1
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
  refine ⟨Ft, hH, hF0 0 hFi0, fun t x hx ↦ (hoff t x (hUK hx)).2,
    fun t x ↦ (hFbd t x).trans_lt (max_lt (half_lt_self hε) hε), hbreg, hcritP,
    fun hM ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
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

/-- **A Morse function with distinct critical values, fixed above a level.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold all of whose critical points lie in `{f < a}`, and
`ε > 0`. There is a Weinstein homotopy `t ↦ (ω, Xt t, Ft t)` from `(ω, X, f)`, with the form
fixed, such that:
* on `{f ≥ a}`, every `Xt t` is `X` and every `Ft t` is `f`;
* `|Ft t - f| < ε` everywhere;
* every critical point of every `Ft t` is a critical point of `f`;
* every regular value of `f` above `a + ε` is a regular value of every `Ft t`;
* `Ft 1` is a Morse function taking pairwise distinct values at its critical points. -/
theorem exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints
    (hW : IsWeinsteinStructure ω X f) {a : ℝ} (ha : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (Ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft ∧ Xt 0 = X ∧ Ft 0 = f ∧
      (∀ t x, a ≤ f x → Xt t x = X x ∧ Ft t x = f x) ∧ (∀ t x, |Ft t x - f x| < ε) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (Ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v → a + ε < v →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (Ft t) v) ∧
      IsMorse 𝓘(ℝ, E) (Ft 1) ∧ InjOn (Ft 1) (criticalPoints 𝓘(ℝ, E) (Ft 1)) := by
  set U := (hW.sublevelOpens a : Set M)
  have hU : IsOpen U := (hW.sublevelOpens a).isOpen
  have hmemU {x : M} : x ∈ U ↔ f x < a := hW.mem_sublevelOpens
  rw [← hW.coe_sublevelOpens] at ha
  obtain ⟨b, hb, hb', -, hbreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_notMem hW.isProperMap
      (bddAbove_empty (α := ℝ))
  -- Remove the birth–death points, then separate the critical values, both off `U` and within
  -- `ε / 2`.
  obtain ⟨X₁, F₁, hH₁, hX₁0, hF₁0, hoff₁, hε₁, hreg₁, hcrit₁, hmorse₁⟩ :=
    hW.exists_isWeinsteinHomotopy_isMorse hb hb' hbreg hU (fun _ ⟨φ⟩ ↦ ha φ.mem_criticalPoints)
      (half_pos hε)
  obtain ⟨F₂, hH₂, hF₂0, hoff₂, hε₂, -, hcrit₂, hmorse₂, hinj⟩ :=
    (hH₁.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_injOn_criticalPoints hb hb'
      (fun k ↦ hreg₁ k 1) hU ((hcrit₁ 1).trans ha) (half_pos hε)
  have hF₂f (t : unitInterval) (x : M) (hx : x ∉ U) : F₂ t x = f x :=
    (hoff₂ t x hx).trans (hoff₁ 1 x hx).2
  have hF₁ε (t : unitInterval) (x : M) : |F₁ t x - f x| < ε :=
    (hε₁ t x).trans (half_lt_self hε)
  have hF₂ε (t : unitInterval) (x : M) : |F₂ t x - f x| < ε := by
    have := abs_sub_lt_iff.1 (hε₂ t x)
    have := abs_sub_lt_iff.1 (hε₁ 1 x)
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  -- A function equal to `f` off `U` and within `ε` of it has the regular values of `f` above
  -- `a + ε`, and maps `U` below `a + ε`.
  have hreg (g : M → ℝ) (h₁ : ∀ x ∉ U, g x = f x) (h₂ : ∀ x, |g x - f x| < ε) {v : ℝ}
      (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v) (hav : a + ε < v) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g v := by
    refine hv.of_eqOn_of_le hav (fun x hx ↦ h₁ x fun h ↦ ?_) fun x hx ↦ ?_
    · have : a + ε < f x := hx
      have : f x < a := hmemU.1 h
      linarith
    · by_cases hxU : x ∈ U
      · have : f x < a := hmemU.1 hxU
        linarith [(abs_sub_lt_iff.1 (h₂ x)).1]
      · rw [h₁ x hxU]
        exact hx
  have hUS (g : M → ℝ) (h₂ : ∀ x, |g x - f x| < ε) : g '' U ⊆ Iic (a + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    have : f x < a := hmemU.1 hx
    exact mem_Iic.2 (by linarith [(abs_sub_lt_iff.1 (h₂ x)).1])
  obtain ⟨hG, -, hGoff, -, hGreg⟩ := hH₁.trans_of_isRegularValue_of_notMem (C := U) (K := U)
    hH₂ rfl rfl hF₂0.symm bddAbove_Iic
    (fun t x hx ↦ ⟨rfl, by rw [(hoff₁ t x hx).1, hX₁0], by rw [(hoff₁ t x hx).2, hF₁0]⟩)
    (fun t x hx ↦ ⟨rfl, rfl, by rw [hoff₂ t x hx, hF₂0]⟩) (fun t ↦ hUS _ (hF₁ε t))
    (fun t ↦ hUS _ (hF₂ε t))
    (fun v hv hvS t ↦ hreg _ (fun x hx ↦ (hoff₁ t x hx).2) (hF₁ε t) (hF₁0 ▸ hv) (not_le.1 hvS))
    (fun v hv hvS t ↦ hreg _ (hF₂f t) (hF₂ε t) (hF₁0 ▸ hv) (not_le.1 hvS))
  rw [collaredConcat_const] at hG
  refine ⟨_, _, hG, by simp [hX₁0], by simp [hF₁0], fun t x hx ↦ ?_,
    collaredConcat_mem (s := {g : M → ℝ | ∀ x, |g x - f x| < ε}) hF₁ε hF₂ε,
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f}) hcrit₁
      fun t ↦ (hcrit₂ t).trans (hcrit₁ 1),
    fun v hv hav ↦ hGreg v (hF₁0 ▸ hv) hav.not_ge,
    by simpa only [collaredConcat_one] using hmorse₂ hmorse₁,
    by simpa only [collaredConcat_one] using hinj⟩
  obtain ⟨-, h₂, h₃⟩ := hGoff t x fun h ↦ (hmemU.1 (h.elim id id)).not_ge hx
  exact ⟨h₂.trans (congrFun hX₁0 x), h₃.trans (congrFun hF₁0 x)⟩

end IsWeinsteinStructure

end SymplecticGeometry

end

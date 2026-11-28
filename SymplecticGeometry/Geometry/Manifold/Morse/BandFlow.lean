/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.NormalizedMetric
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import SymplecticGeometry.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Core.Compression
import SymplecticGeometry.Geometry.Manifold.Morse.UnstableSet
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import Mathlib.Dynamics.OmegaLimit

/-!
# Descending flows across a band with a set removed

Let `f` be a smooth real function on a boundaryless finite-dimensional manifold `M`, let `a ≤ b`,
and let `W ⊆ M` be a set out of which `f` cannot be left upwards: every point `y ∈ W` lies in a
subset `D ⊆ W` on whose frontier `f` is everywhere smaller than `f y`, for instance a union of
discs around local maxima of `f` (`SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`).
Along a flow on which `f` never increases, the complement of such a `W` is forward invariant
(`Flow.isForwardInvariant_compl_of_forall_frontier_lt`); both facts are proved in
`SymplecticGeometry/Dynamics/Flow/Lyapunov.lean`.

If moreover the band with `W` removed, `f⁻¹[a, b] \ W`, is compact and has no critical point of
`f`, there is a smooth flow along which `f` never increases, which keeps the complement of `W`,
and which lowers `f` at unit speed through the band off `W`
(`exists_flow_apply_eq_sub_diff`). Points of `W` itself may be critical, and the band inside `W`
need not be compact. For `W = ∅` this is `TauCeti.exists_flow_apply_eq_sub`. The proof takes the
flow of `TauCeti.exists_flow_apply_eq_sub_of_isCompact` for the compact set `f⁻¹[a, b] \ W` and
follows the proof of `TauCeti.exists_flow_apply_eq_sub`, with the invariance of the complement of
`W` keeping the orbit inside that compact set. In particular the time-`(b - a)` map pushes
`{f ≤ b} \ W` into `{f ≤ a} \ W` (`exists_flow_mapsTo_sublevel_diff`).

Across one critical level `c` the band can no longer be pushed below `c`: the flow then carries
`{f ≤ c + ε} \ W` into any open neighbourhood of `{f ≤ c - δ} \ W` together with the descending
cells of the critical points of level `c` off `W`, for every small `δ > 0`
(`exists_morseChart_flow_mapsTo_sublevel_union_cells`, on a compact manifold modelled on an inner
product space `E`, the critical points of the band off `W` being nondegenerate). The cells are
the closed balls of radius `√(2δ)` in the coordinates of negative weight of Morse charts `φ p`.
The flow is that of half the negative gradient `X` for a metric which is Euclidean in the
normalized coordinates of these charts (Tau Ceti's
`IsCompact.exists_contMDiffRiemannianMetric_isNormalizedEuclidean`), so that `X` is the linear
field of each chart; the setup of this metric and of `X` follows the proof of Tau Ceti's
`TauCeti.IsMorse.exists_contMDiffRiemannianMetric_isNormalizedEuclidean`. The compact set
`{f ≤ c + ε} \ W` is forward invariant, and its ω-limit set lies in `{f ≤ c - δ}` together with the
parts above `c - δ` of the unstable sets of the critical points of level `c`
(`TauCeti.omegaLimit_globalFlow_subset_union_unstableSet`), which lie in the cells
(`TauCeti.MorseChart.unstableSet_inter_lt_subset_image_closedBall`). A late time map of the flow
then carries the set into the neighbourhood, as in the proof of
`TauCeti.exists_diffeotopy_mapsTo_of_omegaLimit_subset` (`Morse/Core/Compression.lean`).

## Main declarations

* `exists_flow_apply_eq_sub_diff`: a descending flow lowering `f` at unit speed through
  `f⁻¹[a, b] \ W`.
* `exists_flow_mapsTo_sublevel_diff`: its time-`(b - a)` map carries `{f ≤ b} \ W` into
  `{f ≤ a} \ W`.
* `exists_morseChart_flow_mapsTo_sublevel_union_cells`: across one critical level, a late time
  map of a descending flow carries `{f ≤ c + ε} \ W` into each open set containing
  `{f ≤ c - δ} \ W` and the descending cells.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorems 3.1 and 3.2, Remark 3.4.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ} {W : Set M}

/-- **A unit-speed descending flow across a band with a set removed.** Let `f` be smooth, and let
every point `y` of `W` lie in a subset `D ⊆ W` on whose frontier `f` is smaller than `f y`. If
`f⁻¹[a, b] \ W` is compact and contains no critical point of `f`, there is a flow `φ` on `M`,
jointly smooth in time and space, along which `f` never increases, for which the complement of
`W` is forward invariant, along which `f` strictly decreases from every point of
`f⁻¹[a, b] \ W`, and which lowers `f` at unit speed off `W`: if `x ∉ W`, `f x ≤ b`, `t ≥ 0` and
`f x - t ≥ a`, then `f (φ t x) = f x - t`. For `W = ∅` this is `TauCeti.exists_flow_apply_eq_sub`.
-/
theorem exists_flow_apply_eq_sub_diff (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y)
    (hcompact : IsCompact (f ⁻¹' Icc a b \ W))
    (hreg : ∀ x ∉ W, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ IsForwardInvariant φ Wᶜ ∧
      (∀ x t, x ∉ W → a ≤ f x → f x ≤ b → 0 < t → f (φ t x) < f x) ∧
      ∀ x t, x ∉ W → 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t := by
  obtain ⟨φ, hφs, hanti, U, hU, hKU, hφU⟩ :=
    TauCeti.exists_flow_apply_eq_sub_of_isCompact hf hcompact fun x hx ↦ hreg x hx.2 hx.1.1 hx.1.2
  have hmaps := φ.isForwardInvariant_compl_of_forall_frontier_lt hanti hW
  -- After a time at which its orbit is in `U`, the orbit of `x` stays in `U` for a while.
  have hnear : ∀ x u, φ u x ∈ U → ∃ v, u < v ∧ ∀ s ∈ Ico u v, φ s x ∈ U := fun x u hu ↦
    exists_Ico_subset_of_mem_nhds ((hU.preimage (φ.continuous continuous_id
      continuous_const)).mem_nhds hu) ⟨u + 1, by linarith⟩
  refine ⟨φ, hφs, hanti, hmaps, fun x t hxW hxa hxb ht ↦ ?_, fun x t hxW ht hxt hxb ↦ ?_⟩
  · obtain ⟨v, hv, hvU⟩ := hnear x 0 (by rw [φ.map_zero_apply]; exact hKU ⟨⟨hxa, hxb⟩, hxW⟩)
    have hs : 0 < min (v / 2) t := lt_min (by linarith) ht
    have h := hφU x 0 (min (v / 2) t) hs.le fun s hs' ↦
      hvU s ⟨hs'.1, hs'.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
    rw [φ.map_zero_apply] at h
    calc f (φ t x) ≤ f (φ (min (v / 2) t) x) := hanti x (min_le_right _ _)
      _ < f x := by linarith
  -- The times `u` with `f (φ u x) = f x - u` form a closed set containing `0`, and from such a
  -- time before `t` the orbit runs in `f⁻¹[a, b] \ W`, hence in `U`, for a while.
  let S := {u : ℝ | f (φ u x) = f x - u}
  have hS : IsClosed S := isClosed_eq (hf.continuous.comp
    (φ.continuous continuous_id continuous_const)) (continuous_const.sub continuous_id)
  suffices Icc 0 t ⊆ S from this ⟨ht, le_rfl⟩
  refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp [S]) ?_
  rintro u ⟨hu, hu0, hut⟩
  have hu' : f (φ u x) = f x - u := hu
  obtain ⟨v, huv, hvU⟩ := hnear x u
    (hKU ⟨⟨by rw [hu']; linarith, by rw [hu']; linarith⟩, hmaps hu0 hxW⟩)
  filter_upwards [Ioo_mem_nhdsGT huv] with s hs
  have h := hφU x u s hs.1.le fun r hr ↦ hvU r ⟨hr.1, hr.2.trans_lt hs.2⟩
  simp only [S, mem_ofPred_eq]
  linarith

/-- **Pushing a band with a set removed down.** Under the hypotheses of
`exists_flow_apply_eq_sub_diff`, and for `a ≤ b`, there is a flow `φ` on `M`, jointly smooth in
time and space, along which `f` never increases, for which the complement of `W` is forward
invariant, and whose time-`(b - a)` map carries `{f ≤ b} \ W` into `{f ≤ a} \ W`. -/
theorem exists_flow_mapsTo_sublevel_diff (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y)
    (hcompact : IsCompact (f ⁻¹' Icc a b \ W))
    (hreg : ∀ x ∉ W, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      (∀ x, Antitone fun t ↦ f (φ t x)) ∧ IsForwardInvariant φ Wᶜ ∧
      MapsTo (φ (b - a)) (f ⁻¹' Iic b \ W) (f ⁻¹' Iic a \ W) := by
  obtain ⟨φ, hφs, hanti, hmaps, -, hsub⟩ := exists_flow_apply_eq_sub_diff hf hW hcompact hreg
  refine ⟨φ, hφs, hanti, hmaps, fun x hx ↦ ?_⟩
  simp only [mem_sdiff, mem_preimage, mem_Iic] at hx ⊢
  obtain ⟨hxb, hxW⟩ := hx
  refine ⟨?_, hmaps (sub_nonneg.2 hab) hxW⟩
  rcases le_total a (f x) with hax | hxa
  · calc f (φ (b - a) x) ≤ f (φ (f x - a) x) := hanti x (by linarith)
      _ = a := by rw [hsub x _ hxW (by linarith) (by linarith) hxb]; ring
  · calc f (φ (b - a) x) ≤ f (φ 0 x) := hanti x (by linarith)
      _ ≤ a := by rwa [φ.map_zero_apply]

end SymplecticGeometry

namespace SymplecticGeometry

open Bundle Filter TauCeti TauCeti.Manifold
open scoped omegaLimit

section CriticalLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ} {W : Set M}

/-- **A descending flow across one critical level, with a set removed.** Let `f` be smooth on a
compact manifold, and let `W` be an open set out of which `f` cannot be left upwards, as in
`exists_flow_mapsTo_sublevel_diff`. Let `ε > 0` be such that the critical points of `f` off `W`
in `f⁻¹[c - ε, c + ε]` all lie on the level `c` and are nondegenerate. Then there are Morse charts
`φ p` at these critical points `p`, whose sources have pairwise disjoint closures, a flow `Φ`
on `M`, jointly smooth in time and space, along which `f` never increases and for which the
complement of `W` is forward invariant, and `δ₀ ∈ (0, ε]` with the following property. For
`0 < δ ≤ δ₀`, call descending cell of `p` the set of points of the chart `φ p` whose coordinates
of positive weight vanish and whose coordinates `v` of negative weight have Euclidean norm at
most `√(2δ)`; all such coordinates lie in the target of the chart. Then for every open set `O`
containing `{f ≤ c - δ} \ W` and these cells, some time-`T` map of `Φ`, `T ≥ 0`, carries
`{f ≤ c + ε} \ W` into `O`. -/
theorem exists_morseChart_flow_mapsTo_sublevel_union_cells (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hWo : IsOpen W) (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y)
    {c ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x ∉ W, c - ε ≤ f x → f x ≤ c + ε → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → f x = c)
    (hnd : ∀ x ∉ W, f x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) :
    ∃ φ : ∀ p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ (f ⁻¹' {c} \ W)), TauCeti.MorseChart E f p,
      Pairwise (Disjoint on fun p ↦ closure (φ p).toChart.source) ∧
      ∃ Φ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × M ↦ Φ q.1 q.2) ∧
        (∀ x, Antitone fun t ↦ f (Φ t x)) ∧ IsForwardInvariant Φ Wᶜ ∧
        ∃ δ₀ ∈ Ioc 0 ε, ∀ δ, 0 < δ → δ ≤ δ₀ →
          (∀ p, ∀ v : EuclideanSpace ℝ {i // (φ p).weight i < 0}, ‖v‖ ≤ √(2 * δ) →
            (φ p).negativeExtend v.ofLp ∈ (φ p).toChart.target) ∧
          ∀ O : Set M, IsOpen O → f ⁻¹' Iic (c - δ) \ W ⊆ O →
            (∀ p, (fun v : EuclideanSpace ℝ {i // (φ p).weight i < 0} ↦
              (φ p).toChart.symm ((φ p).negativeExtend v.ofLp)) ''
                Metric.closedBall 0 √(2 * δ) ⊆ O) →
            ∃ T, 0 ≤ T ∧ MapsTo (Φ T) (f ⁻¹' Iic (c + ε) \ W) O := by
  set K := f ⁻¹' {c} \ W
  have hK : IsCompact K :=
    ((isClosed_singleton.preimage hf.continuous).sdiff hWo).isCompact
  -- A metric that is Euclidean in normalized coordinates of Morse charts at the critical points
  -- of `K`; half the negative gradient `X` is then the linear field of each chart.
  obtain ⟨g, φ, hφ, hdisj⟩ := hK.exists_contMDiffRiemannianMetric_isNormalizedEuclidean hf
    fun x hx hdx ↦ hnd x hx.2 hx.1 hdx
  let : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨⟨g.inner, g.contMDiff, g.inner_eq⟩⟩
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  set X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y ↦ (2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, E) f y
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    ContMDiff.const_smul_section (contMDiff_neg_mgradient (n := ∞) hf)
  have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hXs.of_le (by simp)
  have hXc : IsCompleteVectorField X := isCompleteVectorField_of_compactSpace hX1
  have hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hfX (x : M) : mvfderiv 𝓘(ℝ, E) f x (X x) = -(2⁻¹ * ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2) := by
    simp only [X, map_smul, mvfderiv_apply_neg_mgradient, smul_eq_mul, mul_neg]
  have hgX (x : M) : mvfderiv 𝓘(ℝ, E) f x (X x) ≤ 0 := by
    rw [hfX]; exact neg_nonpos.2 (by positivity)
  have hneg (x : M) (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) : mvfderiv 𝓘(ℝ, E) f x (X x) < 0 := by
    have hgr : mgradient 𝓘(ℝ, E) f x ≠ 0 := by
      rwa [ne_eq, mgradient_eq_zero_iff, mvfderiv_eq_zero_iff,
        ← mem_criticalPoints_iff_mfderiv_eq_zero]
    rw [hfX]; exact neg_neg_of_pos (by positivity)
  have hXφ (p) : ∀ y ∈ (φ p).toChart.source, X y = (φ p).field y := fun y hy ↦ by
    simp only [X, (hφ p).neg_mgradient_eq_two_smul_field hy, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
  set Φ := TauCeti.globalFlow X hX1 hXc
  have hanti (x : M) : Antitone fun t ↦ f (Φ t x) := antitone_comp_globalFlow hX1 hXc hfd hgX x
  have hinv : IsForwardInvariant Φ Wᶜ := Φ.isForwardInvariant_compl_of_forall_frontier_lt hanti hW
  -- `δ₀ ≤ ρ² / 2` for radii `ρ` whose balls of negative coordinates lie in the charts.
  have hfinK : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite :=
    finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
      (hf.of_le (by simp)) hK fun x hx ↦ hnd x hx.2.2 hx.2.1
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx.1)
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ K) := hfinK.to_subtype
  choose ρ hρ0 hρ using fun p ↦ (φ p).exists_pos_forall_norm_le_negativeExtend_mem_target
  obtain ⟨δ₀, hδ₀, hδ₀ε, hδ₀ρ⟩ : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ ε ∧ ∀ p, δ₀ ≤ ρ p ^ 2 / 2 := by
    rcases isEmpty_or_nonempty ↥(criticalPoints 𝓘(ℝ, E) f ∩ K) with h | h
    · exact ⟨ε, hε, le_rfl, fun p ↦ isEmptyElim p⟩
    obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p ↦ ρ p ^ 2 / 2
    exact ⟨min ε (ρ p₀ ^ 2 / 2), lt_min hε (by have := hρ0 p₀; positivity), min_le_left _ _,
      fun p ↦ (min_le_right _ _).trans (hp₀ p)⟩
  refine ⟨φ, hdisj, Φ, contMDiff_globalFlow_uncurry hXc (n := ⊤) le_top hXs, hanti, hinv,
    δ₀, ⟨hδ₀, hδ₀ε⟩, fun δ hδ hδδ₀ ↦ ?_⟩
  have hsqrt : √(2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  have hρδ (p) : √(2 * δ) ≤ ρ p := by
    rw [Real.sqrt_le_left (hρ0 p).le]
    nlinarith [hδ₀ρ p]
  have htarget (p) : ∀ v : EuclideanSpace ℝ {i // (φ p).weight i < 0}, ‖v‖ ≤ √(2 * δ) →
      (φ p).negativeExtend v.ofLp ∈ (φ p).toChart.target := fun v hv ↦
    hρ p v (hv.trans (hρδ p))
  refine ⟨htarget, fun O hO hsub hcells ↦ ?_⟩
  -- The compact set `S = {f ≤ c + ε} \ W` is forward invariant, and its ω-limit set lies in `O`.
  set S := f ⁻¹' Iic (c + ε) \ W
  have hS : IsCompact S := ((isClosed_Iic.preimage hf.continuous).sdiff hWo).isCompact
  have hmaps (t : ℝ) (ht : 0 ≤ t) : MapsTo (Φ t) S S := fun x hx ↦
    ⟨(hanti x ht).trans (show f (Φ 0 x) ≤ c + ε by rw [Flow.map_zero_apply]; exact hx.1),
      hinv ht hx.2⟩
  have hω := TauCeti.omegaLimit_globalFlow_subset_union_unstableSet hX1 hXc hX1 hXc hfd hgX hgX
    (a := c - δ) (v := c) (fun _ _ ↦ rfl) hS hmaps (fun x _ _ hx ↦ hneg x hx)
    (fun x hx hxS hxa ↦ hcrit x hxS.2 (by linarith) hxS.1
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx))
    (hfinK.subset fun x hx ↦ ⟨hx.1.1, hx.1.2, hx.2.2⟩)
  have hωO : ω atTop Φ S ⊆ O := by
    intro y hy
    rcases hω hy with hya | hyu
    · have hyS := ((TauCeti.exists_mapClusterPt_atBot_globalFlow_of_mem_omegaLimit hX1 hXc hfd
        hgX hS hmaps hy).1 0)
      rw [Flow.map_zero_apply] at hyS
      exact hsub ⟨hya, hyS.2⟩
    · obtain ⟨p, hp, hyu, hya⟩ := mem_iUnion₂.1 hyu
      have hpK : p ∈ criticalPoints 𝓘(ℝ, E) f ∩ K := ⟨hp.1.1, hp.1.2, hp.2.2⟩
      refine hcells ⟨p, hpK⟩ ((φ ⟨p, hpK⟩).unstableSet_inter_lt_subset_image_closedBall hX1 hXc
        (hXφ ⟨p, hpK⟩) (Real.sqrt_pos.2 (by linarith)) (htarget ⟨p, hpK⟩) hfd hgX ⟨hyu, ?_⟩)
      rw [mem_preimage, mem_Ioi] at hya
      rw [mem_ofPred_eq, hsqrt, mem_singleton_iff.1 hp.1.2]
      linarith
  obtain ⟨T, hT, hT0⟩ := ((eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop _ S hS ((eventually_ge_atTop 0).mono hmaps) hO hωO).and (eventually_ge_atTop 0)).exists
  exact ⟨T, hT0, hT⟩

end CriticalLevel

end SymplecticGeometry

end

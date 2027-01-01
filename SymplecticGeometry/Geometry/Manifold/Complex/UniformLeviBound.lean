/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Topology.Compactness.Compact
import SymplecticGeometry.Analysis.Complex.Pseudoconvex

/-!
# A uniform lower bound for the Levi form near a strictly plurisubharmonic point

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
continuous Riemannian metric `⟪·, ·⟫` on its real tangent spaces. If `ρ : M → ℝ` is `C²` at `p`
and strictly plurisubharmonic at `p`, then the real part of its Levi form is bounded below by a
fixed positive multiple of the metric near `p`: there is `a > 0` with
`a ⟪w, w⟫ ≤ Re L_ρ(x)(w, w)` for all `x` near `p` and all tangent vectors `w` at `x`
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_inner_le`). At `p`
itself no metric is needed: the real part of the Levi form at `p` is at least a positive multiple
of `‖v‖ ^ 2` on the model space
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_pos_mul_sq_norm_le_re_manifoldLeviForm`).
If `ρ` is
`C²` and strictly plurisubharmonic at every point of a compact set `L`, one `a > 0` serves for all
of `L` (`IsCompact.exists_pos_forall_mul_inner_le_re_manifoldLeviForm`).

The proof works in the chart `c` at `p`. There the Levi form at `x` is the Levi form of
`ρ ∘ c.symm` at `c x`, on tangent vectors read through the tangent coordinate change
(Tau Ceti's `TauCeti.manifoldLeviForm_tangentCoordChange`). Near `c p` that Levi form is at least
`a₀ ‖u‖²` for one `a₀ > 0`
(`TauCeti.IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm`).
Finally the metric is bounded above by a multiple of the norm of `E` in the coordinates of the
chart, since the inverse of the trivialization of the tangent bundle at `p` is locally bounded
(Mathlib's `eventually_norm_symmL_trivializationAt_lt`).

This comparison of a form with the metric follows the proof of Tau Ceti's
`ContinuousWithinAt.exists_pos_eventually_mul_norm_sq_le_bundle`, with the Levi form read in the
chart at `p` in place of a continuous family of bilinear forms on the bundle.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Filter Topology
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {ρ : M → ℝ} {p : M}

/-- **A lower bound for the Levi form at a strictly plurisubharmonic point.** If `ρ` is real `C²`
at `p` and strictly plurisubharmonic at `p`, then there is `a > 0` such that
`a ‖v‖ ^ 2 ≤ Re L_ρ(p)(v, v)` for every `v` in the model space `E`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.exists_pos_mul_sq_norm_le_re_manifoldLeviForm
    (h : IsManifoldStrictlyPlurisubharmonicAt E ρ p) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ p) :
    ∃ a > 0, ∀ v : E, a * ‖v‖ ^ 2 ≤ (manifoldLeviForm E ρ p v v).re := by
  -- In the chart at `p`, the Levi form of `ρ` read in the chart is uniformly positive near the
  -- image of `p`, so in particular at that point.
  obtain ⟨a, ha, hL⟩ :=
    IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm
      (isStrictlyPlurisubharmonicAt_iff.2 fun u hu ↦ by
        rw [← manifoldLeviForm_def]; exact isManifoldStrictlyPlurisubharmonicAt_iff.1 h u hu)
      hρ.contDiffAt_comp_chartAt_symm
  exact ⟨a, ha, fun v ↦ by rw [manifoldLeviForm_def]; exact hL.self_of_nhds v⟩

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 2 M]
  [IsManifold 𝓘(ℝ, E) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {ρ : M → ℝ} {p : M}

/-- **A uniform lower bound for the Levi form near a strictly plurisubharmonic point.** On a
complex manifold with a continuous Riemannian metric on its real tangent spaces, if `ρ` is real
`C²` at `p` and strictly plurisubharmonic at `p`, then there is `a > 0` such that for all `x` near
`p` and all tangent vectors `w` at `x`, `a ⟪w, w⟫ ≤ Re L_ρ(x)(w, w)`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_inner_le
    (h : IsManifoldStrictlyPlurisubharmonicAt E ρ p) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ p) :
    ∃ a > 0, ∀ᶠ x in 𝓝 p, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      a * ⟪w, w⟫_ℝ ≤ (manifoldLeviForm E ρ x w w).re := by
  have : FiniteDimensional ℝ E := .complexToReal E
  set c := chartAt E p
  -- In the chart at `p`, the Levi form of `ρ ∘ c.symm` is uniformly positive near `c p`.
  obtain ⟨a₀, ha₀, hL₀⟩ :=
    IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm
      (isStrictlyPlurisubharmonicAt_iff.2 fun u hu ↦ by
        rw [← manifoldLeviForm_def]; exact isManifoldStrictlyPlurisubharmonicAt_iff.1 h u hu)
      hρ.contDiffAt_comp_chartAt_symm
  -- The metric is at most `C²` times the squared norm in the coordinates of the chart at `p`.
  obtain ⟨C, hC, hsymm⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) p
  refine ⟨a₀ / C ^ 2, by positivity, ?_⟩
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  filter_upwards [c.open_source.mem_nhds (mem_chart_source E p),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hρ,
    (c.continuousAt (mem_chart_source E p)).eventually hL₀, hsymm] with x hx hρx hLx hCx w
  -- Read `w` in the chart at `p`.
  set u : E := tangentCoordChange 𝓘(ℝ, E) x p x w
  have hxx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hw : (trivializationAt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) p).symmL ℝ x u = w := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hx]
    exact tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨by simp, by simpa using hx⟩,
      by simp⟩ |>.trans (tangentCoordChange_self (by simp))
  have hwℂ : w = tangentCoordChange 𝓘(ℂ, E) p x x u := by
    rw [← hw, TangentBundle.symmL_trivializationAt_eq_core hx]
    exact tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ) ⟨hx, hxx⟩ u
  have hnorm : ‖w‖ ≤ C * ‖u‖ := hw ▸ ContinuousLinearMap.le_of_opNorm_le _ hCx.le u
  have hL : a₀ * ‖u‖ ^ 2 ≤ (manifoldLeviForm E ρ x w w).re := by
    rw [hwℂ, manifoldLeviForm_tangentCoordChange hx hρx]
    exact hLx u
  rw [real_inner_self_eq_norm_sq]
  calc a₀ / C ^ 2 * ‖w‖ ^ 2 ≤ a₀ / C ^ 2 * (C * ‖u‖) ^ 2 := by gcongr
    _ = a₀ * ‖u‖ ^ 2 := by field_simp
    _ ≤ _ := hL

/-- **A uniform lower bound for the Levi form on a compact set.** On a complex manifold with a
continuous Riemannian metric on its real tangent spaces, if `ρ` is real `C²` and strictly
plurisubharmonic at every point of a compact set `L`, then there is `a > 0` such that
`a ⟪w, w⟫ ≤ Re L_ρ(x)(w, w)` for all `x ∈ L` and all tangent vectors `w` at `x`. -/
theorem _root_.IsCompact.exists_pos_forall_mul_inner_le_re_manifoldLeviForm {L : Set M}
    (hL : IsCompact L) (hρ : ∀ p ∈ L, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ p)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ a > 0, ∀ x ∈ L, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      a * ⟪w, w⟫_ℝ ≤ (manifoldLeviForm E ρ x w w).re := by
  obtain ⟨⟨a, ha⟩, h⟩ := hL.exists_forall_of_forall_exists_eventually (α := Set.Ioi (0 : ℝ))
    (r := (· ≥ ·)) (p := fun a x ↦ ∀ w : TangentSpace 𝓘(ℝ, E) x,
      (a : ℝ) * ⟪w, w⟫_ℝ ≤ (manifoldLeviForm E ρ x w w).re)
    (fun a b hab _ h w ↦ (mul_le_mul_of_nonneg_right (show (b : ℝ) ≤ a from hab)
      real_inner_self_nonneg).trans (h w))
    fun p hp ↦ by
      obtain ⟨a, ha, h⟩ := (hsp p hp).exists_pos_eventually_mul_inner_le (hρ p hp)
      exact ⟨⟨a, ha⟩, mem_nhdsWithin_of_mem_nhds h⟩
  exact ⟨a, ha, h⟩

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# A uniform lower bound for the Levi form near a strictly plurisubharmonic point

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
continuous Riemannian metric `⟪·, ·⟫` on its real tangent spaces. If `ρ : M → ℝ` is `C²` at `p`
and strictly plurisubharmonic at `p`, then the real part of its Levi form is bounded below by a
fixed positive multiple of the metric near `p`: there is `a > 0` with
`a ⟪w, w⟫ ≤ Re L_ρ(x)(w, w)` for all `x` near `p` and all tangent vectors `w` at `x`
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_inner_le`).

The proof works in the chart `c` at `p`. There the Levi form at `x` is the Levi form of
`ρ ∘ c.symm` at `c x`, on tangent vectors read through the tangent coordinate change
(Tau Ceti's `TauCeti.manifoldLeviForm_tangentCoordChange`). At `c p` this form is positive
definite, so it is at least `2 a₀ ‖u‖²` for some `a₀ > 0` (Tau Ceti's
`IsCompact.exists_pos_forall_mul_norm_sq_le`, for one form), and the continuity of the second
derivative of `ρ ∘ c.symm` at `c p` keeps it at least `a₀ ‖u‖²` near `c p`. Finally the metric
is bounded above by a multiple of the norm of `E` in the coordinates of the chart, since the
inverse of the trivialization of the tangent bundle at `p` is locally bounded (Mathlib's
`eventually_norm_symmL_trivializationAt_lt`).

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Filter Topology
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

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
  set g := ρ ∘ c.symm
  set D := fderiv ℝ (fderiv ℝ g)
  have hD : ContinuousAt D (c p) :=
    ((hρ.contDiffAt_comp_chartAt_symm.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  -- The real part of the Levi form of `g` at `c p` is a positive definite real bilinear form.
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hJ (u : E) : J u = Complex.I • u := by simp [J]
  let b : E →L[ℝ] E →L[ℝ] ℝ := (4 : ℝ)⁻¹ • (D (c p) + (D (c p)).bilinearComp J J)
  have hb (u : E) : b u u = (leviForm g (c p) u u).re := by
    simp only [b, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.bilinearComp_apply,
      hJ, smul_eq_mul, re_leviForm_apply]
    ring
  obtain ⟨a₀, ha₀, hb₀⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ b) continuousOn_const fun _ _ u hu ↦ by
      rw [hb, ← manifoldLeviForm_def]
      exact (isManifoldStrictlyPlurisubharmonicAt_iff.1 h) u hu
  -- The metric is at most `C²` times the squared norm in the coordinates of the chart at `p`.
  obtain ⟨C, hC, hsymm⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) p
  refine ⟨a₀ / 2 / C ^ 2, by positivity, ?_⟩
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  have hDp : ∀ᶠ y in 𝓝 (c p), ‖D y - D (c p)‖ < a₀ :=
    ((tendsto_iff_norm_sub_tendsto_zero (f := D) (b := D (c p)) (a := 𝓝 (c p))).1
      (by exact hD)).eventually (gt_mem_nhds ha₀)
  filter_upwards [c.open_source.mem_nhds (mem_chart_source E p),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hρ,
    (c.continuousAt (mem_chart_source E p)).eventually hDp, hsymm] with x hx hρx hDx hCx w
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
  -- The bound on the metric.
  have hnorm : ‖w‖ ≤ C * ‖u‖ := by
    rw [← hw]
    calc _ ≤ ‖(trivializationAt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) p).symmL ℝ x‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ ≤ C * ‖u‖ := by gcongr
  -- The bound on the Levi form.
  have hL : a₀ / 2 * ‖u‖ ^ 2 ≤ (manifoldLeviForm E ρ x w w).re := by
    rw [hwℂ, manifoldLeviForm_tangentCoordChange hx hρx, re_leviForm_apply]
    have h0 := hb₀ () rfl u
    rw [hb, re_leviForm_apply] at h0
    have hI : ‖Complex.I • u‖ = ‖u‖ := by simp [norm_smul]
    have h1 := (D (c x) - D (c p)).le_opNorm₂ u u
    have h2 := (D (c x) - D (c p)).le_opNorm₂ (Complex.I • u) (Complex.I • u)
    rw [hI] at h2
    simp only [_root_.sub_apply] at h1 h2
    have h3 : ‖D (c x) - D (c p)‖ * ‖u‖ * ‖u‖ ≤ a₀ * ‖u‖ ^ 2 := by
      rw [mul_assoc, ← sq]; gcongr
    nlinarith [abs_le.1 (Real.norm_eq_abs _ ▸ h1), abs_le.1 (Real.norm_eq_abs _ ▸ h2)]
  rw [real_inner_self_eq_norm_sq]
  calc a₀ / 2 / C ^ 2 * ‖w‖ ^ 2 ≤ a₀ / 2 / C ^ 2 * (C * ‖u‖) ^ 2 := by gcongr
    _ = a₀ / 2 * ‖u‖ ^ 2 := by field_simp
    _ ≤ _ := hL

end TauCeti

end

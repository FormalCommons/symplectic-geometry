/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
import SymplecticGeometry.Dynamics.Flow.Tube
import Mathlib.LinearAlgebra.Projection

/-!
# The negative gradient flow in the box chart as a semiflow on the box

Let `φ` be a flow on a space `M` fixing a point `c`, and `q` a partial homeomorphism from `M` to
a finite-dimensional real normed space `V`, with `c` in its source and `q c = 0`. Let `Eₛ` and
`Eᵤ` be complementary subspaces of `V` that the time-`t` maps `q ∘ φ t ∘ q.symm`, `|t| ≤ 1`,
keep near `0`. This file reads `φ` on the product `Eₛ × Eᵤ`, through the splitting
`Submodule.prodEquivOfIsCompl`, as a map `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that satisfies the
hypotheses on the flow of the continuous-time λ-lemmas
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
(`SymplecticGeometry.Dynamics.LambdaLemma.Flow`) on every small box
`closedBall 0 r ×ˢ closedBall 0 r`: `Φ 0` is the identity there, and `Φ` is a semiflow on the
box, continuous in time. Its time-`s` maps, `|s| ≤ 1`, also keep both axes: this gives the axis
fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `SymplecticGeometry.BoxEstimates`
that those theorems take for `Φ s`, `0 < s ≤ 1`, and for the `Prod.swap` conjugate of `Φ (-s)`.

The point `Φ t x` is the decomposition of `q (φ t (q.symm (x.1 + x.2)))` when `φ t` keeps
`q.symm (x.1 + x.2)` in the source of `q`, and a fixed point outside every small box otherwise.
The value of `q` outside its source means nothing, and could lie in the box: with this cut-off,
`Φ b x` lies in the box only when `φ b` keeps `q.symm (x.1 + x.2)` in the source of `q`, and the
group law of `φ` gives `Φ (a + b) x = Φ a (Φ b x)` for all real `a` and `b`. For `|t| ≤ 1` and a
small box, `φ t` keeps the points of the box in the source, by compactness of `[-1, 1]`
(`Flow.eventually_forall_apply_mem_of_isCompact`), so that `Φ t` is there the time-`t` map read on
`Eₛ × Eᵤ`.

For the negative gradient flow in the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`, the subspaces are the range
and the kernel of the projection `P`, in the tangent space at `c` with the norm of the metric at
`c`, as in `SymplecticGeometry.exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm`.
The time maps keep both near `0`, uniformly in `|t| ≤ 1`, by
`Flow.eventually_forall_comp_comp_symm_mem_range_and_eq_zero`.

## Main results

* `Flow.exists_semiflow_prod_of_isCompl`: a flow fixing `c`, read through `q` on `Eₛ × Eᵤ`, is a
  semiflow on every small box, continuous in time, whose time-`s` maps, `|s| ≤ 1`, keep both axes
  and are the time maps read on `Eₛ × Eᵤ`.
* `SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`: the negative gradient
  flow in the box chart satisfies, on every small box, the hypotheses on the flow of
  `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`, and its time maps keep both axes,
  as the axis fields of their `SymplecticGeometry.BoxEstimates` ask.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

section Flow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M]

/-- **A flow read on a splitting of a chart is a semiflow on every small box.** Let `φ` be a flow
on `M` fixing `c`, `q` a partial homeomorphism from `M` to a finite-dimensional real normed space
`V` with `c` in its source and `q c = 0`, and `Eₛ`, `Eᵤ` complementary subspaces of `V` such that
near `0`, for every `t ∈ [-1, 1]`, the time-`t` map `q ∘ φ t ∘ q.symm` maps the points of `Eₛ`
into `Eₛ` and those of `Eᵤ` into `Eᵤ`. Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that on
the box `closedBall 0 r ×ˢ closedBall 0 r`, for every small enough `r > 0`:
* `Φ 0` is the identity;
* `Φ (a + b) x = Φ a (Φ b x)` for all real `a`, `b` and every `x` with `Φ b x` in the box;
* `t ↦ Φ t x` is continuous on `[-1, 1]`;
* for `s ∈ [-1, 1]`, `Φ s` maps the points of the box on the axis `Eᵤ` into `Eᵤ` and those on the
  axis `Eₛ` into `Eₛ`, and `(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s`
  map read through `q`. -/
theorem _root_.Flow.exists_semiflow_prod_of_isCompl (φ : Flow ℝ M) {c : M}
    (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M V} (hcq : c ∈ q.source) (hqc : q c = 0)
    {Eₛ Eᵤ : Submodule ℝ V} (hE : IsCompl Eₛ Eᵤ)
    (hs : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eₛ → (q ∘ φ t ∘ q.symm) z ∈ Eₛ)
    (hu : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eᵤ → (q ∘ φ t ∘ q.symm) z ∈ Eᵤ) :
    ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ, ∀ᶠ r in 𝓝[>] 0,
      (∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x) ∧
      (∀ a b : ℝ, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)) ∧
      (∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ContinuousOn (fun t ↦ Φ t x) (Icc (-1) 1)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ s (0, y)).1 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ s (x, 0)).2 = 0) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ((Φ s x).1 : V) + (Φ s x).2 = (q ∘ φ s ∘ q.symm) (x.1 + x.2) := by
  classical
  -- The splitting of `V` into `Eₛ` and `Eᵤ`.
  let j : (Eₛ × Eᵤ) ≃L[ℝ] V := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := by
    simp [j, LinearEquiv.coe_toContinuousLinearEquiv']
  have hjs (w : V) : j.symm w = (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).symm w := by
    simp [j, LinearEquiv.coe_toContinuousLinearEquiv_symm']
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  -- A point outside every small box, unless `Eₛ × Eᵤ` is zero.
  obtain ⟨J, hJ⟩ : ∃ J : Eₛ × Eᵤ, J ≠ 0 ∨ Subsingleton (Eₛ × Eᵤ) := by
    rcases subsingleton_or_nontrivial (Eₛ × Eᵤ) with h | h
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨J, hJ⟩ := exists_ne (0 : Eₛ × Eᵤ)
      exact ⟨J, Or.inl hJ⟩
  -- The flow read on `Eₛ × Eᵤ`, cut off where it leaves the source of `q`.
  let Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ := fun t x ↦
    if φ t (q.symm (j x)) ∈ q.source then j.symm (q (φ t (q.symm (j x)))) else J
  have hΦdef (t : ℝ) (x : Eₛ × Eᵤ) : Φ t x =
      if φ t (q.symm (j x)) ∈ q.source then j.symm (q (φ t (q.symm (j x)))) else J := rfl
  have hΦ {t : ℝ} {x : Eₛ × Eᵤ} (h : φ t (q.symm (j x)) ∈ q.source) :
      Φ t x = j.symm (q (φ t (q.symm (j x)))) := by
    simp only [hΦdef, h, ↓reduceIte]
  -- The group law, where `φ b` keeps `q.symm (j x)` in the source of `q`.
  have hadd {a b : ℝ} {x : Eₛ × Eᵤ} (h : φ b (q.symm (j x)) ∈ q.source) :
      Φ (a + b) x = Φ a (Φ b x) := by
    have : q.symm (j (Φ b x)) = φ b (q.symm (j x)) := by
      rw [hΦ h, j.apply_symm_apply, q.left_inv h]
    rw [hΦdef a, this, ← Flow.map_add, hΦdef]
  -- Near `0`, the points lie in the target of `q`, and over `[-1, 1]` their orbits stay in the
  -- source of `q` and the time maps keep `Eₛ` and `Eᵤ`.
  have hV : ∀ᶠ z in 𝓝 (0 : V), z ∈ q.target ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      φ t (q.symm z) ∈ q.source ∧ (z ∈ Eₛ → (q ∘ φ t ∘ q.symm) z ∈ Eₛ) ∧
        (z ∈ Eᵤ → (q ∘ φ t ∘ q.symm) z ∈ Eᵤ) := by
    have h0 : (0 : V) ∈ q.target := hqc ▸ q.map_source hcq
    filter_upwards [q.open_target.mem_nhds h0,
      (q.continuousAt_symm h0).eventually <|
        φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun t _ ↦ by
          rw [hcs, hφc]
          exact q.open_source.mem_nhds hcq,
      hs, hu] with z hzt hzs hzE hzE'
    exact ⟨hzt, fun t ht ↦ ⟨hzs t ht, hzE t ht, hzE' t ht⟩⟩
  have hU := (j.continuous.tendsto' 0 0 (map_zero j)).eventually hV
  have hJr : ∀ᶠ r in 𝓝[>] (0 : ℝ), J ∈ closedBall (0 : Eₛ × Eᵤ) r → Subsingleton (Eₛ × Eᵤ) := by
    rcases hJ with hJ | hJ
    · filter_upwards [(eventually_lt_nhds (norm_pos_iff.2 hJ)).filter_mono nhdsWithin_le_nhds]
        with r hr hJr
      exact absurd (mem_closedBall_zero_iff.1 hJr) (not_le.2 hr)
    · exact .of_forall fun _ _ ↦ hJ
  refine ⟨Φ, ?_⟩
  filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds, hJr]
    with r hr hJr
  simp only [closedBall_prod_same, Prod.mk_zero_zero]
  -- If `Φ b x` lies in the box, then `φ b` keeps `q.symm (j x)` in the source of `q`.
  have key {b : ℝ} {x : Eₛ × Eᵤ} (hb : Φ b x ∈ closedBall 0 r) :
      φ b (q.symm (j x)) ∈ q.source := by
    by_contra h
    simp only [hΦdef, h, ↓reduceIte] at hb
    have := hJr hb
    exact h (by rw [Subsingleton.elim x 0, map_zero, hcs, hφc]; exact hcq)
  have hax₁ {y : Eᵤ} (hy : y ∈ closedBall 0 r) : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ × Eᵤ) r := by
    simpa [mem_closedBall_zero_iff] using hy
  have hax₂ {x : Eₛ} (hx : x ∈ closedBall 0 r) : (x, (0 : Eᵤ)) ∈ closedBall (0 : Eₛ × Eᵤ) r := by
    simpa [mem_closedBall_zero_iff] using hx
  refine ⟨fun x hx ↦ ?_, fun a b x _ hb ↦ hadd (key hb), fun x hx ↦ ?_, fun s hs y hy ↦ ?_,
    fun s hs x hx ↦ ?_, fun s hs x hx ↦ ?_⟩
  · have h := (hr hx).1
    rw [hΦ (by rw [Flow.map_zero_apply]; exact q.map_target h), Flow.map_zero_apply,
      q.right_inv h, j.symm_apply_apply]
  · refine (j.symm.continuous.comp_continuousOn (q.continuousOn.comp
      (φ.continuous continuous_id continuous_const).continuousOn
        fun t ht ↦ ((hr hx).2 t ht).1)).congr fun t ht ↦ hΦ ((hr hx).2 t ht).1
  · have h := (hr (hax₁ hy)).2 s hs
    rw [hΦ h.1, hjs, Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
    exact h.2.2 (by simp [hj])
  · have h := (hr (hax₂ hx)).2 s hs
    rw [hΦ h.1, hjs, Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
    exact h.2.1 (by simp [hj])
  · rw [hΦ ((hr hx).2 s hs).1, ← hj, j.apply_symm_apply, ← hj x, comp_apply, comp_apply]

end Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The negative gradient flow in the box chart is a semiflow on every small box.** Let `c` be
a critical point of a `C²` function `f`, `P` an idempotent, and `q` a partial homeomorphism with
`c` in its source and `q c = 0` such that for `‖z‖ ≤ ρ` the forward orbit of `q.symm z` under the
negative gradient flow `φ` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range
of `P`, and the backward one exactly when `P z = 0`, as for the chart of
`exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Let `Eₛ` and `Eᵤ` be the range and the kernel
of `P`, as subspaces of the tangent space at `c` with the norm of the metric at `c`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that on the box `closedBall 0 δ ×ˢ closedBall 0 δ`,
for every small enough `δ > 0`: `Φ 0` is the identity; `Φ (a + b) x = Φ a (Φ b x)` and
`Φ (-(a + b)) x = Φ (-a) (Φ (-b) x)` for `a, b ≥ 0` and `x` in the box with `Φ b x`, respectively
`Φ (-b) x`, in the box; `t ↦ Φ t x` and `t ↦ Φ (-t) x` are continuous on `[0, 1]`; for
`s ∈ [-1, 1]`, `Φ s` maps the points of the box on each axis into that axis; and
`(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s` map `q ∘ φ s ∘ q.symm`.
The first five are the hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The two axis properties give, for `0 < |s| ≤ 1`, the
axis fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those
theorems take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_semiflow_prod_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source) (hqc : q c = 0)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ, ∀ᶠ δ in 𝓝[>] 0,
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ, Φ 0 x = x) ∧
        (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          Φ b x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            Φ (a + b) x = Φ a (Φ b x)) ∧
        (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          Φ (-b) x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            Φ (-(a + b)) x = Φ (-a) (Φ (-b) x)) ∧
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ContinuousOn (fun t ↦ Φ t x) (Icc 0 1)) ∧
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ContinuousOn (fun t ↦ Φ (-t) x) (Icc 0 1)) ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) δ, (Φ s (0, y)).1 = 0) ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) δ, (Φ s (x, 0)).2 = 0) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
            (q ∘ negGradientFlow g hf s ∘ q.symm)
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + (x.2 : TangentSpace 𝓘(ℝ, E) c)) := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  -- The tangent space at `c` is `E` with the norm of `g` at `c`; read `q` there.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c :=
    (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) c).toContinuousLinearEquiv
  let q' := q.transHomeomorph ι.toHomeomorph
  have hq' (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (q' ∘ φ t ∘ q'.symm) z = (q ∘ φ t ∘ q.symm) z :=
    -- `ι` is the identity map of `E`.
    rfl
  have hE : IsCompl Eₛ Eᵤ := by
    have h₁ : Eₛ = (P : E →ₗ[ℝ] E).range :=
      SetLike.coe_injective (hEₛ.trans (LinearMap.coe_range _).symm)
    have h₂ : Eᵤ = (P : E →ₗ[ℝ] E).ker := SetLike.coe_injective hEᵤ
    rw [h₁, h₂]
    exact LinearMap.IsIdempotentElem.isCompl
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)
  obtain ⟨hax₁, hax₂⟩ := φ.eventually_forall_comp_comp_symm_mem_range_and_eq_zero
    (negGradientFlow_eq_self g hf hc) hcq hqc hρ hr hPq isCompact_Icc (K := Icc (-1) 1)
  have hι : Tendsto ι.symm (𝓝 0) (𝓝 0) := ι.symm.continuous.tendsto' 0 0 (map_zero _)
  obtain ⟨Φ, hΦ⟩ := φ.exists_semiflow_prod_of_isCompl (negGradientFlow_eq_self g hf hc) (q := q')
    (by simpa [q'] using hcq) (by simp [q', hqc, ContinuousLinearEquiv.coe_toHomeomorph]) hE
    ((hι.eventually hax₁).mono fun z hz t ht hzs ↦ by
      rw [← SetLike.mem_coe, hEₛ, hq']
      exact hz t ht (by rwa [← SetLike.mem_coe, hEₛ] at hzs))
    ((hι.eventually hax₂).mono fun z hz t ht hzu ↦ by
      rw [← SetLike.mem_coe, hEᵤ, hq']
      exact hz t ht (by rwa [← SetLike.mem_coe, hEᵤ] at hzu))
  refine ⟨Φ, hΦ.mono fun δ ⟨h₀, hadd, hcont, h₁, h₂, h₃⟩ ↦ ⟨h₀, fun a _ b _ ↦ hadd a b,
    fun a _ b _ x hx hb ↦ by rw [neg_add]; exact hadd _ _ x hx hb,
    fun x hx ↦ (hcont x hx).mono (Icc_subset_Icc (by norm_num) le_rfl),
    fun x hx ↦ (hcont x hx).comp continuous_neg.continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, h₁, h₂, fun s hs x hx ↦ ?_⟩⟩
  rw [h₃ s hs x hx, hq']

end SymplecticGeometry

end

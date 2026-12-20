/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# Slicing a perturbed subspace transverse to the stable factor

Let `V` be a subspace of `Eₛ × Eᵤ`, both factors of finite dimension, that is transverse to the
stable factor `Eₛ × {0}`, let `W = {x | (x, 0) ∈ V}` be the part of `V` in the stable factor, and
let `C` be a complement of `W` in `Eₛ`. Then `V ∩ (C × Eᵤ)` is a graph over `Eᵤ`, so the affine
subspaces `s + C × Eᵤ`, for `s ∈ W`, slice `V` into parallel graphs over `Eᵤ`. This file shows
that this survives a perturbation which is small in Lipschitz constant: the image of a ball of
`V` under a map `f` with `f - id` `ε`-Lipschitz and `f 0` `ε`-small is sliced by the same
subspaces into graphs `{(γ s z, z)}` of maps over a ball of `Eᵤ`, with a Lipschitz constant
`L` that can be taken as close as wanted to a bound fixed by `V` and `C`, once `ε` is small. For
a family of such maps continuous in a parameter, the slices `γ` depend continuously on the
parameter and on `(s, z)`.

In the gluing of broken trajectories through several boxes, this is how the discs carried into
a box, which are close to a subspace transverse to its stable factor, become entrance discs, in
the form that `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs` asks for.

## Main results

* `SymplecticGeometry.bijective_projectionOnto_prodMap_comp_subtype`: for `V` transverse to the
  first factor, `v ↦ (π v.1, v.2)` identifies `V` with `W × Eᵤ` (over any ring).
* `SymplecticGeometry.continuousOn_of_apply_eq_of_norm_sub_le`: right inverses of a family of maps
  with a uniform reverse Lipschitz estimate depend continuously on the parameter.
* `SymplecticGeometry.exists_lipschitzOnWith_slice`: the slicing, with a uniform Lipschitz
  constant, the description of each slice as a graph, and the continuity in the parameter.

## Implementation notes

In the coordinates `v ↦ (π (f v).1, (f v).2)` on `W × Eᵤ`, where `π : Eₛ → W` is the projection
along `C`, a point `f v` lies in `s + C × Eᵤ` exactly when the first coordinate of `v` is `s`. At
`f = id` these coordinates are a linear isomorphism `e : V ≃L[ℝ] W × Eᵤ` (this is where the
transversality is used), and for the perturbed map they approximate `e` in the sense of
`ApproximatesLinearOn`. Mathlib's local surjectivity
`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse` and the reverse Lipschitz
estimate of Tau Ceti's `ApproximatesLinearOn.one_sub_mul_norm_sub_le` then invert them on a
ball, and `γ s z` is the first component of `f` at the inverse image of `(s, z)`. No
contraction is built here. Tau Ceti's two-box corner model
(`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`) does the corresponding
step with a strict derivative; here only Lipschitz bounds enter. The continuity in the parameter
combines the reverse Lipschitz estimate, which is uniform in the parameter, with
`continuousOn_prod_of_continuousOn_lipschitzOnWith'`
(`SymplecticGeometry.continuousOn_of_apply_eq_of_norm_sub_le`).

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Function Metric Set Filter Topology
open scoped NNReal

namespace SymplecticGeometry

section Linear

variable {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂]

/-- For a submodule `V` of `M₁ × M₂` transverse to `M₁ × {0}`, and a complement `C` in `M₁` of
`W = {x | (x, 0) ∈ V}`, the map `V → W × M₂`, `v ↦ (π v.1, v.2)`, with `π` the projection onto
`W` along `C`, is bijective. -/
theorem bijective_projectionOnto_prodMap_comp_subtype {V : Submodule R (M₁ × M₂)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) = ⊤) {C : Submodule R M₁}
    (hC : IsCompl (V.comap (LinearMap.inl R M₁ M₂)) C) :
    Bijective (((V.comap (LinearMap.inl R M₁ M₂)).projectionOnto C hC).prodMap LinearMap.id ∘ₗ
      V.subtype) := by
  set W := V.comap (LinearMap.inl R M₁ M₂)
  have hW : ∀ x : W, ((x : M₁), (0 : M₂)) ∈ V := fun x ↦ x.property
  refine ⟨?_, fun ⟨w, u⟩ ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨x, y⟩, hv⟩ h
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, comp_apply, Submodule.subtype_apply,
      LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk_eq_zero,
      Submodule.projectionOnto_apply_eq_zero_iff] at h
    obtain ⟨hxC, rfl⟩ := h
    have hxW : x ∈ W := hv
    have hx : x = 0 := (Submodule.disjoint_def.1 hC.disjoint) x hxW hxC
    subst hx
    rfl
  · have hu : ((0 : M₁), u) ∈ V ⊔ LinearMap.range (LinearMap.inl R M₁ M₂) := hV ▸ Submodule.mem_top
    obtain ⟨y, hy, _, ⟨x, rfl⟩, hyx⟩ := Submodule.mem_sup.1 hu
    have hy2 : y.2 = u := by simpa using congrArg Prod.snd hyx
    set π := W.projectionOnto C hC
    refine ⟨⟨y - ((π y.1 : M₁), 0) + ((w : M₁), 0), V.add_mem (V.sub_mem hy (hW _)) (hW _)⟩, ?_⟩
    simp [π, hy2, Submodule.projectionOnto_apply_left, - Submodule.coe_projectionOnto_apply]

end Linear

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [FiniteDimensional ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [FiniteDimensional ℝ Eᵤ]

/-- Let `Ψ p : E → F`, for `p ∈ A`, satisfy on `s` a reverse Lipschitz estimate with a constant
`K` independent of `p`, and depend continuously on `p` at each point of `s`. Then every family
of right inverses `u p` of `Ψ p` on `T` with values in `s` is continuous in `(p, y)` on
`A ×ˢ T`. -/
theorem continuousOn_of_apply_eq_of_norm_sub_le {P E F : Type*} [TopologicalSpace P]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {Ψ : P → E → F} {u : P → F → E}
    {A : Set P} {s : Set E} {T : Set F} {K : ℝ≥0}
    (hu : ∀ p ∈ A, ∀ y ∈ T, u p y ∈ s ∧ Ψ p (u p y) = y)
    (hK : ∀ p ∈ A, ∀ v ∈ s, ∀ v' ∈ s, ‖v - v'‖ ≤ K * ‖Ψ p v - Ψ p v'‖)
    (hΨ : ∀ v ∈ s, ContinuousOn (fun p ↦ Ψ p v) A) :
    ContinuousOn (fun q : P × F ↦ u q.1 q.2) (A ×ˢ T) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K (fun p hp ↦ ?_) (fun y hy ↦ ?_)
  · refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
    obtain ⟨h1, h2⟩ := hu p hp y hy
    obtain ⟨h1', h2'⟩ := hu p hp y' hy'
    simpa only [dist_eq_norm, h2, h2'] using hK p hp _ h1 _ h1'
  · intro p₀ hp₀
    obtain ⟨h1, h2⟩ := hu p₀ hp₀ y hy
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Tendsto (fun p ↦ K * ‖Ψ p (u p₀ y) - Ψ p₀ (u p₀ y)‖) (𝓝[A] p₀) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hΨ _ h1 p₀ hp₀)).const_mul (K : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hc
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨h1p, h2p⟩ := hu p hp y hy
    have hy' : y - Ψ p (u p₀ y) = -(Ψ p (u p₀ y) - Ψ p₀ (u p₀ y)) := by rw [h2]; abel
    simpa only [h2p, hy', norm_neg] using hK p hp _ h1p _ h1

/-- **Slicing a perturbed transverse subspace.** Let `V` be a subspace of `Eₛ × Eᵤ` transverse
to `Eₛ × {0}`, let `W = {x | (x, 0) ∈ V}`, and let `C` be a complement of `W` in `Eₛ`. There is
a bound `L₀`, fixed by `V` and `C`, such that for every `L > L₀` and every radius `ρ > 0` there
are `ε > 0` and `δ > 0` with the following property. Let `f p : V → Eₛ × Eᵤ`, for `p ∈ A`, be
maps with `f p - id` `ε`-Lipschitz on the closed ball of radius `ρ` of `V` and `‖f p 0‖ ≤ ε`,
continuous in `p` at each point of that ball. Then there are maps `γ p s : Eᵤ → Eₛ`, for `s ∈ W`,
such that for `p ∈ A` and `‖s‖ ≤ δ`:
* `γ p s` is `L`-Lipschitz on the closed ball of radius `δ` of `Eᵤ`;
* its graph `{(γ p s z, z)}` over that ball lies in `f p` of the ball of radius `ρ`, and in the
  affine subspace `s + C × Eᵤ`;
* conversely, every point of `f p` of the ball of radius `ρ` that lies in `s + C × Eᵤ`, with
  second component in the ball of radius `δ`, is on that graph;
* `γ p s z` is continuous in `(p, s, z)` on `A` times these balls.

When `f p` is the inclusion of `V`, the second point puts these graphs in `V`, so that they are
the slices of `V` by the subspaces `s + C × Eᵤ`. -/
theorem exists_lipschitzOnWith_slice {V : Submodule ℝ (Eₛ × Eᵤ)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ Eᵤ) = ⊤) {C : Submodule ℝ Eₛ}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) C) :
    ∃ L₀ : ℝ≥0, ∀ L > L₀, ∀ ρ > (0 : ℝ), ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > (0 : ℝ),
      ∀ {P : Type*} [TopologicalSpace P] {A : Set P} {f : P → V → Eₛ × Eᵤ},
      (∀ p ∈ A, LipschitzOnWith ε (fun v ↦ f p v - v) (closedBall 0 ρ)) →
      (∀ p ∈ A, ‖f p 0‖ ≤ ε) →
      (∀ v ∈ closedBall (0 : V) ρ, ContinuousOn (fun p ↦ f p v) A) →
      ∃ γ : P → V.comap (LinearMap.inl ℝ Eₛ Eᵤ) → Eᵤ → Eₛ,
        (∀ p ∈ A, ∀ s ∈ closedBall 0 δ, LipschitzOnWith L (γ p s) (closedBall 0 δ)) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall 0 δ, ∀ z ∈ closedBall (0 : Eᵤ) δ,
          (γ p s z, z) ∈ f p '' closedBall 0 ρ ∧ γ p s z - s ∈ C) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) δ, ∀ v ∈ closedBall 0 ρ,
          (f p v).1 - s ∈ C →
          (f p v).2 ∈ closedBall 0 δ → γ p s (f p v).2 = (f p v).1) ∧
        ContinuousOn (fun q : P × V.comap (LinearMap.inl ℝ Eₛ Eᵤ) × Eᵤ ↦ γ q.1 q.2.1 q.2.2)
          (A ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) := by
  set W := V.comap (LinearMap.inl ℝ Eₛ Eᵤ)
  set π := W.projectionOnto C hC
  set e : V ≃L[ℝ] W × Eᵤ :=
    (LinearEquiv.ofBijective _
      (bijective_projectionOnto_prodMap_comp_subtype hV hC)).toContinuousLinearEquiv
  set Pr : Eₛ × Eᵤ →L[ℝ] W × Eᵤ := LinearMap.toContinuousLinearMap (π.prodMap LinearMap.id)
  have he : ∀ v : V, e v = Pr v := fun v ↦ by simp [e, Pr, π, W]
  have hPr : ∀ x : Eₛ × Eᵤ, Pr x = (π x.1, x.2) := fun x ↦ by simp [Pr]
  refine ⟨‖(e.symm : W × Eᵤ →L[ℝ] V)‖₊, fun L hL ρ hρ ↦ ?_⟩
  set N : ℝ := ‖(e.symm : W × Eᵤ →L[ℝ] V)‖
  have hL' : N < L := hL
  set M : ℝ := (N + L) / 2
  have hNM : N < M := by simp only [M]; linarith
  have hML : M < L := by simp only [M]; linarith
  have hM : 0 < M := (norm_nonneg (e.symm : W × Eᵤ →L[ℝ] V)).trans_lt hNM
  set Pn : ℝ := ‖Pr‖
  have hPn : 0 ≤ Pn := norm_nonneg Pr
  -- Choose `ε` small enough for the three estimates below.
  obtain ⟨ε, hε, hε₁, hε₂, hε₃⟩ : ∃ ε : ℝ, 0 < ε ∧ M * (Pn * ε) < 1 / 2 ∧
      (1 + ε) * M < L * (1 - M * (Pn * ε)) ∧ Pn * ε < ρ / (4 * M) := by
    have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, M * (Pn * ε) < 1 / 2 :=
      (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds (by norm_num))
    have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, (1 + ε) * M < L * (1 - M * (Pn * ε)) := by
      have := (Continuous.tendsto (f := fun ε : ℝ ↦ L * (1 - M * (Pn * ε)) - (1 + ε) * M)
        (by fun_prop) 0).eventually (lt_mem_nhds (a := 0) (by simp; linarith))
      exact this.mono fun ε h ↦ by linarith
    have h₃ : ∀ᶠ ε : ℝ in 𝓝 0, Pn * ε < ρ / (4 * M) :=
      (Continuous.tendsto (by fun_prop) 0).eventually
        (gt_mem_nhds (by simp only [mul_zero]; positivity))
    obtain ⟨ε, h, hε⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) (h₁.and (h₂.and h₃))).and
        self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h.1, h.2.1, h.2.2⟩
  set a : ℝ := M * (Pn * ε)
  have ha : 0 < 1 - a := by linarith
  refine ⟨ε.toNNReal, Real.toNNReal_pos.2 hε, ρ / (4 * M), by positivity, ?_⟩
  intro P _ A f hlip h0 hcont
  simp only [Real.coe_toNNReal _ hε.le] at h0
  set δ := ρ / (4 * M)
  set Ψ : P → V → W × Eᵤ := fun p v ↦ Pr (f p v)
  have hlip' : ∀ p ∈ A, ∀ v ∈ closedBall (0 : V) ρ, ∀ v' ∈ closedBall (0 : V) ρ,
      ‖f p v - v - (f p v' - v')‖ ≤ ε * ‖v - v'‖ := fun p hp v hv v' hv' ↦ by
    simpa only [Real.coe_toNNReal _ hε.le] using
      lipschitzOnWith_iff_norm_sub_le.1 (hlip p hp) hv hv'
  -- `f p` is `(1 + ε)`-Lipschitz on the ball.
  have hf : ∀ p ∈ A, ∀ v ∈ closedBall (0 : V) ρ, ∀ v' ∈ closedBall (0 : V) ρ,
      ‖f p v - f p v'‖ ≤ (1 + ε) * ‖v - v'‖ := by
    intro p hp v hv v' hv'
    have h : f p v - f p v' = (f p v - v - (f p v' - v')) + ((v : Eₛ × Eᵤ) - v') := by abel
    rw [h, ← Submodule.coe_sub]
    calc _ ≤ ‖f p v - v - (f p v' - v')‖ + ‖((v - v' : V) : Eₛ × Eᵤ)‖ := norm_add_le _ _
      _ ≤ ε * ‖v - v'‖ + ‖v - v'‖ := by
        rw [Submodule.norm_coe]; exact add_le_add_left (hlip' p hp v hv v' hv') _
      _ = (1 + ε) * ‖v - v'‖ := by ring
  -- In the coordinates `Ψ p`, `f p` differs from `e` by a `‖Pr‖ * ε`-Lipschitz map.
  have hdiff : ∀ p ∈ A, ∀ v ∈ closedBall (0 : V) ρ, ∀ v' ∈ closedBall (0 : V) ρ,
      ‖Ψ p v - Ψ p v' - e (v - v')‖ ≤ Pn * ε * ‖v - v'‖ := by
    intro p hp v hv v' hv'
    have h : Ψ p v - Ψ p v' - e (v - v') = Pr (f p v - v - (f p v' - v')) := by
      simp only [Ψ, he, map_sub, Submodule.coe_sub]; abel
    rw [h, mul_assoc]
    exact (Pr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hlip' p hp v hv v' hv') hPn)
  have happ : ∀ p ∈ A, ApproximatesLinearOn (Ψ p) (e : V →L[ℝ] W × Eᵤ) (closedBall 0 ρ)
      (‖Pr‖₊ * ε.toNNReal) := fun p hp v hv v' hv' ↦ by
    rw [NNReal.coe_mul, coe_nnNorm, Real.coe_toNNReal _ hε.le]; exact hdiff p hp v hv v' hv'
  have hesymm : ∀ y, ‖e.symm y‖ ≤ M * ‖y‖ := fun y ↦
    ((e.symm : W × Eᵤ →L[ℝ] V).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hNM.le (norm_nonneg _))
  -- The reverse Lipschitz estimate for `Ψ p`, uniform in `p`.
  have hanti : ∀ p ∈ A, ∀ v ∈ closedBall (0 : V) ρ, ∀ v' ∈ closedBall (0 : V) ρ,
      (1 - a) * ‖v - v'‖ ≤ M * ‖Ψ p v - Ψ p v'‖ := by
    intro p hp v hv v' hv'
    have h := (happ p hp).one_sub_mul_norm_sub_le (P := (0 : V →+ W × Eᵤ)) hM.le
      (fun z _ ↦ by simpa only [AddMonoidHom.zero_apply, norm_zero, add_zero,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using hesymm (e z)) hv hv'
    simpa only [NNReal.coe_mul, coe_nnNorm, Real.coe_toNNReal _ hε.le, AddMonoidHom.zero_apply,
      sub_zero, norm_zero, add_zero] using h
  have hsurj : ∀ p ∈ A, closedBall (0 : W × Eᵤ) δ ⊆ Ψ p '' closedBall 0 ρ := by
    intro p hp y hy
    let g : ContinuousLinearMap.NonlinearRightInverse (e : V →L[ℝ] W × Eᵤ) :=
      { toFun := e.symm
        nnNorm := M.toNNReal
        bound' := fun y ↦ (hesymm y).trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (norm_nonneg _))
        right_inv' := e.apply_symm_apply }
    refine (happ p hp).surjOn_closedBall_of_nonlinearRightInverse g hρ.le subset_rfl ?_
    have hΨ0 : ‖Ψ p 0‖ ≤ Pn * ε :=
      (Pr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h0 p hp) hPn)
    have hy' : ‖y‖ ≤ δ := mem_closedBall_zero_iff.1 hy
    have hPε : Pn * ε ≤ 1 / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]; simp only [a] at hε₁; linarith
    have key : δ + ρ / (4 * M) = (M⁻¹ - 1 / (2 * M)) * ρ := by
      simp only [δ]; field_simp; ring
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - Ψ p 0‖ ≤ ‖y‖ + ‖Ψ p 0‖ := norm_sub_le _ _
      _ ≤ δ + ρ / (4 * M) := by linarith
      _ ≤ (M⁻¹ - Pn * ε) * ρ := by rw [key]; gcongr
      _ = (((M.toNNReal : ℝ≥0) : ℝ)⁻¹ - ((‖Pr‖₊ * ε.toNNReal : ℝ≥0) : ℝ)) * ρ := by
        rw [NNReal.coe_mul, coe_nnNorm, Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ hM.le]
  set u : P → W × Eᵤ → V := fun p y ↦ invFunOn (Ψ p) (closedBall 0 ρ) y
  have hu : ∀ p ∈ A, ∀ y ∈ closedBall (0 : W × Eᵤ) δ, u p y ∈ closedBall 0 ρ ∧ Ψ p (u p y) = y :=
    fun p hp y hy ↦ ⟨invFunOn_mem (hsurj p hp hy), invFunOn_eq (hsurj p hp hy)⟩
  have hπ : ∀ (x : Eₛ) (s : W), x - s ∈ C ↔ π x = s := fun x s ↦ by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC, map_sub,
      Submodule.projectionOnto_apply_left, sub_eq_zero]
  have hsz : ∀ {s : W} {z : Eᵤ}, s ∈ closedBall 0 δ → z ∈ closedBall 0 δ →
      ((s, z) : W × Eᵤ) ∈ closedBall 0 δ := fun hs hz ↦
    mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨mem_closedBall_zero_iff.1 hs, mem_closedBall_zero_iff.1 hz⟩)
  refine ⟨fun p s z ↦ (f p (u p (s, z))).1, ?_, ?_, ?_, ?_⟩
  · intro p hp s hs
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
    obtain ⟨h1, h2⟩ := hu p hp _ (hsz hs hz)
    obtain ⟨h1', h2'⟩ := hu p hp _ (hsz hs hz')
    have hA := hanti p hp _ h1 _ h1'
    have hn : ‖((s, z) : W × Eᵤ) - (s, z')‖ = ‖z - z'‖ := by simp [Prod.norm_def]
    rw [h2, h2', hn] at hA
    rw [dist_eq_norm, dist_eq_norm]
    have h3 : ‖(f p (u p (s, z))).1 - (f p (u p (s, z'))).1‖ ≤
        (1 + ε) * ‖u p (s, z) - u p (s, z')‖ := by
      rw [← Prod.fst_sub]; exact (norm_fst_le _).trans (hf p hp _ h1 _ h1')
    refine h3.trans (le_of_mul_le_mul_left ?_ ha)
    calc (1 - a) * ((1 + ε) * ‖u p (s, z) - u p (s, z')‖)
        = (1 + ε) * ((1 - a) * ‖u p (s, z) - u p (s, z')‖) := by ring
      _ ≤ (1 + ε) * (M * ‖z - z'‖) := mul_le_mul_of_nonneg_left hA (by linarith)
      _ = ((1 + ε) * M) * ‖z - z'‖ := by ring
      _ ≤ (L * (1 - a)) * ‖z - z'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = (1 - a) * (L * ‖z - z'‖) := by ring
  · intro p hp s hs z hz
    obtain ⟨h1, h2⟩ := hu p hp _ (hsz hs hz)
    simp only [Ψ, hPr, Prod.mk.injEq] at h2
    exact ⟨⟨u p (s, z), h1, Prod.ext rfl h2.2⟩, (hπ _ _).2 h2.1⟩
  · intro p hp s hs v hv hvC hvz
    obtain ⟨h1, h2⟩ := hu p hp _ (hsz hs hvz)
    have hΨv : Ψ p v = (s, (f p v).2) := by simp only [Ψ, hPr, (hπ _ _).1 hvC]
    have hA := hanti p hp _ h1 _ hv
    rw [h2, hΨv, sub_self, norm_zero, mul_zero] at hA
    have huv : u p (s, (f p v).2) = v :=
      sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (u p (s, (f p v).2) - v)]))
    dsimp only
    rw [huv]
  · have hG : ContinuousOn (fun q : P × V ↦ f q.1 q.2) (A ×ˢ closedBall 0 ρ) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (1 + ε).toNNReal
        (fun p hp ↦ LipschitzOnWith.of_dist_le_mul fun v hv v' hv' ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
          exact hf p hp v hv v' hv')
        (fun v hv ↦ hcont v hv)
    have hU : ContinuousOn (fun q : P × (W × Eᵤ) ↦ u q.1 q.2) (A ×ˢ closedBall 0 δ) := by
      refine continuousOn_of_apply_eq_of_norm_sub_le (K := (M / (1 - a)).toNNReal) hu
        (fun p hp v hv v' hv' ↦ ?_) fun v hv ↦
          Pr.continuous.comp_continuousOn (hcont v hv)
      rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith [hanti p hp v hv v' hv']
    have hU' : ContinuousOn (fun q : P × W × Eᵤ ↦ u q.1 (q.2.1, q.2.2))
        (A ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) :=
      hU.comp (by fun_prop : Continuous fun q : P × W × Eᵤ ↦ (q.1, (q.2.1, q.2.2))).continuousOn
        fun q hq ↦ ⟨hq.1, hsz hq.2.1 hq.2.2⟩
    exact continuous_fst.comp_continuousOn (hG.comp (continuousOn_fst.prodMk hU')
      fun q hq ↦ ⟨hq.1, (hu _ hq.1 _ (hsz hq.2.1 hq.2.2)).1⟩)

end SymplecticGeometry

end

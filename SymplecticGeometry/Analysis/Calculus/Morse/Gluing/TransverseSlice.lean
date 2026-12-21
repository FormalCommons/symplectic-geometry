/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Normed.Module.Ball.Pointwise
import SymplecticGeometry.LinearAlgebra.Prod
import SymplecticGeometry.LinearAlgebra.Projection
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Topology.MetricSpace.Antilipschitz.InverseFamily

/-!
# Slicing a perturbed subspace transverse to the stable factor

Let `V` be a subspace of `Eₛ × Eᵤ`, both factors of finite dimension, that is transverse to the
stable factor `Eₛ × {0}`, let `W = {x | (x, 0) ∈ V}` be the part of `V` in the stable factor, and
let `C` be a complement of `W` in `Eₛ`. Then `V ∩ (C × Eᵤ)` is the graph of a linear map
`σ : Eᵤ → Eₛ`, which is unique (`Submodule.existsUnique_linearMap_mem_and_prodMk_mem`), and the
affine subspaces `s + C × Eᵤ`, for `s ∈ W`, slice `V` into the parallel graphs of `z ↦ s + σ z`.
This file shows that this survives a perturbation which is small in Lipschitz constant: the image
of a ball of `V` under a map `f` with `f - id` `ε`-Lipschitz and `f 0` `ε`-small is sliced
by the same subspaces into graphs `{(γ s z, z)}` of maps over a ball of `Eᵤ`, which are
`L`-Lipschitz for any given `L > ‖σ‖` once `ε` is small. For a family of such maps continuous in
a parameter, the slices `γ` depend continuously on the parameter and on `(s, z)`.

In the gluing of broken trajectories through several boxes, this is how the discs carried into
a box, which are close to a subspace transverse to its stable factor, become entrance discs, in
the form that `SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs` asks for.

## Main results

* `SymplecticGeometry.exists_lipschitzOnWith_slice`: the slicing, with Lipschitz constants as
  close to `‖σ‖` as wanted and `ε` and the ratio of the radii independent of the radius,
  the description of each slice as a graph, also of the image of a larger ball, and the
  continuity in the parameter.

## Implementation notes

In the coordinates `Ψ v = (π (f v).1, (f v).2)` on `W × Eᵤ`, where `π : Eₛ → W` is the projection
along `C`, a point `f v` lies in `s + C × Eᵤ` exactly when the first coordinate of `Ψ v` is `s`.
At `f = id` these coordinates are a linear isomorphism `e : V ≃L[ℝ] W × Eᵤ`
(`Submodule.bijective_projectionOnto_prodMap_comp_subtype`; this is where the transversality is
used), and for the perturbed map they approximate `e` in the sense of `ApproximatesLinearOn`.
Tau Ceti's `ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le` inverts them on a ball, and
its `ApproximatesLinearOn.one_sub_mul_norm_sub_le` gives a reverse Lipschitz estimate that is
uniform in the parameter. The slice `γ s z` is the first component of `f` at the preimage `w` of
`(s, z)`; it equals `s + σ z + T (f w - w)`, where `T x = x.1 - π x.1 - σ x.2` vanishes on `V`
(`Submodule.fst_eq_projectionOnto_add_of_mem`), and this form gives the Lipschitz constant
`‖σ‖ + ‖T‖ ε K`, with `K` the reverse Lipschitz constant. The continuity in the parameter is
Tau Ceti's `TauCeti.continuousOn_rightInvOn_family_of_antilipschitzWith`. All this is done at a
fixed radius;
rescaling by the radius then makes `ε` and the ratio of the radii independent of it. So the
slices of a smaller ball agree with those of a larger one where both are defined, and cover the
image of the larger ball as well.

The construction adapts Tau Ceti's graph transform, `TauCeti.graphTransform` with
`TauCeti.graphTransform_spec` (in `TauCeti/Dynamics/LambdaLemma/Nonlinear.lean`, copied in
`SymplecticGeometry/Dynamics/LambdaLemma/Nonlinear.lean`): there too a map that approximates a
linear isomorphism is inverted on a ball by `invFunOn`, the new graph is read off as the first
component at the preimage, and its Lipschitz constant comes from the reverse estimate. Here the
map inverted is `Ψ` on a ball of `V`, with values in `W × Eᵤ`, rather than the unstable
component along a graph, and the parameter `s` selects the slice.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Function Metric Set Filter Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [FiniteDimensional ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [FiniteDimensional ℝ Eᵤ]

/-- The slicing of `exists_lipschitzOnWith_slice` at a fixed radius `ρ`, with `ε` and `δ`
depending on `ρ` and the bound `‖f p 0‖ ≤ ε`. -/
private theorem exists_lipschitzOnWith_slice_of_radius {V : Submodule ℝ (Eₛ × Eᵤ)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ Eᵤ) = ⊤) {C : Submodule ℝ Eₛ}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) C) :
    ∃ σ : Eᵤ →L[ℝ] Eₛ, (∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) ∧
    ∀ L > ‖σ‖₊, ∀ ρ > (0 : ℝ), ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > (0 : ℝ),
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
      (Submodule.bijective_projectionOnto_prodMap_comp_subtype hV hC)).toContinuousLinearEquiv
  set Pr : Eₛ × Eᵤ →L[ℝ] W × Eᵤ := LinearMap.toContinuousLinearMap (π.prodMap LinearMap.id)
  have hPr : ∀ x : Eₛ × Eᵤ, Pr x = (π x.1, x.2) := fun x ↦ by simp [Pr]
  have he : ∀ v : V, e v = Pr v := fun v ↦ by simp [e, Pr, π, W]
  have hπ : ∀ (x : Eₛ) (s : W), x - s ∈ C ↔ π x = s := fun _ _ ↦
    (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).symm
  -- The linear slice `σ` of `V` through `0`.
  obtain ⟨σ₀, hσ₀, -⟩ := Submodule.existsUnique_linearMap_mem_and_prodMk_mem hV hC
  set σ : Eᵤ →L[ℝ] Eₛ := LinearMap.toContinuousLinearMap σ₀
  have hσV : ∀ z, σ z ∈ C ∧ (σ z, z) ∈ V := fun z ↦ by simpa [σ] using hσ₀ z
  -- `T x = x.1 - π x.1 - σ x.2` vanishes on `V`.
  set T : Eₛ × Eᵤ →L[ℝ] Eₛ := ContinuousLinearMap.fst ℝ Eₛ Eᵤ -
    W.subtypeL ∘L ContinuousLinearMap.fst ℝ W Eᵤ ∘L Pr - σ ∘L ContinuousLinearMap.snd ℝ Eₛ Eᵤ
  have hT : ∀ x : Eₛ × Eᵤ, x.1 = π x.1 + σ x.2 + T x := fun x ↦ by simp [T, hPr]
  have hTV : ∀ v : V, T v = 0 := fun v ↦ by
    simpa [σ, π, W] using
      (hT v).symm.trans (Submodule.fst_eq_projectionOnto_add_of_mem hC hσ₀ v.property)
  refine ⟨σ, hσV, fun L hL ρ hρ ↦ ?_⟩
  set M : ℝ≥0 := ‖(e.symm : W × Eᵤ →L[ℝ] V)‖₊ + 1
  have hM : (0 : ℝ) < M := by positivity
  have hesymm : ‖(e.symm : W × Eᵤ →L[ℝ] V)‖ ≤ M := by simp [M]
  have hest : ∀ z : V, ‖z‖ ≤ M * ‖e z‖ := fun z ↦ by
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      ((e.symm : W × Eᵤ →L[ℝ] V).le_opNorm (e z)).trans
        (mul_le_mul_of_nonneg_right hesymm (norm_nonneg _))
  -- Choose `ε` small enough for the three estimates below.
  obtain ⟨ε, hε, h₁, h₂, h₃⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * M * (‖Pr‖ * ε) < 1 ∧
      ‖σ‖ + ‖T‖ * (ε * (2 * M)) < L ∧ ‖Pr‖ * ε < ρ / (4 * M) := by
    have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, 2 * M * (‖Pr‖ * ε) < 1 :=
      (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds (by norm_num))
    have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, ‖σ‖ + ‖T‖ * (ε * (2 * M)) < L :=
      (Continuous.tendsto (by fun_prop) 0).eventually
        (gt_mem_nhds (by simpa using NNReal.coe_lt_coe.2 hL))
    have h₃ : ∀ᶠ ε : ℝ in 𝓝 0, ‖Pr‖ * ε < ρ / (4 * M) :=
      (Continuous.tendsto (by fun_prop) 0).eventually
        (gt_mem_nhds (by simp only [mul_zero]; positivity))
    obtain ⟨ε, h, hε⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) (h₁.and (h₂.and h₃))).and
        self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h.1, h.2.1, h.2.2⟩
  lift ε to ℝ≥0 using hε.le
  set δ := ρ / (4 * M)
  refine ⟨ε, by exact_mod_cast hε, δ, by positivity, ?_⟩
  intro P _ A f hlip h0 hcont
  set Ψ : P → V → W × Eᵤ := fun p v ↦ Pr (f p v)
  -- In the coordinates `Ψ p`, `f p` differs from `e` by a `‖Pr‖ * ε`-Lipschitz map.
  have happ : ∀ p ∈ A, ApproximatesLinearOn (Ψ p) (e : V →L[ℝ] W × Eᵤ) (closedBall 0 ρ)
      (‖Pr‖₊ * ε) := fun p hp ↦ by
    refine LipschitzOnWith.approximatesLinearOn ?_
    have h : Ψ p - ⇑(e : V →L[ℝ] W × Eᵤ) = Pr ∘ fun v ↦ f p v - v := by
      ext1 v; simp [Ψ, he]
    rw [h]
    exact Pr.lipschitzWith.comp_lipschitzOnWith (hlip p hp)
  -- The reverse Lipschitz estimate for `Ψ p`, uniform in `p`.
  have hanti : ∀ p ∈ A,
      AntilipschitzWith (2 * M) ((closedBall (0 : V) ρ).domRestrict (Ψ p)) := fun p hp ↦ by
    refine AntilipschitzWith.of_le_mul_dist fun v v' ↦ ?_
    have h := (happ p hp).one_sub_mul_norm_sub_le (P := (0 : V →+ W × Eᵤ)) hM.le
      (fun z _ ↦ by simpa using hest z) v.property v'.property
    simp only [AddMonoidHom.zero_apply, sub_zero, norm_zero, add_zero, NNReal.coe_mul,
      coe_nnNorm] at h
    simp only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm, NNReal.coe_mul,
      NNReal.coe_ofNat]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - M * (‖Pr‖ * ε))
      (norm_nonneg ((v : V) - v'))]
  have hsurj : ∀ p ∈ A, ∀ y ∈ closedBall (0 : W × Eᵤ) δ, ∃ v ∈ closedBall 0 ρ, Ψ p v = y := by
    intro p hp y hy
    have hΨ0 : ‖Ψ p 0‖ ≤ ‖Pr‖ * ε :=
      (Pr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h0 p hp) (norm_nonneg _))
    have hr : 2 * M * ‖Ψ p 0 - y‖ ≤ ρ := by
      calc _ ≤ 2 * M * (‖Pr‖ * ε + δ) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add hΨ0 (mem_closedBall_zero_iff.1 hy))
        _ ≤ 2 * M * (δ + δ) := by gcongr
        _ = ρ := by simp only [δ]; field_simp; ring
    obtain ⟨v, hv, hv0, -⟩ := ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le
      (f := fun v ↦ Ψ p v - y)
      (fun v hv v' hv' ↦ by simpa only [sub_sub_sub_cancel_right] using happ p hp v hv v' hv')
      hesymm (by push_cast; linarith) hr
    exact ⟨v, closedBall_subset_closedBall hr hv, sub_eq_zero.1 hv0⟩
  set u : P → W × Eᵤ → V := fun p y ↦ invFunOn (Ψ p) (closedBall 0 ρ) y
  have hu : ∀ p ∈ A, ∀ y ∈ closedBall (0 : W × Eᵤ) δ, u p y ∈ closedBall 0 ρ ∧ Ψ p (u p y) = y :=
    fun p hp y hy ↦ invFunOn_pos (hsurj p hp y hy)
  have hsz : ∀ {s : W} {z : Eᵤ}, s ∈ closedBall 0 δ → z ∈ closedBall 0 δ →
      ((s, z) : W × Eᵤ) ∈ closedBall 0 δ := fun hs hz ↦ by
    rw [← Prod.mk_zero_zero, ← closedBall_prod_same]
    exact ⟨hs, hz⟩
  -- The point of the image over `(s, z)`, written with `σ` and the correction `T`.
  have hgraph : ∀ p ∈ A, ∀ s ∈ closedBall (0 : W) δ, ∀ z ∈ closedBall (0 : Eᵤ) δ,
      π (f p (u p (s, z))).1 = s ∧
        f p (u p (s, z)) = ((s : Eₛ) + σ z + T (f p (u p (s, z)) - u p (s, z)), z) := by
    intro p hp s hs z hz
    have h2 := (hu p hp _ (hsz hs hz)).2
    set w := u p (s, z)
    simp only [Ψ, hPr, Prod.mk.injEq] at h2
    refine ⟨h2.1, Prod.ext ?_ h2.2⟩
    calc (f p w).1 = π (f p w).1 + σ (f p w).2 + T (f p w) := hT _
      _ = _ := by rw [h2.1, h2.2, map_sub, hTV, sub_zero]
  refine ⟨fun p s z ↦ (s : Eₛ) + σ z + T (f p (u p (s, z)) - u p (s, z)), ?_, ?_, ?_, ?_⟩
  · intro p hp s hs
    have hulip : LipschitzOnWith (2 * M) (u p) (closedBall 0 δ) :=
      lipschitzOnWith_iff_restrict.2 ((hanti p hp).to_rightInvOn'
        (fun y hy ↦ (hu p hp y hy).1) fun y hy ↦ (hu p hp y hy).2)
    have h := ((LipschitzWith.const (s : Eₛ)).add σ.lipschitzWith).lipschitzOnWith.add
      (T.lipschitzWith.comp_lipschitzOnWith ((hlip p hp).comp
        (hulip.comp (LipschitzWith.prodMk_left s).lipschitzOnWith fun z hz ↦ hsz hs hz)
        fun z hz ↦ (hu p hp _ (hsz hs hz)).1))
    refine h.weaken ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · intro p hp s hs z hz
    obtain ⟨hπs, h⟩ := hgraph p hp s hs z hz
    refine ⟨⟨u p (s, z), (hu p hp _ (hsz hs hz)).1, h⟩, (hπ _ _).2 ?_⟩
    rwa [h] at hπs
  · intro p hp s hs v hv hvC hvz
    obtain ⟨h1, h2⟩ := hu p hp _ (hsz hs hvz)
    have hΨv : Ψ p v = (s, (f p v).2) := by simp only [Ψ, hPr, (hπ _ _).1 hvC]
    have huv : u p (s, (f p v).2) = v :=
      injOn_iff_injective.2 (hanti p hp).injective h1 hv (h2.trans hΨv.symm)
    dsimp only
    rw [huv, map_sub, hTV, sub_zero, hT (f p v), (hπ _ _).1 hvC]
  · have hG : ContinuousOn (fun q : P × V ↦ f q.1 q.2) (A ×ˢ closedBall 0 ρ) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (ε + 1)
        (fun p hp ↦ by simpa using (hlip p hp).add (LipschitzWith.subtypeVal _).lipschitzOnWith)
        hcont
    have hU : ContinuousOn (fun q : P × (W × Eᵤ) ↦ u q.1 q.2) (A ×ˢ closedBall 0 δ) :=
      TauCeti.continuousOn_rightInvOn_family_of_antilipschitzWith (v := fun v p ↦ Ψ p v)
        (fun v hv ↦ Pr.continuous.comp_continuousOn (hcont v hv)) hanti (fun _ hq ↦ hq.1)
        fun q hq ↦ hu q.1 hq.1 q.2 hq.2
    have hU' : ContinuousOn (fun q : P × W × Eᵤ ↦ u q.1 (q.2.1, q.2.2))
        (A ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) :=
      hU.comp (by fun_prop : Continuous fun q : P × W × Eᵤ ↦ (q.1, (q.2.1, q.2.2))).continuousOn
        fun q hq ↦ ⟨hq.1, hsz hq.2.1 hq.2.2⟩
    have hfu : ContinuousOn (fun q : P × W × Eᵤ ↦ f q.1 (u q.1 (q.2.1, q.2.2)))
        (A ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) :=
      hG.comp (continuousOn_fst.prodMk hU') fun q hq ↦ ⟨hq.1, (hu _ hq.1 _ (hsz hq.2.1 hq.2.2)).1⟩
    exact ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).continuousOn.add
      (σ.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn).add
      (T.continuous.comp_continuousOn (hfu.sub (continuous_subtypeVal.comp_continuousOn hU')))

/-- The slicing of `exists_lipschitzOnWith_slice`, uniform in the radius, on one ball: the slices
of the ball of radius `ρ` cover the image of that same ball. -/
private theorem exists_lipschitzOnWith_slice_uniform {V : Submodule ℝ (Eₛ × Eᵤ)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ Eᵤ) = ⊤) {C : Submodule ℝ Eₛ}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) C) :
    ∃ σ : Eᵤ →L[ℝ] Eₛ, (∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) ∧
    ∀ L > ‖σ‖₊, ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > (0 : ℝ), ∀ ρ > (0 : ℝ),
      ∀ {P : Type*} [TopologicalSpace P] {A : Set P} {f : P → V → Eₛ × Eᵤ},
      (∀ p ∈ A, LipschitzOnWith ε (fun v ↦ f p v - v) (closedBall 0 ρ)) →
      (∀ p ∈ A, ‖f p 0‖ ≤ ε * ρ) →
      (∀ v ∈ closedBall (0 : V) ρ, ContinuousOn (fun p ↦ f p v) A) →
      ∃ γ : P → V.comap (LinearMap.inl ℝ Eₛ Eᵤ) → Eᵤ → Eₛ,
        (∀ p ∈ A, ∀ s ∈ closedBall 0 (ρ * δ),
          LipschitzOnWith L (γ p s) (closedBall 0 (ρ * δ))) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall 0 (ρ * δ), ∀ z ∈ closedBall (0 : Eᵤ) (ρ * δ),
          (γ p s z, z) ∈ f p '' closedBall 0 ρ ∧ γ p s z - s ∈ C) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) (ρ * δ),
          ∀ v ∈ closedBall 0 ρ, (f p v).1 - s ∈ C →
          (f p v).2 ∈ closedBall 0 (ρ * δ) → γ p s (f p v).2 = (f p v).1) ∧
        ContinuousOn (fun q : P × V.comap (LinearMap.inl ℝ Eₛ Eᵤ) × Eᵤ ↦ γ q.1 q.2.1 q.2.2)
          (A ×ˢ closedBall 0 (ρ * δ) ×ˢ closedBall 0 (ρ * δ)) := by
  obtain ⟨σ, hσ, H⟩ := exists_lipschitzOnWith_slice_of_radius hV hC
  refine ⟨σ, hσ, fun L hL ↦ ?_⟩
  obtain ⟨ε, hε, δ, hδ, H⟩ := H L hL 1 one_pos
  refine ⟨ε, hε, δ, hδ, fun ρ hρ P _ A f hlip h0 hcont ↦ ?_⟩
  -- Rescale by `ρ`: `F p v = ρ⁻¹ • f p (ρ • v)` satisfies the hypotheses for the radius `1`.
  have hn : ‖ρ‖ = ρ := Real.norm_of_nonneg hρ.le
  have hnn : ∀ K : ℝ≥0, ‖ρ⁻¹‖₊ * (K * ‖ρ‖₊) = K := fun K ↦ by
    rw [nnNorm_inv, mul_comm K, ← mul_assoc, inv_mul_cancel₀ (by simpa using hρ.ne'), one_mul]
  have hnn' : ∀ K : ℝ≥0, ‖ρ‖₊ * (K * ‖ρ⁻¹‖₊) = K := fun K ↦ by
    rw [mul_comm K, ← mul_assoc, mul_comm ‖ρ‖₊, mul_assoc, mul_comm ‖ρ‖₊, hnn]
  have hball : MapsTo (ρ • · : V → V) (closedBall 0 1) (closedBall 0 ρ) := fun v hv ↦ by
    simpa [norm_smul, hn] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) hρ.le
  set F : P → V → Eₛ × Eᵤ := fun p v ↦ ρ⁻¹ • f p (ρ • v)
  have hF : ∀ p v, F p (ρ⁻¹ • v) = ρ⁻¹ • f p v := fun p v ↦ by simp [F, smul_inv_smul₀ hρ.ne']
  obtain ⟨γ, hγL, hγ, hγu, hγc⟩ := H (f := F)
    (fun p hp ↦ by
      convert (lipschitzWith_smul ρ⁻¹).comp_lipschitzOnWith
        ((hlip p hp).comp (lipschitzWith_smul ρ).lipschitzOnWith hball) using 1
      · exact (hnn ε).symm
      · ext1 v
        simp [F, smul_sub, inv_smul_smul₀ hρ.ne'])
    (fun p hp ↦ by
      simp only [F, smul_zero, norm_smul, norm_inv, hn]
      calc _ ≤ ρ⁻¹ * (ε * ρ) := by gcongr; exact h0 p hp
        _ = ε := by field_simp)
    (fun v hv ↦ (hcont _ (hball hv)).const_smul ρ⁻¹)
  -- The balls of radius `ρ * a` are scaled by `ρ⁻¹` into those of radius `a`.
  have hs₁ : ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) (ρ * δ),
      ρ⁻¹ • s ∈ closedBall 0 δ := fun s hs ↦
    (inv_smul_mem_closedBall_zero_iff hρ.ne').2 (by rwa [hn])
  have hz₁ : MapsTo (ρ⁻¹ • · : Eᵤ → Eᵤ) (closedBall 0 (ρ * δ)) (closedBall 0 δ) :=
    fun z hz ↦ (inv_smul_mem_closedBall_zero_iff hρ.ne').2 (by rwa [hn])
  refine ⟨fun p s z ↦ ρ • γ p (ρ⁻¹ • s) (ρ⁻¹ • z), fun p hp s hs ↦ ?_, fun p hp s hs z hz ↦ ?_,
    fun p hp s hs v hv hvC hvz ↦ ?_, ?_⟩
  · convert (lipschitzWith_smul ρ).comp_lipschitzOnWith
      ((hγL p hp _ (hs₁ s hs)).comp (lipschitzWith_smul ρ⁻¹).lipschitzOnWith hz₁) using 1
    exacts [(hnn' L).symm, rfl]
  · obtain ⟨⟨v, hv, hfv⟩, hC'⟩ := hγ p hp _ (hs₁ s hs) _ (hz₁ hz)
    refine ⟨⟨ρ • v, hball hv, ?_⟩, ?_⟩
    · simpa [F, smul_inv_smul₀ hρ.ne'] using congrArg (ρ • ·) hfv
    · simpa [smul_sub, smul_inv_smul₀ hρ.ne'] using C.smul_mem ρ hC'
  · have h := hγu p hp _ (hs₁ s hs) (ρ⁻¹ • v)
      ((inv_smul_mem_closedBall_zero_iff hρ.ne').2 (by rwa [hn, mul_one]))
      (by simpa [hF, ← smul_sub] using C.smul_mem ρ⁻¹ hvC) (by simpa [hF] using hz₁ hvz)
    simp only [hF, Prod.smul_fst, Prod.smul_snd] at h
    simp [h, smul_inv_smul₀ hρ.ne']
  · refine (hγc.comp (by fun_prop : Continuous fun q : P × V.comap (LinearMap.inl ℝ Eₛ Eᵤ) × Eᵤ ↦
      (q.1, ρ⁻¹ • q.2.1, ρ⁻¹ • q.2.2)).continuousOn ?_).const_smul ρ
    exact fun q hq ↦ ⟨hq.1, hs₁ _ hq.2.1, hz₁ hq.2.2⟩

/-- **Slicing a perturbed transverse subspace.** Let `V` be a subspace of `Eₛ × Eᵤ` transverse
to `Eₛ × {0}`, let `W = {x | (x, 0) ∈ V}`, and let `C` be a complement of `W` in `Eₛ`. There is
a continuous linear map `σ : Eᵤ → Eₛ` with `σ z ∈ C` and `(σ z, z) ∈ V` for every `z`, so that its
graph is `V ∩ (C × Eᵤ)` (it is the only one, by
`Submodule.existsUnique_linearMap_mem_and_prodMk_mem`), such that for every `L > ‖σ‖` there are
`ε > 0` and `δ > 0`, independent of the radii, with the following property for all radii
`0 < ρ ≤ ρ'`. Let `f p : V → Eₛ × Eᵤ`, for `p ∈ A`, be maps with `f p - id` `ε`-Lipschitz on the
closed ball of radius `ρ'` of `V` and `‖f p 0‖ ≤ ε * ρ`, continuous in `p` at each point of that
ball. Then there are maps `γ p s : Eᵤ → Eₛ`, for `s ∈ W`, such that for `p ∈ A` and
`‖s‖ ≤ ρ * δ`:
* `γ p s` is `L`-Lipschitz on the closed ball of radius `ρ * δ` of `Eᵤ`;
* its graph `{(γ p s z, z)}` over that ball lies in `f p` of the ball of radius `ρ`, and in the
  affine subspace `s + C × Eᵤ`;
* conversely, every point of `f p` of the larger ball, of radius `ρ'`, that lies in
  `s + C × Eᵤ`, with second component in the ball of radius `ρ * δ`, is on that graph;
* `γ p s z` is continuous in `(p, s, z)` on `A` times these balls.

When `f p` is the inclusion of `V`, the second point puts these graphs in `V`, so that they are
the slices `z ↦ s + σ z` of `V` by the subspaces `s + C × Eᵤ`, whose Lipschitz constant is
`‖σ‖`. -/
theorem exists_lipschitzOnWith_slice {V : Submodule ℝ (Eₛ × Eᵤ)}
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ Eᵤ) = ⊤) {C : Submodule ℝ Eₛ}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) C) :
    ∃ σ : Eᵤ →L[ℝ] Eₛ, (∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) ∧
    ∀ L > ‖σ‖₊, ∃ ε : ℝ≥0, 0 < ε ∧ ∃ δ > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ ρ' ≥ ρ,
      ∀ {P : Type*} [TopologicalSpace P] {A : Set P} {f : P → V → Eₛ × Eᵤ},
      (∀ p ∈ A, LipschitzOnWith ε (fun v ↦ f p v - v) (closedBall 0 ρ')) →
      (∀ p ∈ A, ‖f p 0‖ ≤ ε * ρ) →
      (∀ v ∈ closedBall (0 : V) ρ', ContinuousOn (fun p ↦ f p v) A) →
      ∃ γ : P → V.comap (LinearMap.inl ℝ Eₛ Eᵤ) → Eᵤ → Eₛ,
        (∀ p ∈ A, ∀ s ∈ closedBall 0 (ρ * δ),
          LipschitzOnWith L (γ p s) (closedBall 0 (ρ * δ))) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall 0 (ρ * δ), ∀ z ∈ closedBall (0 : Eᵤ) (ρ * δ),
          (γ p s z, z) ∈ f p '' closedBall 0 ρ ∧ γ p s z - s ∈ C) ∧
        (∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ Eᵤ)) (ρ * δ),
          ∀ v ∈ closedBall 0 ρ', (f p v).1 - s ∈ C →
          (f p v).2 ∈ closedBall 0 (ρ * δ) → γ p s (f p v).2 = (f p v).1) ∧
        ContinuousOn (fun q : P × V.comap (LinearMap.inl ℝ Eₛ Eᵤ) × Eᵤ ↦ γ q.1 q.2.1 q.2.2)
          (A ×ˢ closedBall 0 (ρ * δ) ×ˢ closedBall 0 (ρ * δ)) := by
  obtain ⟨σ, hσ, H⟩ := exists_lipschitzOnWith_slice_uniform hV hC
  refine ⟨σ, hσ, fun L hL ↦ ?_⟩
  obtain ⟨ε, hε, δ, hδ, H⟩ := H L hL
  refine ⟨ε, hε, δ, hδ, fun ρ hρ ρ' hρ' P _ A f hlip h0 hcont ↦ ?_⟩
  -- The slices `γ₀` of the larger ball cover its image; the slices `γ` of the smaller one agree
  -- with them where both are defined.
  have hball := closedBall_subset_closedBall (x := (0 : V)) hρ'
  have hρδ : ρ * δ ≤ ρ' * δ := by gcongr
  obtain ⟨γ₀, -, -, hγ₀u, -⟩ := H ρ' (hρ.trans_le hρ') hlip
    (fun p hp ↦ (h0 p hp).trans (by gcongr)) hcont
  obtain ⟨γ, hγL, hγ, -, hγc⟩ := H ρ hρ (fun p hp ↦ (hlip p hp).mono hball) h0
    (fun v hv ↦ hcont v (hball hv))
  refine ⟨γ, hγL, hγ, fun p hp s hs v hv hvC hvz ↦ ?_, hγc⟩
  have hs' := closedBall_subset_closedBall hρδ hs
  obtain ⟨⟨w, hw, hfw⟩, hC'⟩ := hγ p hp s hs _ hvz
  have e₁ := hγ₀u p hp s hs' w (hball hw) (by rw [hfw]; exact hC')
    (by rw [hfw]; exact closedBall_subset_closedBall hρδ hvz)
  simp only [hfw] at e₁
  rw [← e₁]
  exact hγ₀u p hp s hs' v hv hvC (closedBall_subset_closedBall hρδ hvz)

end SymplecticGeometry

end

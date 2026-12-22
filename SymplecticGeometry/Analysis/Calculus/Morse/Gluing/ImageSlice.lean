/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransverseSlice
public import SymplecticGeometry.Analysis.Normed.Operator.LipschitzFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import SymplecticGeometry.LinearAlgebra.Projection

/-!
# Slicing the image of Lipschitz graphs under a strictly differentiable map

Let `Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'` be strictly differentiable at a point `x₀ = (0, u₀)` of the unstable
factor, with `Ψ x₀ = (s₀, 0)` in the stable factor, and suppose that its derivative `D` is
injective on the unstable factor, with image `V` transverse to the stable factor `Eₛ' × {0}`. Take
a family of maps `h p : Eᵤ → Eₛ`, continuous in the parameter `p`, which tend to `0` near `u₀` in
the Lipschitz sense as `p → p₀`: their graphs approach the unstable factor, with slopes tending to
zero. This file shows that, for `p` near `p₀`, the images under `Ψ` of these graphs are sliced, by
the affine subspaces `s₀ + s + C × Eᵤ'` for `s` in `W = {x | (x, 0) ∈ V}` and `C` a complement of
`W`, into graphs of maps `γ p s : Eᵤ' → Eₛ'` with one Lipschitz constant, continuous in
`(p, s, z)`.

In the gluing of broken trajectories through several boxes, `h` is the family of exits of one box
(`SymplecticGeometry.exists_continuousOn_pairs_and_graph_eq_exits`, indexed by the gluing
parameter and the disc, with limit at the gluing parameter `0`), and `Ψ` is the transition to the
next box; the slices are the entrance discs of that box.

## Main results

* `SymplecticGeometry.exists_lipschitzOnWith_slice_image_graph`: the slicing of the images of the
  graphs, with a uniform Lipschitz constant that may be any constant above the norm of the linear
  map whose graph is the slice of `V` through `0`, the description of each image as the union
  of the slices, the continuity in `(p, s, z)`, the slices of the image of the unstable factor
  itself, and the homeomorphism that indexes, by a ball of `W`, the points of that image on the
  stable factor.

## Implementation notes

The images are read as maps on a ball of `V`: the inverse `D⁻¹ : V ≃L[ℝ] Eᵤ` of `u ↦ D (0, u)`
sends a point `v` of `V` to the point `u₀ + D⁻¹ v` of `Eᵤ`, and
`v ↦ Ψ (h p (u₀ + D⁻¹ v), u₀ + D⁻¹ v) - Ψ x₀` is the image of the graph of `h p`, translated.
The map `v ↦ (h p (u₀ + D⁻¹ v), u₀ + D⁻¹ v)` approximates `v ↦ (0, D⁻¹ v)` in the sense of
`ApproximatesLinearOn`, and `Ψ` approximates `D` near `x₀`
(`HasStrictFDerivAt.approximates_deriv_on_nhds`), so by `ApproximatesLinearOn.comp` the image
map minus the inclusion of `V` is `ε`-Lipschitz on a ball of `V`; its value at `0` is small
compared with the radius of the ball. The slicing `SymplecticGeometry.exists_lipschitzOnWith_slice`
then applies. There `ε` does not depend on the radius, which is needed because the radius must be
chosen after `ε`: the neighbourhood of `x₀` on which `Ψ` approximates `D` within `ε` shrinks with
`ε`.

The slices must lie in the image of the graph over the same ball of `Eᵤ` whose image they cover,
and since `D⁻¹` is not an isometry, no ball of `V` is sent onto a ball of `Eᵤ`. So the slicing
is applied with two balls of `V`, as `SymplecticGeometry.exists_lipschitzOnWith_slice` allows: a
smaller ball `B₁`, such that `u₀ + D⁻¹ B₁` lies in a ball `B'` of `Eᵤ`, carries the slices, which
then lie in the image of the graph over `B'`; and they cover the image of a larger ball `B`, which
`D⁻¹` sends onto a set that contains `B' - u₀`.

Tau Ceti's two-box corner model,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, carries the exits of a linear
box to the next box by the inverse function theorem, applied to the composite of the transition
with an explicit exit map, which is strictly differentiable
(`TauCeti.hasStrictFDerivAt_toLp_smul_smul`). Exits of a nonlinear box are only Lipschitz graphs,
so here the strict derivative of the transition alone is used, together with Lipschitz bounds.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Function Metric Set Filter Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ Eₛ' Eᵤ' : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  [NormedAddCommGroup Eₛ'] [NormedSpace ℝ Eₛ'] [FiniteDimensional ℝ Eₛ']
  [NormedAddCommGroup Eᵤ'] [NormedSpace ℝ Eᵤ'] [FiniteDimensional ℝ Eᵤ']

omit [FiniteDimensional ℝ Eₛ'] [FiniteDimensional ℝ Eᵤ'] in
/-- The graph of `h` over the ball of radius `ρ` around `u₀`, read on `V` through `Kf`, lies in
the ball of radius `r` around `(0, u₀)`, and its image under `Ψ` minus the inclusion of `V` is
Lipschitz there, with a constant that is small when `c` and `δ` are. -/
private theorem mapsTo_and_lipschitzOnWith_image_graph_sub {Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'}
    {D : Eₛ × Eᵤ →L[ℝ] Eₛ' × Eᵤ'} {u₀ : Eᵤ} {r R ρ : ℝ} {c δ : ℝ≥0}
    (hΨ : ApproximatesLinearOn Ψ D (closedBall (0, u₀) r) c) {V : Submodule ℝ (Eₛ' × Eᵤ')}
    (Kf : V ≃L[ℝ] Eᵤ) (hKD : ∀ v : V, D (0, Kf v) = v) {h : Eᵤ → Eₛ}
    (hlip : LipschitzOnWith δ h (closedBall u₀ R)) (hb : ∀ u ∈ closedBall u₀ R, ‖h u‖ ≤ δ)
    (hδr : δ ≤ r) (hKr : MapsTo (fun v ↦ u₀ + Kf v) (closedBall 0 ρ) (closedBall u₀ r))
    (hKR : MapsTo (fun v ↦ u₀ + Kf v) (closedBall 0 ρ) (closedBall u₀ R)) :
    MapsTo (fun v ↦ (h (u₀ + Kf v), u₀ + Kf v)) (closedBall 0 ρ) (closedBall (0, u₀) r) ∧
    LipschitzOnWith (c * (‖(Kf : V →L[ℝ] Eᵤ)‖₊ + δ * ‖(Kf : V →L[ℝ] Eᵤ)‖₊) +
        ‖D‖₊ * (δ * ‖(Kf : V →L[ℝ] Eᵤ)‖₊))
      (fun v ↦ Ψ (h (u₀ + Kf v), u₀ + Kf v) - Ψ (0, u₀) - v) (closedBall 0 ρ) := by
  set g : V → Eₛ × Eᵤ := fun v ↦ (h (u₀ + Kf v), u₀ + Kf v)
  have hgr : MapsTo g (closedBall 0 ρ) (closedBall ((0 : Eₛ), u₀) r) := fun v hv ↦ by
    rw [mem_closedBall_iff_norm, norm_prod_le_iff]
    refine ⟨by simpa using (hb _ (hKR hv)).trans hδr, ?_⟩
    simpa [g, mem_closedBall_iff_norm] using hKr hv
  -- `g` approximates `v ↦ (0, Kf v)` within `δ * ‖Kf‖`.
  have hg : ApproximatesLinearOn g (ContinuousLinearMap.inr ℝ Eₛ Eᵤ ∘L (Kf : V →L[ℝ] Eᵤ))
      (closedBall 0 ρ) (δ * ‖(Kf : V →L[ℝ] Eᵤ)‖₊) := fun v hv w hw ↦ by
    have hl := lipschitzOnWith_iff_norm_sub_le.1 hlip (hKR hv) (hKR hw)
    rw [add_sub_add_left_eq_sub, ← map_sub] at hl
    calc _ = ‖h (u₀ + Kf v) - h (u₀ + Kf w)‖ := by simp [g, map_sub]
      _ ≤ δ * (‖(Kf : V →L[ℝ] Eᵤ)‖ * ‖v - w‖) :=
          hl.trans (by gcongr; exact (Kf : V →L[ℝ] Eᵤ).le_opNorm _)
      _ = _ := by push_cast; ring
  have hDK : D ∘L (ContinuousLinearMap.inr ℝ Eₛ Eᵤ ∘L (Kf : V →L[ℝ] Eᵤ)) = V.subtypeL :=
    ContinuousLinearMap.ext fun v ↦ by simp [hKD]
  have hn : ‖ContinuousLinearMap.inr ℝ Eₛ Eᵤ ∘L (Kf : V →L[ℝ] Eᵤ)‖₊ ≤ ‖(Kf : V →L[ℝ] Eᵤ)‖₊ :=
    (ContinuousLinearMap.opNNNorm_comp_le _ _).trans
      (mul_le_of_le_one_left' (ContinuousLinearMap.norm_inr_le_one ℝ Eₛ Eᵤ))
  have hcomp := hΨ.comp hg hgr
  rw [hDK, ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith] at hcomp
  refine ⟨hgr, lipschitzOnWith_iff_norm_sub_le.2 fun v hv w hw ↦ ?_⟩
  have h := lipschitzOnWith_iff_norm_sub_le.1 (hcomp.weaken (K' := c * (‖(Kf : V →L[ℝ] Eᵤ)‖₊ +
    δ * ‖(Kf : V →L[ℝ] Eᵤ)‖₊) + ‖D‖₊ * (δ * ‖(Kf : V →L[ℝ] Eᵤ)‖₊)) (by gcongr)) hv hw
  convert h using 2
  simp only [g, Pi.sub_apply, Function.comp_apply, Submodule.subtypeL_apply]
  abel

/-- **Slicing the images of Lipschitz graphs near the unstable factor.** Let
`Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'` be strictly differentiable at `(0, u₀)`, with derivative `D`, and
`Ψ (0, u₀) = (s₀, 0)`. Suppose that `u ↦ D (0, u)` is injective and that its range `V` and the
stable factor `Eₛ' × {0}` span `Eₛ' × Eᵤ'`; let `W = {x | (x, 0) ∈ V}` and `C` be a complement of
`W` in `Eₛ'`. Let `h p : Eᵤ → Eₛ`, for `p ∈ A`, be continuous in `p` at each point of the closed
ball of radius `R` around `u₀`, and, for every `δ > 0`, `δ`-Lipschitz with sup norm at most `δ`
on that ball for all `p ∈ A` near `p₀`. Then there is a linear map `σ : Eᵤ' →L[ℝ] Eₛ'`, with
values in `C` and graph `{(σ z, z)}` in `V` (so that this graph is `V ∩ (C × Eᵤ')`), such that
for every `L > ‖σ‖` there are radii `ρ`, `δ > 0` with `ρ ≤ R`, a neighbourhood `U` of `p₀` and maps
`γ p s : Eᵤ' → Eₛ'`, for `s ∈ W`, such that for `p ∈ U ∩ A` and `‖s‖ ≤ δ`:
* `γ p s` is `L`-Lipschitz on the closed ball of radius `δ` of `Eᵤ'`;
* its graph `{(γ p s z, z)}` over that ball lies in the image under `Ψ` of the graph
  `{(h p u, u)}` over the closed ball of radius `ρ` around `u₀`, and in the affine subspace
  `s₀ + s + C × Eᵤ'`;
* conversely, every point `Ψ (h p u, u)`, `‖u - u₀‖ ≤ ρ`, that lies in `s₀ + s + C × Eᵤ'`, with
  second component in the ball of radius `δ`, is on that graph;
* `γ p s z` is continuous in `(p, s, z)` on `U ∩ A` times these balls;
* if `p₀ ∈ A`, the graphs of the `γ p₀ s` lie in the image under `Ψ` of the unstable factor over
  the ball of radius `ρ` around `u₀`;
* if `p₀ ∈ A`, `s ↦ γ p₀ s 0` is a homeomorphism from the ball of radius `δ` of `W` onto the set
  of `x ∈ Eₛ'` such that `(x, 0)` lies in the image under `Ψ` of the unstable factor over the
  ball of radius `ρ` around `u₀` and the component of `x - s₀` in `W` along `C` has norm at
  most `δ`; its inverse is that component.

So a point `Ψ (h p u, u)`, `‖u - u₀‖ ≤ ρ`, with second component in the ball of radius `δ`, whose
first component minus `s₀` has a component `s` in `W` along `C` with `‖s‖ ≤ δ`, lies on the graph
of `γ p s`, and on the graph of no other `γ p s'`. -/
theorem exists_lipschitzOnWith_slice_image_graph {Ψ : Eₛ × Eᵤ → Eₛ' × Eᵤ'}
    {D : Eₛ × Eᵤ →L[ℝ] Eₛ' × Eᵤ'} {u₀ : Eᵤ} {s₀ : Eₛ'} (hΨ : HasStrictFDerivAt Ψ D (0, u₀))
    (hΨ₀ : Ψ (0, u₀) = (s₀, 0)) (hD : Injective (D ∘L ContinuousLinearMap.inr ℝ Eₛ Eᵤ))
    {V : Submodule ℝ (Eₛ' × Eᵤ')}
    (hDV : (LinearMap.range (LinearMap.inr ℝ Eₛ Eᵤ)).map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ' × Eᵤ') = V)
    (hV : V ⊔ LinearMap.range (LinearMap.inl ℝ Eₛ' Eᵤ') = ⊤) {C : Submodule ℝ Eₛ'}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) C)
    {R : ℝ} (hR : 0 < R) {P : Type*} [TopologicalSpace P] {A : Set P} {p₀ : P}
    {h : P → Eᵤ → Eₛ} (hhc : ∀ u ∈ closedBall u₀ R, ContinuousOn (fun p ↦ h p u) A)
    (hh : EventuallyFlatOn (𝓝[A] p₀) (univ : Set Unit) (fun p _ ↦ h p) (closedBall u₀ R)) :
    ∃ σ : Eᵤ' →L[ℝ] Eₛ', (∀ z, σ z ∈ C ∧ (σ z, z) ∈ V) ∧
    ∀ L > ‖σ‖₊, ∃ ρ > (0 : ℝ), ρ ≤ R ∧ ∃ δ > (0 : ℝ), ∃ U ∈ 𝓝 p₀,
      ∃ γ : P → V.comap (LinearMap.inl ℝ Eₛ' Eᵤ') → Eᵤ' → Eₛ',
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        LipschitzOnWith L (γ p s) (closedBall 0 δ)) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ z ∈ closedBall (0 : Eᵤ') δ,
        (γ p s z, z) ∈ Ψ '' ((fun u ↦ (h p u, u)) '' closedBall u₀ ρ) ∧ γ p s z - s₀ - s ∈ C) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ u ∈ closedBall u₀ ρ,
        (Ψ (h p u, u)).1 - s₀ - s ∈ C → (Ψ (h p u, u)).2 ∈ closedBall 0 δ →
        γ p s (Ψ (h p u, u)).2 = (Ψ (h p u, u)).1) ∧
      ContinuousOn (fun q : P × V.comap (LinearMap.inl ℝ Eₛ' Eᵤ') × Eᵤ' ↦ γ q.1 q.2.1 q.2.2)
        ((U ∩ A) ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) ∧
      (p₀ ∈ A → ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ,
        ∀ z ∈ closedBall (0 : Eᵤ') δ,
        (γ p₀ s z, z) ∈ Ψ '' ((fun u ↦ ((0 : Eₛ), u)) '' closedBall u₀ ρ)) ∧
      (p₀ ∈ A → ∃ Φ : closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) δ ≃ₜ
          {x : Eₛ' | (x, 0) ∈ Ψ '' ((fun u ↦ ((0 : Eₛ), u)) '' closedBall u₀ ρ) ∧
            ‖Submodule.projectionOnto _ C hC (x - s₀)‖ ≤ δ},
        ∀ s, (Φ s : Eₛ') = γ p₀ s 0) := by
  obtain ⟨σ, hσ, H⟩ := exists_lipschitzOnWith_slice hV hC
  refine ⟨σ, hσ, fun L hL ↦ ?_⟩
  obtain ⟨ε, hε, δ₁, hδ₁, H⟩ := H L hL
  -- The inverse `Kf` of `u ↦ D (0, u)` on `V`, of norm `K`, whose inverse has norm `K'`.
  have hr : LinearMap.range ((D ∘L ContinuousLinearMap.inr ℝ Eₛ Eᵤ : Eᵤ →L[ℝ] Eₛ' × Eᵤ') :
      Eᵤ →ₗ[ℝ] Eₛ' × Eᵤ') = V := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, ContinuousLinearMap.coe_inr]
    exact hDV
  set Kf : V ≃L[ℝ] Eᵤ :=
    ((LinearEquiv.ofInjective _ hD).trans (LinearEquiv.ofEq _ _ hr)).symm.toContinuousLinearEquiv
  have hKs : ∀ u, (Kf.symm u : Eₛ' × Eᵤ') = D (0, u) := fun u ↦ by
    rw [LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
    simp
  have hKD : ∀ v : V, D (0, Kf v) = v := fun v ↦ by rw [← hKs, Kf.symm_apply_apply]
  set K : ℝ≥0 := ‖(Kf : V →L[ℝ] Eᵤ)‖₊
  set K' : ℝ≥0 := ‖(Kf.symm : Eᵤ →L[ℝ] V)‖₊
  -- `Ψ` approximates `D` within `c` on a closed ball of radius `r` around `x₀`.
  set c : ℝ≥0 := ε / (4 * (K + 1))
  have hc : 0 < c := by positivity
  have hcK : (c : ℝ) * (2 * K) ≤ ε / 2 := by
    simp only [c, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
      NNReal.coe_one]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [ε.coe_nonneg, K.coe_nonneg]
  obtain ⟨t, ht, hΨt⟩ := hΨ.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 ht
  have hΨr := hΨt.mono_set hrs
  -- The radius `ρV` of the ball of `V` on which the slicing is read, the final radius `ρ` of
  -- the ball of `Eᵤ`, and a smaller radius `ρ₁` of `V` whose image under `Kf` lies in it.
  set ρV := min r R / (K + 1)
  set ρ := ρV / (K' + 1)
  set ρ₁ := ρ / (K + 1)
  have hρV : 0 < ρV := by positivity
  have hρ : 0 < ρ := by positivity
  have hρ₁ : 0 < ρ₁ := by positivity
  have hKρV : K * ρV ≤ min r R := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [le_min hr.le hR.le, K.coe_nonneg]
  have hK'ρ : K' * ρ ≤ ρV := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [K'.coe_nonneg]
  have hKρ₁ : K * ρ₁ ≤ ρ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [K.coe_nonneg]
  have hρ₁V : ρ₁ ≤ ρV :=
    (div_le_self hρ.le (by simp)).trans (div_le_self hρV.le (by simp))
  -- The bound `δ` on the Lipschitz constant and the sup norm of the maps `h p`.
  obtain ⟨δ, hδ1, hδr, hδK, hδ0, hδ⟩ : ∃ δ : ℝ, δ ≤ 1 ∧ δ ≤ r ∧ ‖D‖ * (δ * K) ≤ ε / 2 ∧
      (‖D‖ + c) * δ ≤ ε * ρ₁ ∧ 0 < δ := by
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := gt_mem_nhds one_pos
    have h₂ : ∀ᶠ δ : ℝ in 𝓝 0, δ < r := gt_mem_nhds hr
    have h₃ : ∀ᶠ δ : ℝ in 𝓝 0, ‖D‖ * (δ * K) < ε / 2 :=
      (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds (by simp [hε]))
    have h₄ : ∀ᶠ δ : ℝ in 𝓝 0, (‖D‖ + c) * δ < ε * ρ₁ :=
      (Continuous.tendsto (by fun_prop) 0).eventually
        (gt_mem_nhds (by simp only [mul_zero]; positivity))
    obtain ⟨δ, h, hδ⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0)
      (h₁.and (h₂.and (h₃.and h₄)))).and self_mem_nhdsWithin).exists
    exact ⟨δ, h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le, hδ⟩
  lift δ to ℝ≥0 using hδ.le
  -- `u₀ + Kf` maps the ball of radius `a` of `V` into the ball of radius `K * a` around `u₀`.
  have hKb : ∀ {a b : ℝ}, K * a ≤ b →
      MapsTo (fun v ↦ u₀ + Kf v) (closedBall 0 a) (closedBall u₀ b) := fun hab v hv ↦ by
    have := (Kf : V →L[ℝ] Eᵤ).lipschitzWith.mapsTo_closedBall 0 _ hv
    rw [map_zero, mem_closedBall_zero_iff, ContinuousLinearEquiv.coe_coe] at this
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact this.trans hab
  obtain ⟨U, hU, hUA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventuallyFlatOn_univ_unit_iff.1 hh δ (by exact_mod_cast hδ))
  -- The graph of `h p`, read on `V`, and its image `f p` under `Ψ`, translated.
  set g : P → V → Eₛ × Eᵤ := fun p v ↦ (h p (u₀ + Kf v), u₀ + Kf v)
  set f : P → V → Eₛ' × Eᵤ' := fun p v ↦ Ψ (g p v) - Ψ (0, u₀)
  have hfg : ∀ p ∈ U ∩ A, MapsTo (g p) (closedBall 0 ρV) (closedBall ((0 : Eₛ), u₀) r) ∧
      LipschitzOnWith ε (fun v ↦ f p v - v) (closedBall 0 ρV) := fun p hp ↦ by
    obtain ⟨h₁, h₂⟩ := mapsTo_and_lipschitzOnWith_image_graph_sub hΨr Kf hKD (hUA hp).1
      (hUA hp).2 hδr (hKb (hKρV.trans (min_le_left _ _))) (hKb (hKρV.trans (min_le_right _ _)))
    refine ⟨h₁, h₂.weaken ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← coe_nnNorm (Kf : V →L[ℝ] Eᵤ)]
    have : (c : ℝ) * (K + δ * K) ≤ c * (2 * K) := by gcongr; nlinarith [K.coe_nonneg]
    linarith
  -- `f p 0` is small: `‖Ψ (h p u₀, u₀) - Ψ (0, u₀)‖ ≤ (‖D‖ + c) δ`.
  have hf0 : ∀ p ∈ U ∩ A, ‖f p 0‖ ≤ ε * ρ₁ := fun p hp ↦ by
    have hyn : ‖g p 0 - (0, u₀)‖ ≤ δ := by
      simpa [g, norm_prod_le_iff] using (hUA hp).2 _ (mem_closedBall_self hR.le)
    have h := hΨr.lipschitzWith.dist_le_mul ⟨g p 0, mem_closedBall_iff_norm.2 (hyn.trans hδr)⟩
      ⟨_, mem_closedBall_self hr.le⟩
    simp only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm, NNReal.coe_add, coe_nnNorm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hyn (by positivity)).trans hδ0)
  have hfc : ∀ v ∈ closedBall (0 : V) ρV, ContinuousOn (fun p ↦ f p v) (U ∩ A) := fun v hv ↦
    (hΨr.continuousOn.comp (((hhc _ (hKb (hKρV.trans (min_le_right _ _)) hv)).mono
      inter_subset_right).prodMk continuousOn_const) fun p hp ↦ (hfg p hp).1 hv).sub
      continuousOn_const
  -- The slices of the ball of radius `ρ₁`, which cover the image of the ball of radius `ρV`.
  obtain ⟨γ, hγL, hγ, hγu, hγc⟩ := H ρ₁ hρ₁ ρV hρ₁V (A := U ∩ A) (f := f)
    (fun p hp ↦ (hfg p hp).2) hf0 hfc
  -- Translate the slices back by `s₀`.
  have hΨg : ∀ p v, Ψ (g p v) = f p v + (s₀, 0) := fun p v ↦ by simp [f, hΨ₀]
  have hgraph : ∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) (ρ₁ * δ₁),
      ∀ z ∈ closedBall (0 : Eᵤ') (ρ₁ * δ₁),
      (s₀ + γ p s z, z) ∈ Ψ '' ((fun u ↦ (h p u, u)) '' closedBall u₀ ρ) ∧
        s₀ + γ p s z - s₀ - s ∈ C := fun p hp s hs z hz ↦ by
    obtain ⟨⟨v, hv, hfv⟩, hC'⟩ := hγ p hp s hs z hz
    refine ⟨⟨g p v, ⟨u₀ + Kf v, ?_, rfl⟩, ?_⟩, by simpa using hC'⟩
    · exact hKb hKρ₁ hv
    · rw [hΨg, hfv]
      ext <;> simp [add_comm]
  have hρR : ρ ≤ R := (div_le_self hρV.le (by simp)).trans
    ((div_le_self (by positivity) (by simp)).trans (min_le_right _ _))
  -- At `p₀` the maps `h p₀` vanish on the ball of radius `R`.
  have hh0 : p₀ ∈ A → ∀ u ∈ closedBall u₀ R, h p₀ u = 0 := fun hp₀ _ hu ↦
    hh.apply_eq_zero (pure_le_nhdsWithin hp₀) (mem_univ ()) hu
  have hγu' : ∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) (ρ₁ * δ₁),
      ∀ u ∈ closedBall u₀ ρ, (Ψ (h p u, u)).1 - s₀ - s ∈ C →
        (Ψ (h p u, u)).2 ∈ closedBall 0 (ρ₁ * δ₁) →
        s₀ + γ p s (Ψ (h p u, u)).2 = (Ψ (h p u, u)).1 := fun p hp s hs u hu h1 h2 ↦ by
    -- The point `v` of `V` that reads `u`.
    set v : V := Kf.symm (u - u₀)
    have hgv : g p v = (h p u, u) := by simp [g, v]
    have hv : v ∈ closedBall (0 : V) ρV := by
      have := (Kf.symm : Eᵤ →L[ℝ] V).lipschitzWith.mapsTo_closedBall 0 ρ
        (show u - u₀ ∈ closedBall 0 ρ by rwa [mem_closedBall_zero_iff, ← dist_eq_norm])
      rw [map_zero, ContinuousLinearEquiv.coe_coe] at this
      exact closedBall_subset_closedBall hK'ρ this
    have hfv : f p v = Ψ (h p u, u) - (s₀, 0) := by simp [f, hgv, hΨ₀]
    have := hγu p hp s hs v hv (by simpa [hfv, sub_sub] using h1) (by simpa [hfv] using h2)
    simp only [hfv, Prod.fst_sub, Prod.snd_sub, sub_zero] at this
    simp [this]
  have hγ₀ : p₀ ∈ A → ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) (ρ₁ * δ₁),
      ∀ z ∈ closedBall (0 : Eᵤ') (ρ₁ * δ₁),
      (s₀ + γ p₀ s z, z) ∈ Ψ '' ((fun u ↦ ((0 : Eₛ), u)) '' closedBall u₀ ρ) :=
    fun hp₀ s hs z hz ↦ by
      obtain ⟨⟨_, ⟨u, hu, rfl⟩, hΨu⟩, -⟩ := hgraph p₀ ⟨mem_of_mem_nhds hU, hp₀⟩ s hs z hz
      exact ⟨_, ⟨u, hu, by simp [hh0 hp₀ u (closedBall_subset_closedBall hρR hu)]⟩, hΨu⟩
  refine ⟨ρ, hρ, hρR, ρ₁ * δ₁, by positivity, U, hU, fun p s z ↦ s₀ + γ p s z,
    fun p hp s hs ↦ ?_, hgraph, hγu', continuousOn_const.add hγc, hγ₀, fun hp₀ ↦ ?_⟩
  · exact lipschitzOnWith_iff_norm_sub_le.2 fun x hx y hy ↦ by
      simpa only [add_sub_add_left_eq_sub] using
        lipschitzOnWith_iff_norm_sub_le.1 (hγL p hp s hs) hx hy
  -- At `p₀`, the disc of index `s` meets the stable factor at a point whose component in `W`
  -- along `C` is `s`, and every point of the image of the unstable factor on the stable factor,
  -- with that component in the ball, is of this form.
  set pr := Submodule.projectionOnto _ C hC
  have hp₀U : p₀ ∈ U ∩ A := ⟨mem_of_mem_nhds hU, hp₀⟩
  have h0 : (0 : Eᵤ') ∈ closedBall 0 (ρ₁ * δ₁) := mem_closedBall_self (by positivity)
  have hpr : ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ Eₛ' Eᵤ')) (ρ₁ * δ₁),
      pr (s₀ + γ p₀ s 0 - s₀) = s := fun s hs ↦
    (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).2 (hgraph p₀ hp₀U s hs 0 h0).2
  have hright : ∀ x : Eₛ', (x, 0) ∈ Ψ '' ((fun u ↦ ((0 : Eₛ), u)) '' closedBall u₀ ρ) →
      ‖pr (x - s₀)‖ ≤ ρ₁ * δ₁ → s₀ + γ p₀ (pr (x - s₀)) 0 = x := by
    rintro x ⟨_, ⟨u, hu, rfl⟩, hΨu⟩ hxδ
    have hsC : x - s₀ - pr (x - s₀) ∈ C :=
      (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).1 rfl
    have := hγu' p₀ hp₀U _ (mem_closedBall_zero_iff.2 hxδ) u hu
    simp only [hh0 hp₀ u (closedBall_subset_closedBall hρR hu), hΨu] at this
    exact this hsC h0
  refine ⟨{
    toFun := fun s ↦ ⟨s₀ + γ p₀ s 0, hγ₀ hp₀ s s.property 0 h0, by
      rw [hpr s s.property]; exact mem_closedBall_zero_iff.1 s.property⟩
    invFun := fun x ↦ ⟨pr (x - s₀), mem_closedBall_zero_iff.2 x.property.2⟩
    left_inv := fun s ↦ Subtype.ext (hpr s s.property)
    right_inv := fun x ↦ Subtype.ext (hright x x.property.1 x.property.2)
    continuous_toFun := (continuous_const.add (hγc.comp_continuous
      (continuous_const.prodMk (continuous_subtypeVal.prodMk continuous_const))
      fun s ↦ ⟨hp₀U, s.property, h0⟩)).subtype_mk _
    continuous_invFun := (pr.continuous_of_finiteDimensional.comp
      (continuous_subtypeVal.sub continuous_const)).subtype_mk _ }, fun s ↦ rfl⟩

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.FiberZeroSet
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Hypersurface

/-!
# Connected fibre closures of perturbed pencils

On a closed connected manifold `M` of real dimension `2 (n + 2)`, with a nondegenerate two-form
`σ` and a circle connection `α` of curvature `-2π σ`, let `s₀` be a sequence of pairs of
sections of `PowerBundle P k` whose components are asymptotically holomorphic and uniformly
transverse. This file shows that the pencils obtained from small changes of `s₀ k`, as
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap` produces them,
have path connected fibre closures over `[0 : 1]` and `[1 : 0]`, for `k` large.

* `SymplecticGeometry.RescaledUnitaryCharts.exists_isPathConnected_fiberClosure_pencilMap`: by
  `SymplecticGeometry.fiberClosure_pencilMap_mk_eq` the fibre closures over `[0 : 1]` and
  `[1 : 0]` are the zero sets of the two components of the changed pair, and
  `SymplecticGeometry.IsUniformlyTransverse.exists_isPathConnected_zeroSet_of_jetNorm_sub_le`
  applies to each component, with `N y = ‖s₀ k y‖`. The hypotheses are in the form of the
  conclusion of `exists_isLefschetzPencil_pencilMap`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open Bundle Module TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace RescaledUnitaryCharts

omit [∀ x, Nonempty (P x)] in
/-- **Path connected fibre closures over `[0 : 1]` and `[1 : 0]`.** Let `M` be closed and
connected, of real dimension `2 (n + 2)`, with a nondegenerate two-form `σ`, the metric
`g(v, w) = σ(v, J w)` and a circle connection `α` of curvature `-2π σ`, and let `s₀` be a
sequence of pairs of sections of `PowerBundle P k` whose components are asymptotically
holomorphic and uniformly transverse with constant `η > 0`. There is `lam₀ > 0` such that, for
`k` large, for every pair `s` of sections that vanishes exactly on a finite set `B`, whose
components have readings smooth at the centres of the charts, and whose change `s - s₀ k` has, in
each component, `1`-jet norm at most `lam₀` everywhere and `2`-jet norm at most `lam₀` wherever
`η / 4 ≤ ‖s₀ k y‖`, the closures of the fibres of the pencil map of `s` over `[0 : 1]` and
`[1 : 0]` are path connected. -/
theorem exists_isPathConnected_fiberClosure_pencilMap {n : ℕ} (hn : finrank ℝ E = 2 * (n + 2))
    (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hσ : σ.IsNondegenerate) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * Real.pi) • σ) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (ht₁ : IsUniformlyTransverse J α η fun k y ↦ (s₀ k y).1)
    (ht₂ : IsUniformlyTransverse J α η fun k y ↦ (s₀ k y).2) :
    ∃ lam₀ > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (s : Π y, PowerBundle P k y × PowerBundle P k y) (B : Finset M),
        (B : Set M) = {y | s y = 0} →
        (∀ y, ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).1) 0 ∧
          ContDiffAt ℝ ∞ (D.reading k y fun y ↦ (s y).2) 0) →
        (∀ y, D.jetNorm k 1 (fun y ↦ (s y).1 - (s₀ k y).1) y ≤ lam₀ ∧
          D.jetNorm k 1 (fun y ↦ (s y).2 - (s₀ k y).2) y ≤ lam₀) →
        (∀ y, η / 4 ≤ ‖s₀ k y‖ →
          D.jetNorm k 2 (fun y ↦ (s y).1 - (s₀ k y).1) y ≤ lam₀ ∧
          D.jetNorm k 2 (fun y ↦ (s y).2 - (s₀ k y).2) y ≤ lam₀) →
        IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
        IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    ht₁.exists_isPathConnected_zeroSet_of_jetNorm_sub_le hn D hg hσ hα hασ hρ₀ hη hs₁
  obtain ⟨lam₂, hlam₂, h₂⟩ :=
    ht₂.exists_isPathConnected_zeroSet_of_jetNorm_sub_le hn D hg hσ hα hασ hρ₀ hη hs₂
  refine ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, (h₁.and h₂).mono
    fun k ⟨hk₁, hk₂⟩ s B hB hsr hj₁ hj₂ ↦ ?_⟩
  rw [fiberClosure_pencilMap_mk_eq hB, fiberClosure_pencilMap_mk_eq hB]
  simp only [one_smul, zero_smul, sub_zero, zero_sub, neg_eq_zero]
  exact ⟨hk₁ (fun y ↦ (s y).1) (fun y ↦ ‖s₀ k y‖) (fun y ↦ norm_fst_le _)
      (fun y ↦ (hsr y).1) (fun y ↦ (hj₁ y).1.trans (min_le_left _ _))
      (fun y hy ↦ ((hj₂ y hy).1).trans (min_le_left _ _)),
    hk₂ (fun y ↦ (s y).2) (fun y ↦ ‖s₀ k y‖) (fun y ↦ norm_snd_le _)
      (fun y ↦ (hsr y).2) (fun y ↦ (hj₁ y).2.trans (min_le_right _ _))
      (fun y hy ↦ ((hj₂ y hy).2).trans (min_le_right _ _))⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end

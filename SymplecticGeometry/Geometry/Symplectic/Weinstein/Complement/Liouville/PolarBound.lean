/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# A linear bound on a section along the tube in polar coordinates

Let `Ψ` be a partial diffeomorphism from the disc bundle `PowerBundle.discBundleOpens Q k` over a
compact base to a manifold `M`, and `s` a smooth section of a vector bundle `V → M`, with a
continuous fibre norm, that vanishes on the image of the zero section under `Ψ`. Along the polar
map `g = PowerBundle.tubePolarMap Ψ hs h0`, defined on `PowerBundle.polarQuotientOpens Ψ hs h0`,
the section `s ∘ g` is the radius `r` times the Hadamard quotient `ŝ`, which is continuous. If
the closed band `|r| ≤ r₃` lies in `polarQuotientOpens`, then it is compact there, so `‖ŝ‖` is
bounded on it by some `C ≥ 0`, and `‖s (g p)‖ ≤ C |r|` on that band.

## Main results

* `SymplecticGeometry.PowerBundle.isCompact_setOf_abs_le_polarQuotientOpens`: the closed band
  `|r| ≤ r₃`, when it lies in `polarQuotientOpens`, is compact there.
* `SymplecticGeometry.PowerBundle.exists_norm_apply_tubePolarMap_le`: the bound
  `‖s (g p)‖ ≤ C |r|` on that closed band.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, Lemma 7
  and the proof of Proposition 5.
-/

public section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real TopologicalSpace
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}
  {s : Π x, V x}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-- Over a compact base, if the closed band `|r| ≤ r₃` of `S × ℝ` lies in
`polarQuotientOpens Ψ hs h0`, then that band, seen as a subset of `polarQuotientOpens`, is
compact. -/
theorem isCompact_setOf_abs_le_polarQuotientOpens [CompactSpace B]
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {r₃ : ℝ}
    (hband : {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      |p.2| ≤ r₃} ⊆ polarQuotientOpens Ψ hs h0) :
    IsCompact {p : polarQuotientOpens Ψ hs h0 | |p.val.2| ≤ r₃} := by
  have hK : {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | |p.2| ≤ r₃} =
      univ ×ˢ Metric.closedBall 0 r₃ := by
    ext p
    simp
  have hK' : IsCompact {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | |p.2| ≤ r₃} := by
    rw [hK]
    exact isCompact_univ.prod (isCompact_closedBall 0 r₃)
  exact (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff fun p hp ↦
    ⟨⟨p, hband hp⟩, rfl⟩).2 hK'

/-- **A linear bound on `s` along the polar map.** Over a compact base, if the closed band
`|r| ≤ r₃` of `S × ℝ` lies in `polarQuotientOpens Ψ hs h0`, then there is `C ≥ 0` with
`‖s (g p)‖ ≤ C |r|` at every point `p = (φ, r)` of `polarQuotientOpens` with `|r| ≤ r₃`, for
`g = tubePolarMap Ψ hs h0`. -/
theorem exists_norm_apply_tubePolarMap_le [CompactSpace B] [ContinuousFiberNorm F V]
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {r₃ : ℝ}
    (hband : {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      |p.2| ≤ r₃} ⊆ polarQuotientOpens Ψ hs h0) :
    ∃ C, 0 ≤ C ∧ ∀ p : polarQuotientOpens Ψ hs h0, |p.val.2| ≤ r₃ →
      ‖s (tubePolarMap Ψ hs h0 p)‖ ≤ C * |p.val.2| := by
  set q := fun p : polarQuotientOpens Ψ hs h0 ↦
    hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
      (fun p ↦ s (Ψ (discBundlePolar Q k p))) p
  -- The norm of the Hadamard quotient is continuous on `polarQuotientOpens`.
  have hq : Continuous fun p ↦ ‖q p‖ :=
    (ContinuousFiberNorm.continuous_norm (F := F) (E := V)).comp
      (contMDiff_hadamardQuotient_tubePolarMap hs h0).continuous
  obtain ⟨C, hC⟩ :=
    (isCompact_setOf_abs_le_polarQuotientOpens hs h0 hband).bddAbove_image hq.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp ↦ ?_⟩
  calc ‖s (tubePolarMap Ψ hs h0 p)‖ = ‖p.val.2 • q p‖ :=
        congrArg Norm.norm (apply_tubePolarMap_eq_smul hs h0 p)
    _ ≤ max C 0 * |p.val.2| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC ⟨p, hp, rfl⟩).trans (le_max_left _ _))
        (abs_nonneg _)

end PowerBundle

end SymplecticGeometry

end

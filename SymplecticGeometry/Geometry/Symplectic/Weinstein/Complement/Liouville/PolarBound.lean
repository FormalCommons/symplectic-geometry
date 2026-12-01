/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarCircle
import SymplecticGeometry.Topology.VectorBundle.LowerBound
import SymplecticGeometry.Topology.VectorBundle.Prod

/-!
# Bounds along the tube in polar coordinates

Let `Ψ` be a partial diffeomorphism from the disc bundle `PowerBundle.discBundleOpens Q k` over a
compact base to a manifold `M`, and `s` a smooth section of a vector bundle `V → M`, with a
continuous fibre norm, that vanishes on the image of the zero section under `Ψ`. Along the polar
map `g = PowerBundle.tubePolarMap Ψ hs h0`, defined on `PowerBundle.polarQuotientOpens Ψ hs h0`,
the section `s ∘ g` is the radius `r` times the Hadamard quotient `ŝ`, which is continuous. If
the closed band `|r| ≤ r₃` lies in `polarQuotientOpens`, then it is compact there, so `‖ŝ‖` is
bounded on it by some `C ≥ 0`, and `‖s (g p)‖ ≤ C |r|` on that band.

The same band controls covectors at `g p`. Let `q` be the Hadamard quotient of the circle
derivative `p ↦ dg_p (ξ φ, 0)`, for the fundamental vector field `ξ` of `circleLieGenerator` on
the frames. When `Ψ` is symplectic for the model form of a nondegenerate `τ`, the maps
`L p : (v, t) ↦ dg_p v + t • q p` are onto at every point of the band, slice included, and
continuous as a map of total spaces; the band being compact, the duals of the `L p` are bounded
uniformly (`IsCompact.exists_norm_le_mul_norm_comp_bundle`). Off the slice
`q p = r⁻¹ • dg_p (ξ φ, 0)`, so a covector `ℓ` at `g p` has `‖ℓ‖` at most a constant times
`‖ℓ ∘ dg_p‖ + |r|⁻¹ * |ℓ (dg_p (ξ φ, 0))|`, for continuous Riemannian metrics on `S × ℝ` and
on `M`.

## Main results

* `SymplecticGeometry.PowerBundle.isCompact_setOf_abs_le_polarQuotientOpens`: the closed band
  `|r| ≤ r₃`, when it lies in `polarQuotientOpens`, is compact there.
* `SymplecticGeometry.PowerBundle.exists_norm_apply_tubePolarMap_le`: the bound
  `‖s (g p)‖ ≤ C |r|` on that closed band.
* `SymplecticGeometry.PowerBundle.exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar`:
  the bound on a covector at `g p` by its reading in polar coordinates, on that closed band off
  the slice.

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

/-- **Covectors at the polar map are bounded by their reading in polar coordinates.** Let
`g p = Ψ (discBundlePolar Q k p)` on `S × ℝ`, under the hypotheses of
`surjective_mfderiv_tubePolarMap`, over a compact base, with continuous Riemannian metrics on the
tangent bundles of `S × ℝ` and of `M`. If the closed band `|r| ≤ r₃` lies in
`polarQuotientOpens Ψ hs h0`, then there is `C > 0` such that at every `p = (φ, r)` with
`0 < |r| ≤ r₃`, every linear form `ℓ` on the tangent space of `M` at `g p` satisfies
`‖ℓ‖ ≤ C * (‖ℓ ∘ dg_p‖ + |r|⁻¹ * |ℓ (dg_p (ξ φ, 0))|)`, for the fundamental vector field `ξ` of
`circleLieGenerator` on the frames. -/
theorem exists_norm_le_mul_norm_comp_mfderiv_comp_discBundlePolar [CompactSpace B]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [RiemannianBundle fun p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p]
    [IsContinuousRiemannianBundle ((EB × EuclideanSpace ℝ (Fin 1)) × ℝ)
      fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p]
    [RiemannianBundle fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1} (hk : k ≠ 0)
    (hαQ : IsCircleConnectionForm αQ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ) (hτ : SmoothTwoForm.IsNondegenerate τ)
    {σ : SmoothTwoForm I M}
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {r₃ : ℝ}
    (hband : {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      |p.2| ≤ r₃} ⊆ polarQuotientOpens Ψ hs h0) :
    ∃ C > 0, ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
      |p.2| ≤ r₃ → p.2 ≠ 0 → ∀ ℓ : StrongDual ℝ (TangentSpace I (Ψ (discBundlePolar Q k p))),
        ‖ℓ‖ ≤ C * (‖ℓ.comp (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
            (fun p ↦ Ψ (discBundlePolar Q k p)) p)‖ +
          |p.2|⁻¹ * |ℓ (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
            (fun p ↦ Ψ (discBundlePolar Q k p)) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))|) := by
  have hmem {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ} :
      p ∈ univ ×ˢ Metric.closedBall 0 r₃ ↔ |p.2| ≤ r₃ := by
    simp
  have hKW : univ ×ˢ Metric.closedBall 0 r₃ ⊆
      {p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source := fun p hp ↦
    ⟨(mem_polarQuotientOpens.1 (hband (hmem.1 hp))).1,
      (mem_polarQuotientOpens.1 (hband (hmem.1 hp))).2.1⟩
  -- The bound on the duals of `(v, t) ↦ dg_p v + t • q p`, onto at every point of the band.
  obtain ⟨C, hC, hCK⟩ := (isCompact_univ.prod
    (isCompact_closedBall (0 : ℝ) r₃)).exists_norm_le_mul_norm_comp_bundle
      (L := fun p ↦ (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
        (fun p ↦ Ψ (discBundlePolar Q k p)) p).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
            (fun p ↦ Ψ (discBundlePolar Q k p))
            (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
              (fun p ↦ Ψ (discBundlePolar Q k p)) p
              (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) p)))
      (continuousOn_totalSpaceMk_mfderiv_coprod_toSpanSingleton_hadamardQuotient.mono
        (preimage_mono hKW))
      (fun p hp ↦ surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient hk hαQ hcurv hτ hΨ
        hs h0 ⟨p, hband (hmem.1 hp)⟩)
  refine ⟨C, hC, fun p hp hr ℓ ↦ (hCK p (hmem.2 hp) ℓ).trans ?_⟩
  gcongr
  -- Off the slice, the Hadamard quotient `q p` is `r⁻¹ • dg_p (ξ φ, 0)`.
  rw [← inv_smul_smul₀ hr (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I) _ _ p),
    smul_hadamardQuotient_mfderiv_rightFundamentalVectorField (hKW (hmem.2 hp)).2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  obtain ⟨w, t⟩ := v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, map_add, _root_.map_smul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  gcongr ?_ + ?_
  · rw [← ContinuousLinearMap.comp_apply]
    exact ((ℓ.comp _).le_opNorm w).trans (by gcongr; exact norm_fst_le (w, t))
  · rw [norm_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_comm |t|]
    gcongr
    exact norm_snd_le (w, t)

end PowerBundle

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Neighborhood.CodimTwo
import SymplecticGeometry.LinearAlgebra.BilinearMap.Alternating
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.Finrank

/-!
# The symplectic tube around a codimension-two symplectic submanifold

Let `f : B → M` be an embedding with symplectic tangent images for a symplectic form `σ`, whose
normal bundle is identified with the complex line bundle `L = PowerBundle Q k` of weight `k ≠ 0`
for a principal `Circle`-bundle `Q → B` with a connection form `α`, by smooth isomorphisms `N`
of the normal spaces of `f` with the fibres of `L`. Suppose that `τ = f^* σ` and
`k F_α = -(2π k) τ`, so that the model form `π^* τ + ω_A` of
`Geometry/Symplectic/Fibration/DiscBundle.lean` is symplectic on the disc bundle of area `1/k`,
and that `N` is oriented: the normal symplectic form of `f` is positive on `(N⁻¹ ℓ, N⁻¹ (i • ℓ))`
for every nonzero `ℓ`. This file builds the **tube**: a partial diffeomorphism `Φ` from the disc
bundle to `M` whose source is an open neighbourhood of the zero section, sending the zero section
to `f`, symplectic from the model form to `σ` on its source, and whose differential along the
zero section sends the symplectic representative of the normal vector given by
`(√(c b))⁻¹ • ℓ` to that of `N⁻¹ ℓ`, for a smooth positive function `c`.

In Giroux's Section A, `f` is the inclusion of a zero set `Z` of a section with dominant
holomorphic derivative, `Q` the pull-back of the prequantum bundle to `Z` and `N` the
isomorphism `SymplecticGeometry.normalSpaceEquivOfTransverseSection` followed by the
comparison of pull-backs; the orientation hypothesis is then
`SymplecticGeometry.symplecticNormalForm_zeroSet_pos_of_norm_dbar_lt`.

## Proof

The codimension-two symplectic neighbourhood theorem onto a model neighbourhood,
`HasSymplecticTangentImages.exists_partialDiffeomorph_of_finrank_eq_two`
(`Geometry/Symplectic/Neighborhood/CodimTwo.lean`), applies to `f` and the zero section
`PowerBundle.discBundleZeroSection` of the disc bundle, with the identity of `B` and the normal
isomorphisms `N` followed by the inverse of `PowerBundle.discBundleZeroSectionNormalEquiv`, for
the basis of the open neighbourhoods of the zero section. Both embeddings pull their forms back to
`τ` (`PowerBundle.mpullback_discBundleZeroSection_modelForm`). The isomorphisms are smooth by
`PowerBundle.contMDiff_discBundleZeroSectionNormalEquiv` and Tau Ceti's
`TauCeti.contMDiff_bundle_symm`. They preserve the normal orientations: both normal forms are
positive on the pair `(N⁻¹ ℓ, N⁻¹ (i • ℓ))` and its image
(`PowerBundle.symplecticNormalForm_discBundleZeroSection_symm_pos`), so they are positive on the
same pairs (`LinearMap.IsAlt.pos_of_pos_of_finrank_eq_two`). The tube is the inverse of the
partial diffeomorphism that theorem gives, as in
`SymplecticGeometry.BlowupModel.exists_symplectomorphism_blowupModel`, which this proof follows.

## Main results

* `SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle`: the tube.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 3.4.10.
-/

public section

noncomputable section

open Bundle Manifold Module TauCeti TopologicalSpace
open TauCeti.PrincipalBundle (IsConnectionForm)
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [∀ b, Nonempty (Q b)] {k : ℤ}
  {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  {σ : SmoothTwoForm I M} {τ : SmoothForm IB B ℝ 2}
  {N₀ : Type*} [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀]

/-- **The symplectic tube around a codimension-two symplectic submanifold.** Let `f : B → M` be a
smooth embedding with symplectic tangent images for a symplectic form `σ`, with `f^* σ = τ`, and
let `α` be a circle connection form on `Q` with `k F_α = -(2π k) τ`, for `k ≠ 0`. Let `N b` be
isomorphisms from the normal spaces of `f` (with model fibre `N₀`) onto the fibres of
`PowerBundle Q k`, smooth on total spaces, such that the normal symplectic form of `f` is positive
on `(N⁻¹ ℓ, N⁻¹ (i • ℓ))` for every nonzero `ℓ`. Then there are a smooth positive function `c`
on `B` and a partial diffeomorphism `Φ` from the disc bundle `discBundleOpens Q k` to `M`, whose
source is an open set containing the zero section, such that `Φ` sends the point `0_b` of the
zero section to `f b`, is a symplectic map from the restriction of the model form to `σ` on its
source, and its differential at `0_b` sends the symplectic representative of the normal vector
of the zero section corresponding to `(√(c b))⁻¹ • ℓ` (by `discBundleZeroSectionNormalEquiv`) to
the symplectic representative of `N⁻¹ ℓ`. -/
theorem exists_partialDiffeomorph_discBundle [Nonempty B] (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    (hσ : σ.IsSymplectic) (hτ : SmoothTwoForm.IsSymplectic τ)
    (hcurv : (k : ℝ) • hα.curvature = -(2 * Real.pi * k) • τ)
    {f : SmoothEmbedding IB I ∞ B M} (hf : hσ.isNondegenerate.HasSymplecticTangentImages IB f)
    (hfτ : SmoothForm.mpullback f f.contMDiff σ = τ)
    (hN₀ : finrank ℝ N₀ = finrank ℝ E - finrank ℝ EB)
    (N : ∀ b, f.isImmersion.NormalSpace b ENat.coe_top_ne_zero ≃L[ℝ] PowerBundle Q k b)
    (hN : letI := f.normalSpaceFiberBundle ENat.coe_top_ne_zero hN₀
      ContMDiff (IB.prod 𝓘(ℝ, N₀)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun p : TotalSpace N₀ (fun b ↦ f.isImmersion.NormalSpace b ENat.coe_top_ne_zero) ↦
          TotalSpace.mk' (PowerModel k) (E := PowerBundle Q k) p.proj (N p.proj p.snd)))
    (hNpos : ∀ b (ℓ : PowerBundle Q k b), ℓ ≠ 0 →
      0 < f.symplecticNormalForm hf b ENat.coe_top_ne_zero ((N b).symm ℓ)
        ((N b).symm (Complex.I • ℓ))) :
    ∃ c : B → ℝ, ContMDiff IB 𝓘(ℝ) ∞ c ∧ (∀ b, 0 < c b) ∧
      ∃ Φ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞,
        (∀ b, discBundleZeroSection IB Q k b ∈ Φ.source ∧
          Φ (discBundleZeroSection IB Q k b) = f b ∧
          ∀ ℓ : PowerBundle Q k b,
            mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Φ (discBundleZeroSection IB Q k b)
              ((discBundleZeroSection IB Q k).symplecticNormalRepresentative
                (hasSymplecticTangentImages_discBundleZeroSection hk hα hτ hcurv) b
                ENat.coe_top_ne_zero
                ((√(c b))⁻¹ • (discBundleZeroSectionNormalEquiv IB Q k b).symm ℓ)) =
              f.symplecticNormalRepresentative hf b ENat.coe_top_ne_zero ((N b).symm ℓ)) ∧
        SmoothTwoForm.IsSymplecticMapOn
          (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
            (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα))) σ Φ Φ.source := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := ENat.coe_top_ne_zero
  have h₁ := hasSymplecticTangentImages_discBundleZeroSection (IB := IB) (Q := Q) hk hα hτ hcurv
  have hσ₁ := isSymplectic_mpullback_subtypeVal_modelForm (Q := Q) hk hα hτ hcurv
  have hP₁ : finrank ℝ (PowerModel k) =
      finrank ℝ (EB × PowerModel k) - finrank ℝ EB := by
    rw [Module.finrank_prod, Nat.add_sub_cancel_left]
  have hfib (b : B) : finrank ℝ (PowerBundle Q k b) = 2 := by
    rw [finrank_real_eq_two_mul_finrank_complex, PowerBundle.finrank_eq_one, mul_one]
  have h2 : finrank ℝ N₀ = 2 := by
    obtain ⟨b⟩ := ‹Nonempty B›
    rw [← f.finrank_normalSpace_eq hn hN₀ b, (N b).toLinearEquiv.finrank_eq, hfib]
  -- The normal isomorphisms: `N` followed by the inverse of the identification of the normal
  -- spaces of the zero section with the fibres.
  let D := discBundleZeroSectionNormalEquiv IB Q k
  let Ψ (b : B) := (N b).trans (D b).symm
  have hΨ (b : B) (v) : Ψ b v = (D b).symm (N b v) := rfl
  have hΨN (b : B) (ℓ : PowerBundle Q k b) : Ψ b ((N b).symm ℓ) = (D b).symm ℓ := by
    rw [hΨ, ContinuousLinearEquiv.apply_symm_apply]
  have hΨs : letI := f.normalSpaceFiberBundle hn hN₀
      letI := (discBundleZeroSection IB Q k).normalSpaceFiberBundle hn hP₁
      ContMDiff (IB.prod 𝓘(ℝ, N₀)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun p : TotalSpace N₀ (fun b ↦ f.isImmersion.NormalSpace b hn) ↦
          (⟨(Diffeomorph.refl IB B ∞) p.proj, Ψ p.proj p.snd⟩ : TotalSpace (PowerModel k)
            (fun b ↦ (discBundleZeroSection IB Q k).isImmersion.NormalSpace b hn))) := by
    let := f.normalSpaceFiberBundle hn hN₀
    let := (discBundleZeroSection IB Q k).normalSpaceFiberBundle hn hP₁
    let := (discBundleZeroSection IB Q k).normalSpaceVectorBundle hn hP₁
    have hD := contMDiff_bundle_symm (fun b ↦ D b)
      (contMDiff_discBundleZeroSectionNormalEquiv IB Q k hP₁)
    exact hD.comp hN
  have hΨσ : ∀ b v w, 0 < f.symplecticNormalForm hf b hn v w →
      0 < (discBundleZeroSection IB Q k).symplecticNormalForm h₁ b hn (Ψ b v) (Ψ b w) := by
    intro b v w hvw
    have hfb := hfib b
    have : Nontrivial (PowerBundle Q k b) := Module.nontrivial_of_finrank_eq_succ hfb
    obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : PowerBundle Q k b)
    let Bf := ((discBundleZeroSection IB Q k).symplecticNormalForm h₁ b hn).toBilinForm.compl₁₂
      (Ψ b).toLinearMap (Ψ b).toLinearMap
    have hBf (u u' : f.isImmersion.NormalSpace b hn) :
        Bf u u' = (discBundleZeroSection IB Q k).symplecticNormalForm h₁ b hn (Ψ b u) (Ψ b u') := by
      simp only [Bf, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv]
    have hBalt : Bf.IsAlt := fun u ↦ by
      rw [hBf]
      exact ((discBundleZeroSection IB Q k).symplecticNormalForm h₁ b hn).self_eq_zero _
    have hpos : 0 < Bf ((N b).symm ℓ) ((N b).symm (Complex.I • ℓ)) := by
      rw [hBf, hΨN, hΨN]
      exact symplecticNormalForm_discBundleZeroSection_symm_pos hk hα hτ hcurv hℓ
    have := LinearMap.IsAlt.pos_of_pos_of_finrank_eq_two
      (by rw [f.finrank_normalSpace_eq hn hN₀ b, h2]) hBalt
      (f.symplecticNormalForm hf b hn).isAlt (hNpos b ℓ hℓ) hpos hvw
    rwa [hBf] at this
  obtain ⟨c, hcs, hc0, -, U, hU, Ψ', hΨ'U, hfΨ', hΨ'σ⟩ :=
    hf.exists_partialDiffeomorph_of_finrank_eq_two hσ hσ₁ h₁ (Diffeomorph.refl IB B ∞)
      (by
        rw [mpullback_discBundleZeroSection_modelForm, hfτ]
        exact SmoothForm.mpullback_eq_self_of_eq_id _ rfl _)
      hn hN₀ hP₁ h2 Ψ hΨs hΨσ (hasBasis_nhdsSet _) fun _ h ↦ h.1
  refine ⟨c, hcs, hc0, Ψ'.symm, fun b ↦ ?_, ?_⟩
  · obtain ⟨hsrc, hΨb, -, hdΨ⟩ := hfΨ' b
    have htgt : Ψ' (f b) ∈ Ψ'.target := Ψ'.map_source hsrc
    rw [Diffeomorph.coe_refl, id_eq] at hΨb
    refine ⟨hΨb ▸ htgt, ?_, fun ℓ ↦ ?_⟩
    · rw [← hΨb]
      exact Ψ'.left_inv hsrc
    have key := Ψ'.mfderiv_symm_apply_mfderiv_apply hn hsrc
      (f.symplecticNormalRepresentative hf b hn ((N b).symm ℓ))
    rw [hdΨ] at key
    erw [hΨN] at key
    revert key
    generalize Ψ' (f b) = y at hΨb
    subst hΨb
    exact id
  · exact Ψ'.isSymplecticMapOn_symm hΨ'σ hn

end PowerBundle

end SymplecticGeometry

end

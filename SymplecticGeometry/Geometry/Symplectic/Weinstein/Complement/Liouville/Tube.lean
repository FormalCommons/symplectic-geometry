/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Symplectic.Neighborhood.CodimTwo
import SymplecticGeometry.LinearAlgebra.BilinearMap.Alternating
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.Finrank
import SymplecticGeometry.Topology.VectorBundle.ZeroSet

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
bundle to `M` whose source, for compact `B`, is the part `{‖v‖ < r₀}` of the disc bundle for some
`r₀ > 0`, sending the zero section to `f`, symplectic from the model form to `σ` on its source,
and whose differential along the zero section sends the symplectic representative of the normal
vector given by `(√(c b))⁻¹ • ℓ` to that of `N⁻¹ ℓ`, for a smooth positive function `c`.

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
the basis of the neighbourhoods of the zero section by the sets `{‖v‖ < r}`, `r > 0`, that a
compact base gives (`PowerBundle.hasBasis_nhdsSet_range_discBundleZeroSection`, from Tau Ceti's
`IsCompact.exists_pos_forall_norm_le_subset_bundle`). Both embeddings pull their forms back to `τ`
(`PowerBundle.mpullback_discBundleZeroSection_modelForm`). The isomorphisms are smooth by
`PowerBundle.contMDiff_discBundleZeroSectionNormalEquiv` and Tau Ceti's
`TauCeti.contMDiff_bundle_symm`. They preserve the normal orientations: both normal forms are
positive on the pair `(N⁻¹ ℓ, N⁻¹ (i • ℓ))` and its image
(`PowerBundle.symplecticNormalForm_discBundleZeroSection_symm_pos`), so they are positive on the
same pairs (`LinearMap.IsAlt.pos_of_pos_of_finrank_eq_two`). The tube is the inverse of the
partial diffeomorphism that theorem gives, as in
`SymplecticGeometry.BlowupModel.exists_symplectomorphism_blowupModel`, which this proof follows.

## Main results

* `SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle`: the tube.
* `SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_pullback`: the tube when
  `Q = f *ᵖ P` is the pull-back of a circle bundle `P → M` whose connection form has curvature
  `-(2π) σ`, with the pulled-back connection form
  (`SymplecticGeometry.IsCircleConnectionForm.mpullback_pullbackLift`), and `N` is an
  isomorphism of the normal bundle of `f` with the pull-back of `PowerBundle P k`.
* `SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet`: the tube around
  the zero set of a section of `PowerBundle P k` with dominant holomorphic derivative, with `L`
  the isomorphism `SymplecticGeometry.normalSpaceEquivOfTransverseSection`.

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
on `(N⁻¹ ℓ, N⁻¹ (i • ℓ))` for every nonzero `ℓ`. If `B` is nonempty and compact, then there are a
smooth positive function `c` on `B` and a partial diffeomorphism `Φ` from the disc bundle
`discBundleOpens Q k` to `M`, whose source is the set of its points `v` with `‖v‖ < r₀`, for
some `r₀ > 0`, such that `Φ` sends the point `0_b` of the zero section to `f b`, is a
symplectic map from the restriction of the model form to `σ` on its source, and its differential
at `0_b` sends the symplectic representative of the normal vector of the zero section
corresponding to `(√(c b))⁻¹ • ℓ` (by `discBundleZeroSectionNormalEquiv`) to the symplectic
representative of `N⁻¹ ℓ`. -/
theorem exists_partialDiffeomorph_discBundle [Nonempty B] [CompactSpace B] (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α)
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
        (∃ r₀ > 0, Φ.source = {x : discBundleOpens Q k |
          ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r₀}) ∧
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
  obtain ⟨c, hcs, hc0, -, r₀, hr₀, Ψ', hΨ't, hfΨ', hΨ'σ⟩ :=
    hf.exists_partialDiffeomorph_of_finrank_eq_two hσ hσ₁ h₁ (Diffeomorph.refl IB B ∞)
      (by
        rw [mpullback_discBundleZeroSection_modelForm, hfτ]
        exact SmoothForm.mpullback_eq_self_of_eq_id _ rfl _)
      hn hN₀ hP₁ h2 Ψ hΨs hΨσ (hasBasis_nhdsSet_range_discBundleZeroSection IB Q k)
      fun _ _ ↦ isOpen_lt (continuous_norm_snd_discBundleOpens Q k) continuous_const
  refine ⟨c, hcs, hc0, Ψ'.symm, ⟨r₀, hr₀, hΨ't⟩, fun b ↦ ?_, ?_⟩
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


/-! ### The tube for the pull-back of a circle bundle -/

section Pullback

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  {β : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

omit [FiniteDimensional ℝ EB] [T2Space B] [∀ b, Nonempty (Q b)] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] in
/-- If the curvature of a circle connection form `β` on `P → M` is `-(2π) σ`, then the
pulled-back connection form on `f *ᵖ P`, for a smooth embedding `f : B → M`, satisfies
`k F = -(2π k) f^* σ`. -/
theorem smul_curvature_mpullback_pullbackLift (hβ : IsCircleConnectionForm β)
    (hcurv : hβ.curvature = -(2 * Real.pi) • σ) (f : SmoothEmbedding IB I ∞ B M) :
    (k : ℝ) • (hβ.mpullback_pullbackLift f.toContMDiffMap).curvature =
      -(2 * Real.pi * k) • SmoothForm.mpullback f f.contMDiff σ := by
  rw [hβ.curvature_mpullback_pullbackLift, hcurv, map_smul, smul_smul]
  congr 1
  ring

omit [∀ b, Nonempty (Q b)] in
/-- **The symplectic tube around a symplectic submanifold with a prequantum normal bundle.** Let
`f : B → M` be a smooth embedding with symplectic tangent images for a symplectic form `σ`, let
`β` be a circle connection form on `P → M` with curvature `-(2π) σ`, and `k ≠ 0`. Let `L b` be
isomorphisms from the normal spaces of `f` (with model fibre `N₀`) onto the fibres of
`PowerBundle P k` at `f b`, smooth on total spaces into the pull-back `f *ᵖ PowerBundle P k`,
such that the normal symplectic form of `f` is positive on `(L⁻¹ ℓ, L⁻¹ (i • ℓ))` for every
nonzero `ℓ`. On `Q = f *ᵖ P`, with the pulled-back connection form, the model form
`π^* (f^* σ) + ω_A` is symplectic on the disc bundle of area `1/k`, and
`exists_partialDiffeomorph_discBundle` applies to the isomorphisms `L` followed by the comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` of `PowerBundle Q k` with the
pull-back of `PowerBundle P k`. So, if `B` is nonempty and compact, there are a smooth positive
function `c` on `B` and a partial diffeomorphism `Φ` from that disc bundle to `M`, symplectic
from the model form to `σ` on its source, whose source is the set of its points `v` with
`‖v‖ < r₀` for some `r₀ > 0`, with `Φ (0_b) = f b`, and whose differential at `0_b` sends the
symplectic representative of the normal vector corresponding to `(√(c b))⁻¹ • ℓ` to the
symplectic representative of `L⁻¹ ℓ`, for every `ℓ` in the fibre of `PowerBundle P k` at `f b`. -/
theorem exists_partialDiffeomorph_discBundle_pullback [Nonempty B] [CompactSpace B] (hk : k ≠ 0)
    (hβ : IsCircleConnectionForm β) (hσ : σ.IsSymplectic)
    (hcurv : hβ.curvature = -(2 * Real.pi) • σ)
    {f : SmoothEmbedding IB I ∞ B M} (hf : hσ.isNondegenerate.HasSymplecticTangentImages IB f)
    (hN₀ : finrank ℝ N₀ = finrank ℝ E - finrank ℝ EB)
    (L : ∀ b, f.isImmersion.NormalSpace b ENat.coe_top_ne_zero ≃L[ℝ] PowerBundle P k (f b))
    (hL : letI := f.normalSpaceFiberBundle ENat.coe_top_ne_zero hN₀
      ContMDiff (IB.prod 𝓘(ℝ, N₀)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun p : TotalSpace N₀ (fun b ↦ f.isImmersion.NormalSpace b ENat.coe_top_ne_zero) ↦
          TotalSpace.mk' (PowerModel k)
            (E := (f.toContMDiffMap : B → M) *ᵖ (PowerBundle P k)) p.proj (L p.proj p.snd)))
    (hLpos : ∀ b (ℓ : PowerBundle P k (f b)), ℓ ≠ 0 →
      0 < f.symplecticNormalForm hf b ENat.coe_top_ne_zero ((L b).symm ℓ)
        ((L b).symm (Complex.I • ℓ))) :
    ∃ c : B → ℝ, ContMDiff IB 𝓘(ℝ) ∞ c ∧ (∀ b, 0 < c b) ∧
      ∃ Φ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
          (discBundleOpens ((f.toContMDiffMap : B → M) *ᵖ P) k) M ∞,
        (∃ r₀ > 0, Φ.source = {x : discBundleOpens ((f.toContMDiffMap : B → M) *ᵖ P) k |
          ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
            (PowerBundle ((f.toContMDiffMap : B → M) *ᵖ P) k)).symm x).snd‖ < r₀}) ∧
        (∀ b, discBundleZeroSection IB _ k b ∈ Φ.source ∧
          Φ (discBundleZeroSection IB _ k b) = f b ∧
          ∀ ℓ : PowerBundle P k (f b),
            mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Φ (discBundleZeroSection IB _ k b)
              ((discBundleZeroSection IB _ k).symplecticNormalRepresentative
                (hasSymplecticTangentImages_discBundleZeroSection hk
                  (hβ.mpullback_pullbackLift f.toContMDiffMap)
                  (hf.isSymplectic_mpullback hσ f.contMDiff
                    (f.isImmersion.mfderiv_injective (by simp)))
                  (smul_curvature_mpullback_pullbackLift hβ hcurv f)) b ENat.coe_top_ne_zero
                ((√(c b))⁻¹ • (discBundleZeroSectionNormalEquiv IB _ k b).symm
                  ((AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
                    (F := PowerModel k) ℂ f.toContMDiffMap b).symm ℓ))) =
              f.symplecticNormalRepresentative hf b ENat.coe_top_ne_zero ((L b).symm ℓ)) ∧
        SmoothTwoForm.IsSymplecticMapOn
          (SmoothForm.mpullback (Subtype.val : discBundleOpens _ k → _) contMDiff_subtypeVal
            (modelForm k (SmoothForm.mpullback f f.contMDiff σ)
              (isConnectionForm_mapCoeff_iff.2 (hβ.mpullback_pullbackLift f.toContMDiffMap))))
          σ Φ Φ.source := by
  let fc := f.toContMDiffMap
  -- The comparison of `PowerBundle Q k` with the pull-back of `PowerBundle P k`.
  let e (b : B) := AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ fc b
  let N (b : B) : f.isImmersion.NormalSpace b ENat.coe_top_ne_zero ≃L[ℝ]
      PowerBundle ((fc : B → M) *ᵖ P) k b :=
    (L b).trans ((e b).symm.restrictScalars ℝ)
  -- `(N b).symm` is `(L b).symm` after the comparison.
  have hNs (b : B) (x) : (N b).symm x = (L b).symm (e b x) := rfl
  have hN : letI := f.normalSpaceFiberBundle ENat.coe_top_ne_zero hN₀
      ContMDiff (IB.prod 𝓘(ℝ, N₀)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun p : TotalSpace N₀ (fun b ↦ f.isImmersion.NormalSpace b ENat.coe_top_ne_zero) ↦
          TotalSpace.mk' (PowerModel k) (E := PowerBundle ((fc : B → M) *ᵖ P) k) p.proj
            (N p.proj p.snd)) := by
    let := f.normalSpaceFiberBundle ENat.coe_top_ne_zero hN₀
    exact (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm (n := ∞)
      (IB' := IB) (𝕜' := ℂ) (f := fc) (G := Circle) (P := P) (F := PowerModel k)).comp hL
  have hNpos : ∀ b (ℓ : PowerBundle ((fc : B → M) *ᵖ P) k b), ℓ ≠ 0 →
      0 < f.symplecticNormalForm hf b ENat.coe_top_ne_zero ((N b).symm ℓ)
        ((N b).symm (Complex.I • ℓ)) := by
    intro b ℓ hℓ
    rw [hNs, hNs, map_smul]
    exact hLpos b (e b ℓ) ((e b).map_ne_zero_iff.2 hℓ)
  obtain ⟨c, hcs, hc0, Φ, hr₀, hΦ, hΦσ⟩ := exists_partialDiffeomorph_discBundle hk
    (hβ.mpullback_pullbackLift fc) hσ
    (hf.isSymplectic_mpullback hσ f.contMDiff (f.isImmersion.mfderiv_injective (by simp)))
    (smul_curvature_mpullback_pullbackLift hβ hcurv f) hf rfl hN₀ N hN hNpos
  refine ⟨c, hcs, hc0, Φ, hr₀, fun b ↦ ?_, hΦσ⟩
  obtain ⟨hb, hΦb, hdΦ⟩ := hΦ b
  refine ⟨hb, hΦb, fun ℓ ↦ ?_⟩
  have h := hdΦ ((e b).symm ℓ)
  rw [hNs] at h
  -- The codomain of `e b` is the fibre of `PowerBundle P k` at `f b`, written as a pull-back.
  erw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end Pullback


/-! ### The tube around a zero set -/

section ZeroSet

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  {β : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {J : SmoothAlmostComplexStructure I M} {s : Π x, PowerBundle P k x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [∀ b, Nonempty (Q b)] in
/-- **The symplectic tube around a zero set with dominant holomorphic derivative.** Let `σ` be a
symplectic form compatible with `J`, let `β` be a circle connection form on `P → M` with
curvature `-(2π) σ`, let `k ≠ 0`, and let `s` be a smooth section of `PowerBundle P k` whose
derivative for a covariant derivative `D` has, at each zero, a complex-antilinear part smaller
than its complex-linear part, for the metric of `(σ, J)`. Let `Z` be its zero set, modelled on
`E'` with `dim E' + 2 = dim E`, a symplectic submanifold with inclusion `ι`
(`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`), and `L` the isomorphism
`normalSpaceEquivOfTransverseSection` of its normal spaces with the fibres of `PowerBundle P k`.
If `M` is compact and `Z` nonempty, then for `Q = ι *ᵖ P` with the pulled-back connection form
there are a smooth positive function `c` on `Z` and a partial diffeomorphism `Φ` from the disc
bundle of area `1/k` in `PowerBundle Q k` to `M`, symplectic from the model form
`π^* (ι^* σ) + ω_A` to `σ` on its source, whose source is the set of its points `v` with
`‖v‖ < r₀` for some `r₀ > 0`, with `Φ (0_z) = ι z`, and whose differential at `0_z` sends the
symplectic representative of the normal vector corresponding to `(√(c z))⁻¹ • ℓ` (through the
comparison of pull-backs and `discBundleZeroSectionNormalEquiv`) to the
symplectic representative of `L⁻¹ ℓ`, for every `ℓ` in the fibre of `PowerBundle P k` at `ι z`. -/
theorem exists_partialDiffeomorph_discBundle_zeroSet [CompactSpace M] (hk : k ≠ 0)
    (hβ : IsCircleConnectionForm β) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hcurv : hβ.curvature = -(2 * Real.pi) • σ)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E)
    [Nonempty ↥{x : M | s x = 0}] :
    letI := transverseZeroSetChartedSpace (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    let hι := (isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
      (PowerBundle.finrank_eq_one P k) D hs hdom hE).hasSymplecticTangentImages
    let L := normalSpaceEquivOfTransverseSection (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
        (ManifoldTotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :=
      inferInstance
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∃ c : ↥{x : M | s x = 0} → ℝ, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ) ∞ c ∧ (∀ z, 0 < c z) ∧
      ∃ Φ : PartialDiffeomorph (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I
          (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) M ∞,
        (∃ r₀ > 0, Φ.source = {x : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k |
          ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
            (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)).symm x).snd‖ < r₀}) ∧
        (∀ z, discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z ∈ Φ.source ∧
          Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = ι z ∧
          ∀ ℓ : PowerBundle P k (ι z),
            mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
              (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)
              (SmoothEmbedding.symplecticNormalRepresentative
                (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k)
                (hasSymplecticTangentImages_discBundleZeroSection hk
                  (hβ.mpullback_pullbackLift ι.toContMDiffMap)
                  (hι.isSymplectic_mpullback hσ ι.contMDiff
                    (ι.isImmersion.mfderiv_injective (by simp)))
                  (smul_curvature_mpullback_pullbackLift hβ hcurv ι)) z ENat.coe_top_ne_zero
                ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
                    z).symm
                  ((√(c z))⁻¹ • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle)
                    (P := P) (F := PowerModel k) ℂ ι.toContMDiffMap z).symm ℓ))) =
              ι.symplecticNormalRepresentative hι z ENat.coe_top_ne_zero ((L z).symm ℓ)) ∧
        SmoothTwoForm.IsSymplecticMapOn
          (SmoothForm.mpullback
            (Subtype.val : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k → _)
            contMDiff_subtypeVal
            (modelForm k (SmoothForm.mpullback ι ι.contMDiff σ)
              (isConnectionForm_mapCoeff_iff.2 (hβ.mpullback_pullbackLift ι.toContMDiffMap))))
          σ Φ Φ.source := by
  intro ι hι L
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (PowerBundle.finrank_eq_one P k) D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom
  let := transverseZeroSetChartedSpace hm hs hT hE
  have := isManifold_transverseZeroSet hm hs hT hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  obtain ⟨c, hcs, hc0, Φ, hr₀, hΦ, hΦσ⟩ :=
    exists_partialDiffeomorph_discBundle_pullback hk hβ hσ hcurv
      hι (Nat.eq_sub_of_add_eq' hE) L
      (contMDiff_normalSpaceEquivOfTransverseSection hm hs hT hE (k := ∞) (by simp))
      (symplecticNormalForm_zeroSet_pos_of_norm_dbar_lt hc (PowerBundle.finrank_eq_one P k) D
        hs hdom hE)
  refine ⟨c, hcs, hc0, Φ, hr₀, fun z ↦ ⟨(hΦ z).1, (hΦ z).2.1, fun ℓ ↦ ?_⟩, hΦσ⟩
  rw [map_smul]
  exact (hΦ z).2.2 ℓ

end ZeroSet

end PowerBundle

end SymplecticGeometry

end

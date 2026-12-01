/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarNormal

/-!
# The derivative of the tube's polar map along the circle of the frame

Let `Ψ` be a partial diffeomorphism from the disc bundle `PowerBundle.discBundleOpens Q k` to a
manifold `M`, and `S` the bundle of unitary frames of `PowerBundle Q k`, with the fundamental
vector field `ξ` of `circleLieGenerator` for the action of the circle on frames. On the open set
`W` of the `p = (φ, r)` of `S × ℝ` with `π k r² < 1` whose image under the polar map
`discBundlePolar Q k` lies in the source of `Ψ`, the map `g p = Ψ (discBundlePolar Q k p)` is
smooth, and `u p = dg_p (ξ φ, 0)` is a smooth section of the tangent bundle of `M` along `g`.

On the slice `r = 0` the polar map is the zero section composed with the projection of `S`
(`PowerBundle.discBundlePolar_zero`), and the projection kills `ξ`, so `u` vanishes there
(`PowerBundle.mfderiv_discBundlePolar_rightFundamentalVectorField_zero`). Hadamard's lemma along
`g` (`SymplecticGeometry.smul_hadamardQuotient`, `SymplecticGeometry.contMDiffOn_hadamardQuotient`)
then writes `u = r • q` with a smooth section `q` along `g`: the circle direction at radius `r`
has length of order `r` in `M`. The smoothness of `q` is then restricted to the open set
`PowerBundle.polarQuotientOpens Ψ hs h0`, along the map `PowerBundle.tubePolarMap Ψ hs h0`.

At a point `(φ, 0)` of the slice, `q` is the image under the differential of `Ψ` of the Hadamard
quotient `q₀` of `u₀ p = d(discBundlePolar Q k)_p (ξ φ, 0)` along the polar map alone: near
`(φ, 0)` the chain rule writes `u` as `dΨ` applied to `u₀`, and the Hadamard quotient at `r = 0`
of a section carried by a differential is the differential of its Hadamard quotient
(`SymplecticGeometry.hadamardQuotient_mfderiv_apply_zero`).

The value `q₀ (φ, 0)` itself is found from the factorization `u₀ (φ, r) = r • w r` of
`PolarNormal.lean`, with `w r` the velocity on `i` of the line `z ↦ φ z` of the frame at `z = r`,
continuous in `r` (`PowerBundle.mfderiv_discBundlePolar_rightFundamentalVectorField_eq_smul`,
`PowerBundle.continuousAt_totalSpaceMk_mfderiv_discBundleFrameMap_ofReal`): the Hadamard quotient
of such a product at `r = 0` is `w 0`
(`SymplecticGeometry.hadamardQuotient_zero_eq_of_eventuallyEq_smul`), whose normal class to the
zero section is the class of `φ i` (`PowerBundle.normalClass_mfderiv_discBundleFrameMap_zero`).

## Main results

All in the namespace `SymplecticGeometry.PowerBundle`:

* `mfderiv_discBundlePolar_rightFundamentalVectorField_zero`: the derivative of the polar map at
  `(φ, 0)` on `(ξ φ, 0)` is zero, and
  `mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero`: the same for
  `Ψ ∘ discBundlePolar Q k`.
* `contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField`: for a map `g'` from `S × ℝ`
  smooth at `p`, `p ↦ (g' p, dg'_p (ξ p.1, 0))` is smooth at `p`; in particular
  `contMDiffAt_totalSpaceMk_mfderiv_discBundlePolar_rightFundamentalVectorField`:
  `p ↦ (discBundlePolar Q k p, u₀ p)` is smooth where `π k r² < 1`.
* `normalClass_hadamardQuotient_mfderiv_discBundlePolar_rightFundamentalVectorField_zero`: the
  normal class of `q₀ (φ, 0)` to the zero section is the class of `φ i`.
* `contMDiffOn_totalSpaceMk_mfderiv_rightFundamentalVectorField`: `p ↦ (g p, u p)` is smooth on
  `W` as a map into the tangent bundle of `M`.
* `smul_hadamardQuotient_mfderiv_rightFundamentalVectorField`: `u = r • q`, with `q` the Hadamard
  quotient of `u`, wherever the polar map lands in the source of `Ψ`.
* `hadamardQuotient_mfderiv_rightFundamentalVectorField_zero`: `q (φ, 0) = dΨ (q₀ (φ, 0))`.
* `contMDiffOn_hadamardQuotient_mfderiv_rightFundamentalVectorField`: `p ↦ (g p, q p)` is smooth
  on `W`, and `contMDiff_hadamardQuotient_mfderiv_tubePolarMap`: the same on
  `polarQuotientOpens`, along `tubePolarMap`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, Lemma 7
  and its use in the proof of Proposition 5.
-/

public section

noncomputable section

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

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-- **The polar map kills the circle direction on the slice.** At a point `(φ, 0)` of the slice
`r = 0`, the derivative of the polar map `discBundlePolar Q k` on the tangent vector `(ξ φ, 0)`,
for the fundamental vector field `ξ` of `circleLieGenerator` on the frames, is zero. -/
theorem mfderiv_discBundlePolar_rightFundamentalVectorField_zero
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
      (φ, 0) (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ, 0) = 0 := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    (contMDiffAt_discBundlePolar IB (by simp)).mdifferentiableAt (by simp)
  set p := ManifoldTotalSpace.projContMDiffMap ∞ Circle
    (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)
  -- On the slice, the polar map is the zero section composed with the projection.
  have hslice : (fun φ' ↦ discBundlePolar Q k (φ', 0)) = discBundleZeroSection IB Q k ∘ p := by
    funext φ'
    rw [discBundlePolar_zero IB, Function.comp_apply, ManifoldTotalSpace.coe_projContMDiffMap]
  have hcomp : mfderiv (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k))
      (fun φ' ↦ discBundlePolar Q k (φ', 0)) φ =
        (mfderiv IB (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k) (p φ)).comp
          (mfderiv (IB.prod (𝓡 1)) IB p φ) := by
    rw [hslice]
    exact mfderiv_comp φ ((discBundleZeroSection IB Q k).contMDiff.mdifferentiableAt (by simp))
      (p.contMDiff.mdifferentiableAt (by simp))
  have hp0 : mfderiv (IB.prod (𝓡 1)) IB p φ
      (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ) = 0 := by
    rw [ManifoldTotalSpace.coe_projContMDiffMap,
      PrincipalBundle.mfderiv_proj_rightFundamentalVectorField]
  exact (hpolar.mfderiv_apply_mk_zero _).trans ((DFunLike.congr_fun hcomp _).trans
    ((congrArg (mfderiv IB (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k) (p φ))
      hp0).trans (map_zero _)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The circle derivative of a smooth map on `S × ℝ` is smooth.** If `g` is smooth at `p` from
`S × ℝ` to `M`, then `p ↦ (g p, dg_p (ξ p.1, 0))`, for the fundamental vector field `ξ` of
`circleLieGenerator` on the frames, is smooth at `p` as a map into the tangent bundle of `M`. -/
theorem contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField [IsManifold I ∞ M]
    {g : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ → M}
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hg : ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ g p) :
    ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I.tangent ∞
      (fun p ↦ TotalSpace.mk' E (g p) (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I g p
        (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))) p := by
  have h := ContMDiffAt.mfderiv_apply_sectionAlong (b := id) (n := ∞) (m := ∞) hg
    (Manifold.contMDiff_prodVectorField
      (PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (by simp)
        circleLieGenerator)
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))).contMDiffAt (by simp)
  simp only [TauCeti.Manifold.prodVectorField_apply, id] at h
  exact h

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The circle derivative of the polar map is smooth.** At a point `p = (φ, r)` of `S × ℝ` with
`π k r² < 1`, the map `p ↦ (discBundlePolar Q k p, d(discBundlePolar Q k)_p (ξ p.1, 0))`, for the
fundamental vector field `ξ` of `circleLieGenerator` on the frames, is smooth at `p` as a map
into the tangent bundle of the disc bundle. -/
theorem contMDiffAt_totalSpaceMk_mfderiv_discBundlePolar_rightFundamentalVectorField
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) :
    ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)).tangent ∞
      (fun p ↦ TotalSpace.mk' (EB × PowerModel k) (discBundlePolar Q k p)
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))) p :=
  contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField (contMDiffAt_discBundlePolar IB hp)

/-- **The Hadamard quotient of the circle derivative of the polar map on the slice.** For a
unitary frame `φ` of the fibre of `PowerBundle Q k` over `x`, the Hadamard quotient at `(φ, 0)`
of `p ↦ d(discBundlePolar Q k)_p (ξ p.1, 0)` along the polar map, for the fundamental vector
field `ξ` of `circleLieGenerator` on the frames, has the normal class to the zero section that
corresponds to `φ i` under `discBundleZeroSectionNormalEquiv`. -/
theorem normalClass_hadamardQuotient_mfderiv_discBundlePolar_rightFundamentalVectorField_zero
    (x : B) (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) :
    (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
        (hadamardQuotient (IB.prod (𝓡 1)) (EB × PowerModel k)
          (V := TangentSpace (IB.prod 𝓘(ℝ, PowerModel k))) (discBundlePolar Q k)
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
            (discBundlePolar Q k) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
          (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, 0)) =
      (discBundleZeroSectionNormalEquiv IB Q k x).symm (φ.frame Complex.I) := by
  have hopen : IsOpen {r : ℝ | π * k * r ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  rw [hadamardQuotient_zero_eq_of_eventuallyEq_smul
    (w := fun r : ℝ ↦ mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ)
      r Complex.I)
    ((contMDiffAt_totalSpaceMk_mfderiv_discBundlePolar_rightFundamentalVectorField
      (p := (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, 0)) (by simp)).mdifferentiableAt
        (by simp))
    (by
      filter_upwards [hopen.mem_nhds (by simp)] with r hr
      exact mfderiv_discBundlePolar_rightFundamentalVectorField_eq_smul φ hr)
    (continuousAt_totalSpaceMk_mfderiv_discBundleFrameMap_ofReal φ Complex.I (by simp))]
  rw [Complex.ofReal_zero]
  exact normalClass_mfderiv_discBundleFrameMap_zero x φ Complex.I

/-- **The tube's polar map kills the circle direction on the slice.** At a point `(φ, 0)` whose
image under the polar map lies in the source of `Ψ`, the derivative of
`p ↦ Ψ (discBundlePolar Q k p)` on `(ξ φ, 0)` is zero. -/
theorem mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : discBundlePolar Q k (φ, 0) ∈ Ψ.source) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p))
      (φ, 0) (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ, 0) = 0 := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    (contMDiffAt_discBundlePolar IB (by simp)).mdifferentiableAt (by simp)
  have hΨ : MDifferentiableAt (IB.prod 𝓘(ℝ, PowerModel k)) I Ψ (discBundlePolar Q k (φ, 0)) :=
    (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hφ)).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply (φ, 0) hΨ hpolar _).trans ?_
  rw [mfderiv_discBundlePolar_rightFundamentalVectorField_zero, map_zero]

variable [IsManifold I ∞ M]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The circle derivative of the tube's polar map is smooth.** On the open set of the `p` of
`S × ℝ` with `π k r² < 1` whose image under the polar map lies in the source of `Ψ`, the map
`p ↦ (g p, dg_p (ξ p.1, 0))`, for `g p = Ψ (discBundlePolar Q k p)` and the fundamental vector
field `ξ` of `circleLieGenerator` on the frames, is smooth into the tangent bundle of `M`. -/
theorem contMDiffOn_totalSpaceMk_mfderiv_rightFundamentalVectorField :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I.tangent ∞
      (fun p ↦ TotalSpace.mk' E (Ψ (discBundlePolar Q k p))
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)))
      ({p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source) :=
  fun p hp ↦ (contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField
    ((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hp.2)).comp p
      (contMDiffAt_discBundlePolar IB hp.1))).contMDiffWithinAt

/-- **The circle derivative of the tube's polar map is `r` times its Hadamard quotient.** At a
point `p = (φ, r)` of `S × ℝ` whose image under the polar map lies in the source of `Ψ`, the
derivative `u p = dg_p (ξ φ, 0)` of `g p = Ψ (discBundlePolar Q k p)` is `r` times the Hadamard
quotient of the section `u` of the tangent bundle of `M` along `g`. -/
theorem smul_hadamardQuotient_mfderiv_rightFundamentalVectorField
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : discBundlePolar Q k p ∈ Ψ.source) :
    p.2 • hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
        (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) p =
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
        (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0) := by
  obtain ⟨φ, r⟩ := p
  refine smul_hadamardQuotient fun hr ↦ ?_
  subst hr
  exact mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero hp

/-- **The Hadamard quotient of the circle derivative through `Ψ` on the slice.** At a point
`(φ, 0)` whose image under the polar map lies in the source of `Ψ`, the Hadamard quotient of
`p ↦ dg_p (ξ p.1, 0)` along `g p = Ψ (discBundlePolar Q k p)` is the image under the differential
of `Ψ` of the Hadamard quotient of `p ↦ d(discBundlePolar Q k)_p (ξ p.1, 0)` along the polar map
`discBundlePolar Q k`. -/
theorem hadamardQuotient_mfderiv_rightFundamentalVectorField_zero
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : discBundlePolar Q k (φ, 0) ∈ Ψ.source) :
    hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
        (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) (φ, 0) =
      mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Ψ (discBundlePolar Q k (φ, 0))
        (hadamardQuotient (IB.prod (𝓡 1)) (EB × PowerModel k)
          (V := TangentSpace (IB.prod 𝓘(ℝ, PowerModel k))) (discBundlePolar Q k)
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
            (discBundlePolar Q k) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) (φ, 0)) := by
  have hW := isOpen_inter_preimage_discBundlePolar IB Ψ.open_source (Q := Q) (k := k)
  have hφW : (φ, (0 : ℝ)) ∈ {p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source :=
    ⟨by simp, hφ⟩
  -- near `(φ, 0)`, the derivative of `Ψ ∘ discBundlePolar Q k` is the chain rule's
  rw [hadamardQuotient_zero_congr (u' := fun p ↦ mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Ψ
    (discBundlePolar Q k p) (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) p
      (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)))]
  · refine hadamardQuotient_mfderiv_apply_zero
      ((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hφ)).of_le (by simp)) ?_
      (mfderiv_discBundlePolar_rightFundamentalVectorField_zero φ)
    exact (contMDiffAt_totalSpaceMk_mfderiv_discBundlePolar_rightFundamentalVectorField
      (p := (φ, 0)) (by simp)).mdifferentiableAt (by simp)
  · filter_upwards [hW.mem_nhds hφW] with p hp
    exact mfderiv_comp_apply p
      ((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hp.2)).mdifferentiableAt (by simp))
      ((contMDiffAt_discBundlePolar IB hp.1).mdifferentiableAt (by simp)) _

variable [CompleteSpace E]

/-- **The Hadamard quotient of the circle derivative is smooth.** On the open set of the `p` of
`S × ℝ` with `π k r² < 1` whose image under the polar map lies in the source of `Ψ`, the
Hadamard quotient `q` of the section `u p = dg_p (ξ p.1, 0)` along
`g p = Ψ (discBundlePolar Q k p)` is smooth, as the map `p ↦ (g p, q p)` into the tangent bundle
of `M`. -/
theorem contMDiffOn_hadamardQuotient_mfderiv_rightFundamentalVectorField :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I.tangent ∞
      (fun p ↦ TotalSpace.mk' E (Ψ (discBundlePolar Q k p))
        (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
          (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) p))
      ({p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source) :=
  contMDiffOn_hadamardQuotient (isOpen_inter_preimage_discBundlePolar IB Ψ.open_source)
    (contMDiffOn_totalSpaceMk_mfderiv_rightFundamentalVectorField.of_le (by simp))
    fun _ hx ↦ mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero hx.2

/-- **The Hadamard quotient of the circle derivative along `tubePolarMap`.** On
`polarQuotientOpens Ψ hs h0`, the Hadamard quotient `q` of the section `u p = dg_p (ξ p.1, 0)`
along `g p = Ψ (discBundlePolar Q k p)` is smooth, as the map `p ↦ (tubePolarMap Ψ hs h0 p, q p)`
into the tangent bundle of `M`. -/
theorem contMDiff_hadamardQuotient_mfderiv_tubePolarMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {s : Π x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I.tangent ∞
      (fun p : polarQuotientOpens Ψ hs h0 ↦ TotalSpace.mk' E (tubePolarMap Ψ hs h0 p)
        (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
          (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) p)) :=
  contMDiffOn_hadamardQuotient_mfderiv_rightFundamentalVectorField.comp_contMDiff
    contMDiff_subtypeVal fun p ↦
      ⟨(mem_polarQuotientOpens.1 p.property).1, (mem_polarQuotientOpens.1 p.property).2.1⟩

end PowerBundle

end SymplecticGeometry

end

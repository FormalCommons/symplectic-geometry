/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod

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

The proof of smoothness of `u` follows that of Tau Ceti's
`ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply`, with the tangent vector along the first
factor of the product in place of the second.

## Main results

All in the namespace `SymplecticGeometry.PowerBundle`:

* `mfderiv_discBundlePolar_rightFundamentalVectorField_zero`: the derivative of the polar map at
  `(φ, 0)` on `(ξ φ, 0)` is zero, and
  `mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero`: the same for
  `Ψ ∘ discBundlePolar Q k`.
* `contMDiffOn_totalSpaceMk_mfderiv_rightFundamentalVectorField`: `p ↦ (g p, u p)` is smooth on
  `W` as a map into the tangent bundle of `M`.
* `smul_hadamardQuotient_mfderiv_rightFundamentalVectorField`: `u = r • q`, with `q` the Hadamard
  quotient of `u`, wherever the polar map lands in the source of `Ψ`.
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
      ({p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source) := by
  set W := {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source
  have hW : IsOpen W := isOpen_inter_preimage_discBundlePolar IB Ψ.open_source
  have hg : ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞
      (fun p ↦ Ψ (discBundlePolar Q k p)) W :=
    Ψ.contMDiffOn.comp ((contMDiffOn_discBundlePolar IB Q k).mono inter_subset_left)
      fun _ hp ↦ hp.2
  -- The tangent vector `(ξ p.1, 0)` to the product, which has no component along `ℝ`.
  have hlift : ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)).tangent ∞
      (fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        (equivTangentBundleProd (IB.prod (𝓡 1)) _ 𝓘(ℝ) ℝ).symm
          (⟨p.1, rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1⟩,
            ⟨p.2, 0⟩)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (by simp)
        circleLieGenerator).comp contMDiff_fst).prodMk
        (contMDiff_tangentBundle_mk_zero contMDiff_snd))
  refine ((hg.contMDiffOn_tangentMapWithin (by simp) hW.uniqueMDiffOn).comp hlift.contMDiffOn
    fun p hp ↦ hp).congr fun p hp ↦ ?_
  -- `(equivTangentBundleProd _ _ _ _).symm` pairs the base points and the tangent vectors, so the
  -- lifted vector is `(ξ p.1, 0)` at `p`; its `@[simps]` projections cannot rewrite the base
  -- point alone, since the tangent vector's type depends on it.
  have hpt : (equivTangentBundleProd (IB.prod (𝓡 1)) _ 𝓘(ℝ) ℝ).symm
      (⟨p.1, rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1⟩, ⟨p.2, 0⟩) =
        ⟨p, (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)⟩ :=
    rfl
  have hpW : p ∈ W := hp
  rw [Function.comp_apply, hpt]
  simp only [tangentMapWithin, mfderivWithin_of_isOpen hW hpW]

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

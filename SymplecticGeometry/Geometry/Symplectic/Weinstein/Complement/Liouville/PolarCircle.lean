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
import SymplecticGeometry.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Section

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

With these values, the derivative of the polar map at `(φ, 0)` together with `q₀ (φ, 0)` has
kernel spanned by `(ξ φ, 0, 0)`: if `d(discBundlePolar Q k)_{(φ, 0)} (w, a) + t • q₀ (φ, 0) = 0`,
then the normal classes give `a • φ 1 + t • φ i = 0`, so `a = t = 0`; the derivative on
`(w, 0)` is that of the zero section on the projection of `w`, so `w` is vertical, hence a
multiple of `ξ φ`. Since `dΨ` is injective, the same holds for `g` and `q`.

## Main results

All in the namespace `SymplecticGeometry.PowerBundle`:

* `mfderiv_discBundlePolar_rightFundamentalVectorField_zero`: the derivative of the polar map at
  `(φ, 0)` on `(ξ φ, 0)` is zero, and
  `mfderiv_comp_discBundlePolar_rightFundamentalVectorField_zero`: the same for
  `Ψ ∘ discBundlePolar Q k`.
* `mfderiv_discBundlePolar_mk_zero`: on the slice, the derivative of the polar map on `(w, 0)`
  is that of the zero section on the projection of `w`, and
  `mfderiv_discBundlePolar_mk_zero_eq_zero_iff`: it vanishes exactly on the multiples of
  `ξ φ`.
* `normalClass_mfderiv_discBundlePolar_mk_zero`: on the slice, the derivative of the polar map
  on `(w, 0)` has normal class zero to the zero section.
* `contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField`: for a map `g'` from `S × ℝ`
  smooth at `p`, `p ↦ (g' p, dg'_p (ξ p.1, 0))` is smooth at `p`; in particular
  `contMDiffAt_totalSpaceMk_mfderiv_discBundlePolar_rightFundamentalVectorField`:
  `p ↦ (discBundlePolar Q k p, u₀ p)` is smooth where `π k r² < 1`.
* `normalClass_hadamardQuotient_mfderiv_discBundlePolar_rightFundamentalVectorField_zero`: the
  normal class of `q₀ (φ, 0)` to the zero section is the class of `φ i`.
* `mfderiv_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff`: at `(φ, 0)`,
  `d(discBundlePolar Q k) (w, a) + t • q₀ = 0` if and only if `a = 0`, `t = 0` and `w` is a
  multiple of `ξ φ`.
* `contMDiffOn_totalSpaceMk_mfderiv_rightFundamentalVectorField`: `p ↦ (g p, u p)` is smooth on
  `W` as a map into the tangent bundle of `M`.
* `smul_hadamardQuotient_mfderiv_rightFundamentalVectorField`: `u = r • q`, with `q` the Hadamard
  quotient of `u`, wherever the polar map lands in the source of `Ψ`.
* `hadamardQuotient_mfderiv_rightFundamentalVectorField_zero`: `q (φ, 0) = dΨ (q₀ (φ, 0))`, and
  `mfderiv_comp_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff`: `dg (w, a) + t • q = 0`
  at `(φ, 0)` if and only if `a = 0`, `t = 0` and `w` is a multiple of `ξ φ`.
* `surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient_zero`: at `(φ, 0)`, the map
  `(v, t) ↦ dg v + t • q` is onto, since its kernel is the line of `((ξ φ, 0), 0)` and its
  source has one dimension more than `M` (`finrank_prod_eq_finrank_of_mem_source`).
* `contMDiffOn_hadamardQuotient_mfderiv_rightFundamentalVectorField`: `p ↦ (g p, q p)` is smooth
  on `W`, and `contMDiff_hadamardQuotient_mfderiv_tubePolarMap`: the same on
  `polarQuotientOpens`, along `tubePolarMap`.
* `continuousOn_totalSpaceMk_mfderiv_coprod_toSpanSingleton_hadamardQuotient`: over `W`, the map
  `(p, (v, t)) ↦ (g p, dg_p v + t • q p)` is continuous from the total space of the tangent
  bundle of `S × ℝ` times the trivial line bundle to the tangent bundle of `M`: the tangent map of
  `g` is continuous (`ContMDiffAt.continuousAt_tangentMap`), `p ↦ (g p, q p)` is smooth, and
  fibrewise sums and scalar multiples of such maps are continuous
  (`ContinuousAt.add_totalSpace`, `ContinuousAt.smul_totalSpace`).
* `surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient`: for a symplectic `Ψ` and a
  nondegenerate `τ`, the map `(v, t) ↦ dg_p v + t • q p` is onto at every point `p` of
  `polarQuotientOpens`: where `r ≠ 0` the differential `dg_p` is already onto
  (`surjective_mfderiv_tubePolarMap`), and on the slice this is
  `surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient_zero`.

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

/-- **The derivative of the polar map on the slice, along the frames.** At a point `(φ, 0)` of
the slice `r = 0`, the derivative of the polar map `discBundlePolar Q k` on a tangent vector
`(w, 0)` is the derivative of the zero section, at the base point of `φ`, on the image of `w`
under the derivative of the projection of the frame bundle. -/
theorem mfderiv_discBundlePolar_mk_zero
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (w : TangentSpace (IB.prod (𝓡 1)) φ) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
        (φ, 0) (w, 0) =
      mfderiv IB (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k)
        (ManifoldTotalSpace.projContMDiffMap ∞ Circle
          (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1) φ)
        (mfderiv (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap ∞ Circle
          (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)) φ w) := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    mdifferentiableAt_discBundlePolar IB (by simp)
  set p := ManifoldTotalSpace.projContMDiffMap ∞ Circle
    (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)
  -- On the slice, the polar map is the zero section composed with the projection.
  have hslice : (fun φ' ↦ discBundlePolar Q k (φ', 0)) = discBundleZeroSection IB Q k ∘ p := by
    funext φ'
    rw [discBundlePolar_zero IB, Function.comp_apply, ManifoldTotalSpace.coe_projContMDiffMap]
  refine (hpolar.mfderiv_apply_mk_zero _).trans ?_
  rw [hslice]
  exact mfderiv_comp_apply φ
    ((discBundleZeroSection IB Q k).contMDiff.mdifferentiableAt (by simp))
    (p.contMDiff.mdifferentiableAt (by simp)) w

/-- **The polar map kills the circle direction on the slice.** At a point `(φ, 0)` of the slice
`r = 0`, the derivative of the polar map `discBundlePolar Q k` on the tangent vector `(ξ φ, 0)`,
for the fundamental vector field `ξ` of `circleLieGenerator` on the frames, is zero. -/
theorem mfderiv_discBundlePolar_rightFundamentalVectorField_zero
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
      (φ, 0) (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ, 0) = 0 := by
  rw [mfderiv_discBundlePolar_mk_zero, ManifoldTotalSpace.coe_projContMDiffMap,
    PrincipalBundle.mfderiv_proj_rightFundamentalVectorField]
  exact map_zero _

/-- **The kernel of the polar map on the slice, along the frames.** At a point `(φ, 0)` of the
slice `r = 0`, the derivative of the polar map `discBundlePolar Q k` vanishes on `(w, 0)` if
and only if `w` is a real multiple of `ξ φ`, for the fundamental vector field `ξ` of
`circleLieGenerator` on the frames. -/
theorem mfderiv_discBundlePolar_mk_zero_eq_zero_iff
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    {w : TangentSpace (IB.prod (𝓡 1)) φ} :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k) (φ, 0) (w, 0) = 0 ↔
      ∃ c : ℝ, w = c • rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ := by
  have hinj := (discBundleZeroSection IB Q k).isImmersion.mfderiv_injective (by simp)
    (ManifoldTotalSpace.projContMDiffMap ∞ Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1) φ)
  rw [mfderiv_discBundlePolar_mk_zero]
  refine ⟨fun h ↦ exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero
    circleLieGenerator_ne_zero (hinj (h.trans (map_zero _).symm)), ?_⟩
  rintro ⟨c, rfl⟩
  rw [ContinuousLinearMap.map_smul, ManifoldTotalSpace.coe_projContMDiffMap,
    PrincipalBundle.mfderiv_proj_rightFundamentalVectorField]
  exact (congrArg _ (smul_zero c)).trans (map_zero _)

/-- **The normal class of the polar map along the frames on the slice.** For a unitary frame `φ`
of the fibre of `PowerBundle Q k` over `x` and `w` tangent to the frames at `φ`, the vector
`d(discBundlePolar Q k)_{(φ, 0)} (w, 0)` has normal class zero to the zero section. -/
theorem normalClass_mfderiv_discBundlePolar_mk_zero (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x)
    (w : TangentSpace (IB.prod (𝓡 1)) (ManifoldTotalSpace.homeomorph Circle _ ⟨x, φ⟩)) :
    (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
          (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, 0) (w, 0)) = 0 := by
  rw [mfderiv_discBundlePolar_mk_zero, ManifoldTotalSpace.coe_projContMDiffMap]
  beta_reduce
  rw [Homeomorph.symm_apply_apply]
  exact (discBundleZeroSection IB Q k).isImmersion.normalClass_mfderiv x _ _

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

/-- **The derivative of the polar map with the circle quotient on the slice.** At a point
`(φ, 0)` of the slice `r = 0`, let `q₀` be the Hadamard quotient of
`u₀ p = d(discBundlePolar Q k)_p (ξ p.1, 0)` along the polar map, for the fundamental vector
field `ξ` of `circleLieGenerator` on the frames. For `w` tangent to the frames at `φ` and
`a t : ℝ`, the vector `d(discBundlePolar Q k)_{(φ, 0)} (w, a) + t • q₀ (φ, 0)` is zero if and
only if `a = 0`, `t = 0` and `w` is a real multiple of `ξ φ`. -/
theorem mfderiv_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    {w : TangentSpace (IB.prod (𝓡 1)) φ} {a t : ℝ} :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
          (φ, 0) (w, a) +
        t • hadamardQuotient (IB.prod (𝓡 1)) (EB × PowerModel k)
          (V := TangentSpace (IB.prod 𝓘(ℝ, PowerModel k))) (discBundlePolar Q k)
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
            (discBundlePolar Q k) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) (φ, 0) = 0 ↔
      a = 0 ∧ t = 0 ∧ ∃ c : ℝ, w = c • rightFundamentalVectorField (IB.prod (𝓡 1))
        circleLieGenerator φ := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    mdifferentiableAt_discBundlePolar IB (by simp)
  have hsplit : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k) (φ, 0) (w, a) =
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k) (φ, 0) (w, 0) +
        a • mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k) (φ, 0) (0, 1) := by
    refine (mfderiv_prod_eq_add_apply hpolar).trans ?_
    -- `erw`: the pairs `(w, 0)` and `(0, 1)` live in the model of the tangent space
    erw [hpolar.mfderiv_apply_mk_zero, hpolar.mfderiv_apply_zero_mk,
      ← ContinuousLinearMap.map_smul]
    congr 2
    exact (mul_one a).symm
  rw [hsplit]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨⟨x, φ'⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective φ
    set e := discBundleZeroSectionNormalEquiv IB Q k x
    set N := (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
    have hw : N (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k) (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ'⟩, 0) (w, 0)) = 0 :=
      normalClass_mfderiv_discBundlePolar_mk_zero x φ' w
    -- read in the tangent space at the point of the zero section over `x`
    set v₀ : TangentSpace (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k x) :=
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k) (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ'⟩, 0) (w, 0)
    set u : TangentSpace (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k x) :=
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k) (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ'⟩, 0) (0, 1) with hu
    set q₀ : TangentSpace (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k x) :=
      hadamardQuotient (IB.prod (𝓡 1)) (EB × PowerModel k)
        (V := TangentSpace (IB.prod 𝓘(ℝ, PowerModel k))) (discBundlePolar Q k)
        (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
        (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ'⟩, 0) with hq₀
    have h' : v₀ + a • u + t • q₀ = 0 := h
    have hN := congrArg (fun v ↦ e (N v)) h'
    simp only [map_add, _root_.map_smul, hw, map_zero, zero_add] at hN
    rw [hu, hq₀, normalClass_mfderiv_discBundlePolar_zero,
      normalClass_hadamardQuotient_mfderiv_discBundlePolar_rightFundamentalVectorField_zero,
      ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hN
    have hc : φ'.frame ((a : ℂ) + t * Complex.I) = 0 := by
      rw [show (a : ℂ) + t * Complex.I = (a : ℂ) • (1 : ℂ) + (t : ℂ) • Complex.I by simp,
        map_add, _root_.map_smul, _root_.map_smul, Complex.coe_smul, Complex.coe_smul]
      exact hN
    rw [LinearIsometryEquiv.map_eq_zero_iff] at hc
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ t = 0 := by simpa [Complex.ext_iff] using hc
    rw [zero_smul, add_zero, zero_smul, add_zero] at h
    exact ⟨rfl, rfl, mfderiv_discBundlePolar_mk_zero_eq_zero_iff.1 h⟩
  · rintro ⟨rfl, rfl, hc⟩
    rw [zero_smul, add_zero, zero_smul, add_zero]
    exact mfderiv_discBundlePolar_mk_zero_eq_zero_iff.2 hc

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
    mdifferentiableAt_discBundlePolar IB (by simp)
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
  fun _ hp ↦ (contMDiffAt_totalSpaceMk_mfderiv_rightFundamentalVectorField
    (contMDiffAt_comp_discBundlePolar hp.1 hp.2)).contMDiffWithinAt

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
      (mdifferentiableAt_discBundlePolar IB hp.1) _

/-- **The derivative of the tube's polar map with the circle quotient on the slice.** At a point
`(φ, 0)` whose image under the polar map lies in the source of `Ψ`, let `q` be the Hadamard
quotient of `u p = dg_p (ξ p.1, 0)` along `g p = Ψ (discBundlePolar Q k p)`, for the fundamental
vector field `ξ` of `circleLieGenerator` on the frames. For `w` tangent to the frames at `φ` and
`a t : ℝ`, the vector `dg_{(φ, 0)} (w, a) + t • q (φ, 0)` is zero if and only if `a = 0`,
`t = 0` and `w` is a real multiple of `ξ φ`. -/
theorem mfderiv_comp_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : discBundlePolar Q k (φ, 0) ∈ Ψ.source) {w : TangentSpace (IB.prod (𝓡 1)) φ}
    {a t : ℝ} :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) (φ, 0) (w, a) +
        t • hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
          (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
            (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0)) (φ, 0) = 0 ↔
      a = 0 ∧ t = 0 ∧ ∃ c : ℝ, w = c • rightFundamentalVectorField (IB.prod (𝓡 1))
        circleLieGenerator φ := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    mdifferentiableAt_discBundlePolar IB (by simp)
  have hΨ := Ψ.isLocalDiffeomorphAt _ _ _ hφ
  have hinj : Function.Injective
      (mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Ψ (discBundlePolar Q k (φ, 0))) :=
    (hΨ.isInvertible_mfderiv (by simp)).injective
  have hcomp : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p))
      (φ, 0) (w, a) = mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Ψ (discBundlePolar Q k (φ, 0))
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k) (φ, 0) (w, a)) :=
    mfderiv_comp_apply (φ, 0) (hΨ.mdifferentiableAt (by simp)) hpolar _
  rw [hadamardQuotient_mfderiv_rightFundamentalVectorField_zero hφ,
    ← mfderiv_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff]
  -- name the two derivatives on `(w, a)`, so that `rw` does not look inside the pair
  set X := mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
    (discBundlePolar Q k) (φ, 0) (w, a)
  set Y := mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) (φ, 0) (w, a)
  rw [hcomp, ← _root_.map_smul, ← map_add]
  exact hinj.eq_iff' (map_zero _)

/-- **The derivative of the tube's polar map with the circle quotient is onto on the slice.** At a
point `(φ, 0)` whose image under the polar map lies in the source of `Ψ`, let `q` be the Hadamard
quotient of `u p = dg_p (ξ p.1, 0)` along `g p = Ψ (discBundlePolar Q k p)`, for the fundamental
vector field `ξ` of `circleLieGenerator` on the frames. Then the map `(v, t) ↦ dg_{(φ, 0)} v +
t • q (φ, 0)`, from the tangent space of `S × ℝ` at `(φ, 0)` times `ℝ` to the tangent space of
`M` at `g (φ, 0)`, is surjective. -/
theorem surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient_zero [FiniteDimensional ℝ E]
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)}
    (hφ : discBundlePolar Q k (φ, 0) ∈ Ψ.source) :
    Function.Surjective
      ((mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) (φ, 0)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
            (fun p ↦ Ψ (discBundlePolar Q k p))
            (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
              (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
            (φ, 0)))) := by
  let L := ((mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p))
    (φ, 0)).coprod (ContinuousLinearMap.toSpanSingleton ℝ
      (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
        (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
          (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
        (φ, 0)))).toLinearMap
  -- the circle direction `((ξ φ, 0), 0)`, which spans the kernel
  let x₀ : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, (0 : ℝ)) × ℝ :=
    (((rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ, (0 : ℝ)) :
      TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, (0 : ℝ))), 0)
  have hx₀ : x₀ ∈ LinearMap.ker L :=
    (mfderiv_comp_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff hφ).2
      ⟨rfl, rfl, 1, (one_smul ℝ _).symm⟩
  have hker : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
    refine finrank_le_one ⟨x₀, hx₀⟩ fun ⟨⟨⟨w, a⟩, t⟩, hx⟩ ↦ ?_
    obtain ⟨rfl, rfl, c, rfl⟩ :=
      (mfderiv_comp_discBundlePolar_add_smul_hadamardQuotient_eq_zero_iff hφ).1 hx
    exact ⟨c, Subtype.ext (Prod.ext (Prod.ext rfl (smul_zero c)) (smul_zero c))⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_prod, TauCeti.finrank_tangentSpace,
    finrank_prod_eq_finrank_of_mem_source hφ, Module.finrank_self] at hrank
  have hle := Submodule.finrank_le (LinearMap.range L)
  rw [TauCeti.finrank_tangentSpace] at hle
  have hL' : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ E :=
    le_antisymm hle (by omega)
  exact LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (hL'.trans (TauCeti.finrank_tangentSpace _).symm))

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

/-- **The tube's polar map with the circle quotient is continuous on total spaces.** On the open
set of the `p` of `S × ℝ` with `π k r² < 1` whose image under the polar map lies in the source of
`Ψ`, let `q` be the Hadamard quotient of `u p = dg_p (ξ p.1, 0)` along
`g p = Ψ (discBundlePolar Q k p)`, for the fundamental vector field `ξ` of `circleLieGenerator`
on the frames. Then the family of maps `(v, t) ↦ dg_p v + t • q p`, from the tangent space of
`S × ℝ` at `p` times `ℝ` to the tangent space of `M` at `g p`, is continuous as a map from the
total space of the product of the tangent bundle of `S × ℝ` with the trivial line bundle to the
tangent bundle of `M`, over that open set. -/
theorem continuousOn_totalSpaceMk_mfderiv_coprod_toSpanSingleton_hadamardQuotient :
    ContinuousOn
      (fun v : TotalSpace (((EB × EuclideanSpace ℝ (Fin 1)) × ℝ) × ℝ)
          ((fun p ↦ TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) ×ᵇ
            Trivial (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
              ℝ) ↦
        TotalSpace.mk' E (Ψ (discBundlePolar Q k v.proj))
          ((mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p))
              v.proj).coprod
            (ContinuousLinearMap.toSpanSingleton ℝ
              (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
                (fun p ↦ Ψ (discBundlePolar Q k p))
                (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
                  (fun p ↦ Ψ (discBundlePolar Q k p)) p
                  (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
                v.proj)) v.snd))
      (TotalSpace.proj ⁻¹' ({p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source)) := by
  have hW := isOpen_inter_preimage_discBundlePolar IB Ψ.open_source (Q := Q) (k := k)
  -- the two components of a vector of the product bundle, as maps of total spaces
  have hdiag := (FiberBundle.Prod.isInducing_diag ((EB × EuclideanSpace ℝ (Fin 1)) × ℝ)
    (fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
      TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) ℝ
    (Trivial (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      ℝ)).continuous
  refine fun v hv ↦ ContinuousAt.continuousWithinAt ?_
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]
  refine ContinuousAt.add_totalSpace ℝ ?_ ?_
  · -- the tangent map of `g`, composed with the first component; `tangentMap` is by
    -- definition the map `⟨p, w⟩ ↦ ⟨g p, dg_p w⟩`
    exact ((contMDiffAt_comp_discBundlePolar hv.1 hv.2).continuousAt_tangentMap
      (x₀ := ⟨v.proj, v.snd.1⟩) (by simp)).comp_of_eq hdiag.fst.continuousAt rfl
  · -- the second component times the Hadamard quotient, composed with the projection
    have hq := (contMDiffOn_hadamardQuotient_mfderiv_rightFundamentalVectorField
      (Ψ := Ψ)).continuousOn.continuousAt (hW.mem_nhds hv)
    have ht := (Trivial.homeomorphProd _ ℝ).continuous.snd.comp hdiag.snd
    exact ht.continuousAt.smul_totalSpace (hq.comp (FiberBundle.continuous_proj _ _).continuousAt)

omit [CompleteSpace E] in
/-- **The derivative of the tube's polar map with the circle quotient is onto.** Under the
hypotheses of `surjective_mfderiv_tubePolarMap`, let `q` be the Hadamard quotient of
`u p = dg_p (ξ p.1, 0)` along `g p = Ψ (discBundlePolar Q k p)`, for the fundamental vector
field `ξ` of `circleLieGenerator` on the frames. At every point `p` of `polarQuotientOpens`,
the slice `r = 0` included, the map `(v, t) ↦ dg_p v + t • q p` from the tangent space of
`S × ℝ` at `p` times `ℝ` to the tangent space of `M` at `g p` is surjective. -/
theorem surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient [FiniteDimensional ℝ E]
    {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1} (hk : k ≠ 0)
    (hαQ : IsCircleConnectionForm αQ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ) (hτ : SmoothTwoForm.IsNondegenerate τ)
    {σ : SmoothTwoForm I M}
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {s : Π x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0) :
    Function.Surjective
      ((mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (hadamardQuotient (IB.prod (𝓡 1)) E (V := TangentSpace I)
            (fun p ↦ Ψ (discBundlePolar Q k p))
            (fun p ↦ mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p
              (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, 0))
            p))) := by
  have hsrc := (mem_polarQuotientOpens.1 p.property).2.1
  by_cases hr : p.val.2 = 0
  · -- On the slice, `r = 0`, so `p` is a point `(φ, 0)`.
    obtain ⟨⟨φ, r⟩, hp⟩ := p
    obtain rfl : r = 0 := hr
    exact surjective_mfderiv_coprod_toSpanSingleton_hadamardQuotient_zero hsrc
  · -- Off the slice, the derivative of the polar map is already onto.
    intro v
    obtain ⟨w, hw⟩ := surjective_mfderiv_tubePolarMap hk hαQ hcurv hτ hΨ hs h0 hr v
    refine ⟨(w, 0), ?_⟩
    have hg : ⇑(tubePolarMap Ψ hs h0) = (fun p ↦ Ψ (discBundlePolar Q k p)) ∘ Subtype.val :=
      funext tubePolarMap_apply
    rw [← hw, ContinuousLinearMap.coprod_apply, map_zero, add_zero, hg,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply]

end PowerBundle

end SymplecticGeometry

end

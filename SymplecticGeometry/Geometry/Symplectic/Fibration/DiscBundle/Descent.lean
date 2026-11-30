/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Carrying a function near the slice `r = 0` of `S × ℝ` to a manifold

Let `S` be the bundle of unitary frames of the complex line bundle `PowerBundle Q k` over a
compact base, and `Ψ` a partial diffeomorphism from the disc bundle `discBundleOpens Q k` to a
Hausdorff manifold `M`. A function `g₀` on `S × ℝ` that is smooth on a band `|r| < r₂`, on which
the polar map `discBundlePolar Q k` is defined and lands in the source of `Ψ`, gives a function
`h` on `M` with `h (Ψ (discBundlePolar Q k (φ, r))) = g₀ (φ, r)` for `0 < r ≤ r₂ / 4`, smooth off
the image under `Ψ` of the zero section and with topological support in the target of `Ψ`
(`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`).

The function `h` is `χ(r) g₀(φ, r)` at the image under `Ψ` of the nonzero vector with polar
coordinates `(φ, r)` (`Bundle.sphereScalePartialDiffeomorph`), for a cut-off `χ` built from
`Real.smoothTransition`, equal to `1` up to `r₂ / 4` and to `0` from `r₂ / 2` on, and `0`
elsewhere. Its support lies in the compact image of the band `0 ≤ r ≤ r₂ / 2`. This is the
descent step in the proof of Lemma 7 of Giroux's Section A.

## Main results

* `SymplecticGeometry.PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`:
  the descent of a function near the slice.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof
  of Lemma 7.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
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
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-- **The descent of a function near the slice.** Over a compact base and for a Hausdorff `M`,
let `g₀` be a function on `S × ℝ`, smooth on a band `|r| < r₂` on which `π k r² < 1` and the
polar map lands in the source of `Ψ`. Then there is a function `h` on `M`, smooth off the image
under `Ψ` of the zero section, with topological support in the target of `Ψ`, such that
`h (Ψ (discBundlePolar Q k (φ, r))) = g₀ (φ, r)` for `0 < r ≤ r₂ / 4`. -/
theorem exists_tsupport_subset_target_and_apply_discBundlePolar_eq [CompactSpace B]
    [T2Space M] {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hband : ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
      |p.2| < r₂ → π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ Ψ.source)
    {g₀ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ → ℝ}
    (hg₀ : ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g₀ {p | |p.2| < r₂}) :
    ∃ h : M → ℝ, tsupport h ⊆ Ψ.target ∧
      ContMDiffOn I 𝓘(ℝ) ∞ h {x | ∀ b, Ψ (discBundleZeroSection IB Q k b) ≠ x} ∧
      ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        0 < p.2 → p.2 ≤ r₂ / 4 → h (Ψ (discBundlePolar Q k p)) = g₀ p := by
  classical
  -- The function is `χ(r) g₀(φ, r)` at the image under `Ψ` of the nonzero vector `r • φ 1` of
  -- norm `r < r₂`, and `0` elsewhere, for a cut-off `χ` equal to `1` up to `r₂ / 4` and to `0`
  -- from `r₂ / 2` on.
  set Φs := Bundle.sphereScalePartialDiffeomorph (PowerModel k) (PowerBundle Q k) IB ∞
  -- The vector of `PowerBundle Q k` that a point of the disc bundle is.
  set vec : discBundleOpens Q k → TotalSpace (PowerModel k) (PowerBundle Q k) :=
    fun y ↦ (ManifoldTotalSpace.homeomorph _ _).symm y.val with hvec
  -- The polar coordinates of `Ψ.symm x`, and the cut-off.
  set w : M → _ × ℝ := fun x ↦ Φs.toPartialEquiv.symm (vec (Ψ.toPartialEquiv.symm x)) with hw
  have hΦt (v : TotalSpace (PowerModel k) (PowerBundle Q k)) : v ∈ Φs.target ↔ v.snd ≠ 0 := by
    simp [Φs, mem_zeroSectionCompl]
  have hΦ2 (v : TotalSpace (PowerModel k) (PowerBundle Q k)) :
      (Φs.toPartialEquiv.symm v).2 = ‖v.snd‖ := by
    simp [Φs]
  set χ : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r₂ / 2 - r) / (r₂ / 4)) with hχ
  set N : Set (discBundleOpens Q k) := vec ⁻¹' (zeroSectionCompl _ _ ∩ {v | ‖v.snd‖ < r₂})
  set T : Set M := Ψ.target ∩ Ψ.toPartialEquiv.symm ⁻¹' N
  have hvec_polar (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (hk : π * k * p.2 ^ 2 < 1) : vec (discBundlePolar Q k p) = Bundle.sphereScale p := by
    rw [hvec]
    dsimp only
    rw [val_discBundlePolar hk, Homeomorph.symm_apply_apply]
  -- The polar coordinates invert the polar map off the zero section, on both sides.
  have hpolar (y : discBundleOpens Q k) (hy : (vec y).snd ≠ 0) :
      discBundlePolar Q k (Φs.toPartialEquiv.symm (vec y)) = y :=
    discBundlePolar_sphereScalePartialDiffeomorph_symm IB y hy
  have hpolar' (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (hp : 0 < p.2) (hk : π * k * p.2 ^ 2 < 1) :
      Φs.toPartialEquiv.symm (vec (discBundlePolar Q k p)) = p :=
    sphereScalePartialDiffeomorph_symm_discBundlePolar IB hp hk
  -- A point `Ψ (discBundlePolar Q k p)` with `0 < |p.2| < r₂` lies in `T`.
  have hmemT (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (hp : |p.2| < r₂) (hp0 : p.2 ≠ 0) : Ψ (discBundlePolar Q k p) ∈ T := by
    refine ⟨Ψ.map_source (hband p hp).2, ?_⟩
    rw [mem_preimage, Ψ.toPartialEquiv.left_inv (hband p hp).2, mem_preimage,
      hvec_polar p (hband p hp).1]
    exact ⟨mem_zeroSectionCompl.2 ((Bundle.sphereScale_snd_eq_zero_iff p).not.2 hp0),
      by rw [mem_ofPred_eq, Bundle.norm_sphereScale]; exact hp⟩
  -- The compact image `K` of the closed band `0 ≤ r ≤ r₂ / 2` under `Ψ ∘ discBundlePolar Q k`.
  set K : Set M := (fun p ↦ Ψ (discBundlePolar Q k p)) '' (univ ×ˢ Icc 0 (r₂ / 2))
  have hsub : univ ×ˢ Icc 0 (r₂ / 2) ⊆
      {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
        |p.2| < r₂} := fun p hp ↦ by
    rw [mem_ofPred_eq, abs_of_nonneg hp.2.1]
    linarith [hp.2.2]
  have hKc : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((Ψ.contMDiffOn.comp ((contMDiffOn_discBundlePolar IB Q k).mono
      fun p hp ↦ (hband p (hsub hp)).1) fun p hp ↦ (hband p (hsub hp)).2).continuousOn)
  have hKT : K ⊆ Ψ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact Ψ.map_source (hband p (hsub hp)).2
  -- The support of the function lies in `K`.
  have hsupp : Function.support (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) ⊆ K := by
    intro x hx
    obtain ⟨hxT, hx⟩ := Set.indicator_apply_ne_zero.1 hx
    have hχx : χ (w x).2 ≠ 0 := left_ne_zero_of_mul hx
    have hw2 : (w x).2 = ‖(vec (Ψ.toPartialEquiv.symm x)).snd‖ := hΦ2 _
    have hlt : (w x).2 < r₂ / 2 := by
      by_contra hle
      refine hχx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
      · linarith [not_lt.1 hle]
      · positivity
    refine ⟨w x, ⟨mem_univ _, by rw [hw2]; exact norm_nonneg _, hlt.le⟩, ?_⟩
    dsimp only
    rw [hpolar _ (mem_zeroSectionCompl.1 hxT.2.1), Ψ.toPartialEquiv.right_inv hxT.1]
  have htK : tsupport (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) ⊆ K :=
    closure_minimal hsupp hKc.isClosed
  refine ⟨T.indicator fun x ↦ χ (w x).2 * g₀ (w x), htK.trans hKT, fun x hx ↦ ?_,
    fun p hp hp4 ↦ ?_⟩
  swap
  · -- Where `0 < r ≤ r₂ / 4`, the cut-off is `1`.
    have hp' : |p.2| < r₂ := by rw [abs_of_pos hp]; linarith
    rw [indicator_of_mem (hmemT p hp' hp.ne'), hw]
    dsimp only
    rw [Ψ.toPartialEquiv.left_inv (hband p hp').2, hpolar' p hp (hband p hp').1, hχ]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hxT : x ∈ T
  · -- On the open set `T`, the function is `χ (w x).2 * g₀ (w x)`, which is smooth.
    have hTo : IsOpen T := Ψ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (((isOpen_zeroSectionCompl _ _).inter (isOpen_lt
        (ContinuousFiberNorm.continuous_norm (F := PowerModel k) (E := PowerBundle Q k))
        continuous_const)).preimage
          ((ManifoldTotalSpace.homeomorph _ _).symm.continuous.comp continuous_subtypeVal))
    have hwT : ContMDiffOn I ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ∞ w T :=
      Φs.symm.contMDiffOn.comp
        (((ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ _ _ IB).comp
          contMDiff_subtypeVal).comp_contMDiffOn (Ψ.symm.contMDiffOn.mono inter_subset_left))
        fun x hx ↦ (hΦt _).2 (mem_zeroSectionCompl.1 hx.2.1)
    have hχs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ χ :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const _)).contMDiff
    have hFT : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ χ (w x).2 * g₀ (w x)) T :=
      ((hχs.comp contMDiff_snd).comp_contMDiffOn hwT).mul
        (hg₀.comp hwT fun x hx ↦ by
          rw [mem_preimage, mem_ofPred_eq, hw, hΦ2, abs_norm]
          exact hx.2.2)
    refine (hFT.contMDiffAt (hTo.mem_nhds hxT)).congr_of_eventuallyEq ?_
    filter_upwards [hTo.mem_nhds hxT] with y hy using indicator_of_mem hy _
  · -- Off `T`, a point off the image of the zero section is not in `K`, which contains the
    -- topological support of the function.
    have hxK : x ∉ K := by
      rintro ⟨p, hp, hpx⟩
      by_cases hp0 : p.2 = 0
      · obtain ⟨φ, r⟩ := p
        obtain rfl : r = 0 := hp0
        have hx0 : Ψ (discBundleZeroSection IB Q k
            ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj) = x := by
          rw [← discBundlePolar_zero IB]
          exact hpx
        exact hx _ hx0
      · exact hxT (hpx ▸ hmemT p (hsub hp) hp0)
    exact contMDiffAt_of_notMem (fun h ↦ hxK (htK h)) ∞

end PowerBundle

end SymplecticGeometry

end

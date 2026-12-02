/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Deriv

/-!
# Carrying a function near the slice `r = 0` of `S × ℝ` to a manifold

Let `S` be the bundle of unitary frames of the complex line bundle `PowerBundle Q k` over a
compact base, and `Ψ` a partial diffeomorphism from the disc bundle `discBundleOpens Q k` to a
Hausdorff manifold `M`. A function `g₀` on `S × ℝ` that is smooth on a band `|r| < r₂`, on which
the polar map `discBundlePolar Q k` is defined and lands in the source of `Ψ`, gives a function
`h` on `M` with `h (Ψ (discBundlePolar Q k (φ, r))) = g₀ (φ, r)` for `0 < r ≤ r₂ / 4`, smooth off
the image under `Ψ` of the zero section and with topological support in the target of `Ψ` and
in the image of the band `0 ≤ r ≤ r₂ / 2` under `Ψ ∘ discBundlePolar Q k`, which is compact;
where `h` does not vanish, it is a number in `[0, 1]` times `g₀ (φ, r)` at such a point with
`0 < r < r₂ / 2`. On the whole band `0 < r < r₂` it is `χ(r) g₀(φ, r)` for a smooth `χ` with
values in `[0, 1]`, equal to `1` up to `r₂ / 4` and to `0` from `r₂ / 2` on, with
`|χ'| ≤ 8 / r₂` (`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`).

The function `h` is `χ(r) g₀(φ, r)` at the image under `Ψ` of the point of the disc bundle
with polar coordinates `(φ, r)` (`PowerBundle.discBundlePolarPartialDiffeomorph`), for a
cut-off `χ` built from `Real.smoothTransition`, equal to `1` up to `r₂ / 4` and to `0` from
`r₂ / 2` on, and `0` elsewhere. Its support lies in the compact image of the band
`0 ≤ r ≤ r₂ / 2`. This is the descent step in the proof of Lemma 7 of Giroux's Section A.

When the zero section lies in the source of `Ψ`, compactness of the base gives, for every
neighbourhood `U` of its image under `Ψ`, a band `|r| < δ` that satisfies the hypothesis on the
band and that `Ψ ∘ discBundlePolar Q k` sends into `U`
(`PowerBundle.exists_pos_comp_discBundlePolar_mem_of_mem_nhdsSet`). With `r₂ ≤ δ`, every point
where `h` does not vanish then lies in `U`.

## Main results

* `SymplecticGeometry.PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`:
  the descent of a function near the slice.
* `SymplecticGeometry.PowerBundle.exists_pos_comp_discBundlePolar_mem_of_mem_nhdsSet`: a thin
  band around the slice is sent into any neighbourhood of the image of the zero section.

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

/-- **A thin band lands in a neighbourhood of the image of the zero section.** Over a compact
base, let the zero section of the disc bundle lie in the source of `Ψ`. Then for every
neighbourhood `U` of its image under `Ψ` there is `δ > 0` such that each point `(φ, r)` of
`S × ℝ` with `|r| < δ` has `π k r² < 1` and is sent by the polar map into the source of `Ψ`, and
from there by `Ψ` into `U`. -/
theorem exists_pos_comp_discBundlePolar_mem_of_mem_nhdsSet [CompactSpace B]
    (hΨ : ∀ b, discBundleZeroSection IB Q k b ∈ Ψ.source) {U : Set M}
    (hU : U ∈ nhdsSet (range fun b ↦ Ψ (discBundleZeroSection IB Q k b))) :
    ∃ δ, 0 < δ ∧
      ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        |p.2| < δ → π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ Ψ.source ∧
          Ψ (discBundlePolar Q k p) ∈ U := by
  -- The points of the source of `Ψ` that `Ψ` sends into `U` form a neighbourhood of the zero
  -- section.
  have hU' : Ψ.source ∩ Ψ ⁻¹' U ∈ nhdsSet (range (discBundleZeroSection IB Q k)) := by
    rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨b, rfl⟩
    have hb := Ψ.open_source.mem_nhds (hΨ b)
    exact Filter.inter_mem hb <| Ψ.contMDiffOn.continuousOn.continuousAt hb
      (mem_nhdsSet_iff_forall.1 hU _ ⟨b, rfl⟩)
  obtain ⟨δ, hδ, h⟩ := exists_pos_discBundlePolar_mem_of_mem_nhdsSet hU'
  exact ⟨δ, hδ, fun p hp ↦ ⟨(h p hp).1, (h p hp).2.1, (h p hp).2.2⟩⟩

/-- **The descent of a function near the slice.** Over a compact base and for a Hausdorff `M`,
let `g₀` be a function on `S × ℝ`, smooth on a band `|r| < r₂` on which `π k r² < 1` and the
polar map lands in the source of `Ψ`. Then there is a function `h` on `M`, smooth off the image
under `Ψ` of the zero section, with topological support in the target of `Ψ` and in the image
under `Ψ ∘ discBundlePolar Q k` of the band `0 ≤ r ≤ r₂ / 2`, such that
`h (Ψ (discBundlePolar Q k (φ, r))) = g₀ (φ, r)` for `0 < r ≤ r₂ / 4`, and each point `x` with
`h x ≠ 0` is `Ψ (discBundlePolar Q k (φ, r))` for some `(φ, r)` with `0 < r < r₂ / 2`, at which
`h x = a * g₀ (φ, r)` for some `a ∈ [0, 1]`. Moreover there is a smooth `χ : ℝ → ℝ` with values
in `[0, 1]`, equal to `1` on `r ≤ r₂ / 4` and to `0` on `r ≥ r₂ / 2`, with `|χ'| ≤ 8 / r₂`, such
that `h (Ψ (discBundlePolar Q k (φ, r))) = χ r * g₀ (φ, r)` for `0 < r < r₂`. -/
theorem exists_tsupport_subset_target_and_apply_discBundlePolar_eq [CompactSpace B]
    [T2Space M] {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hband : ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
      |p.2| < r₂ → π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ Ψ.source)
    {g₀ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ → ℝ}
    (hg₀ : ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g₀ {p | |p.2| < r₂}) :
    ∃ h : M → ℝ, tsupport h ⊆ Ψ.target ∧
      tsupport h ⊆ (fun p ↦ Ψ (discBundlePolar Q k p)) '' (univ ×ˢ Icc 0 (r₂ / 2)) ∧
      ContMDiffOn I 𝓘(ℝ) ∞ h {x | ∀ b, Ψ (discBundleZeroSection IB Q k b) ≠ x} ∧
      (∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        0 < p.2 → p.2 ≤ r₂ / 4 → h (Ψ (discBundlePolar Q k p)) = g₀ p) ∧
      (∀ x, h x ≠ 0 →
        ∃ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
          0 < p.2 ∧ p.2 < r₂ / 2 ∧ Ψ (discBundlePolar Q k p) = x ∧
            ∃ a ∈ Icc (0 : ℝ) 1, h x = a * g₀ p) ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ r, χ r ∈ Icc (0 : ℝ) 1) ∧ (∀ r ≤ r₂ / 4, χ r = 1) ∧
        (∀ r, r₂ / 2 ≤ r → χ r = 0) ∧ (∀ r, |deriv χ r| ≤ 8 / r₂) ∧
        ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
          0 < p.2 → p.2 < r₂ → h (Ψ (discBundlePolar Q k p)) = χ p.2 * g₀ p := by
  classical
  -- The function is `χ(r) g₀(φ, r)` at the image under `Ψ` of the nonzero vector `r • φ 1` of
  -- norm `r < r₂`, and `0` elsewhere, for a cut-off `χ` equal to `1` up to `r₂ / 4` and to `0`
  -- from `r₂ / 2` on.
  -- The polar coordinates on the disc bundle.
  set P := discBundlePolarPartialDiffeomorph IB Q k
  have hPs (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
      p ∈ P.source ↔ 0 < p.2 ∧ π * k * p.2 ^ 2 < 1 := by
    rw [discBundlePolarPartialDiffeomorph_source]
    exact Iff.rfl
  -- The polar coordinates of `Ψ.symm x`, and the cut-off.
  set w : M → _ × ℝ := fun x ↦ P.toPartialEquiv.symm (Ψ.toPartialEquiv.symm x) with hw
  set χ : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r₂ / 2 - r) / (r₂ / 4))
  set N : Set (discBundleOpens Q k) := P.target ∩ P.toPartialEquiv.symm ⁻¹' {p | p.2 < r₂}
  set T : Set M := Ψ.target ∩ Ψ.toPartialEquiv.symm ⁻¹' N
  -- A point `Ψ (discBundlePolar Q k p)` with `0 < p.2 < r₂` lies in `T`.
  have hmemT (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (hp0 : 0 < p.2) (hp : p.2 < r₂) : Ψ (discBundlePolar Q k p) ∈ T := by
    have hp' : |p.2| < r₂ := by rwa [abs_of_pos hp0]
    have hPp : p ∈ P.source := (hPs p).2 ⟨hp0, (hband p hp').1⟩
    refine ⟨Ψ.map_source (hband p hp').2, ?_⟩
    rw [mem_preimage, Ψ.toPartialEquiv.left_inv (hband p hp').2,
      ← coe_discBundlePolarPartialDiffeomorph IB]
    exact ⟨P.map_source hPp, by rw [mem_preimage, P.toPartialEquiv.left_inv hPp]; exact hp⟩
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
  -- Where the function does not vanish, it is `χ(r) g₀(φ, r)` at `Ψ (discBundlePolar Q k (φ, r))`
  -- with `0 < r < r₂ / 2`, and `0 ≤ χ ≤ 1`.
  have hnz : ∀ x, (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) x ≠ 0 →
      ∃ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        0 < p.2 ∧ p.2 < r₂ / 2 ∧ Ψ (discBundlePolar Q k p) = x ∧
          ∃ a ∈ Icc (0 : ℝ) 1, (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) x = a * g₀ p := by
    intro x hx
    obtain ⟨hxT, hx⟩ := Set.indicator_apply_ne_zero.1 hx
    have hχx : χ (w x).2 ≠ 0 := left_ne_zero_of_mul hx
    have hlt : (w x).2 < r₂ / 2 := by
      by_contra hle
      refine hχx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
      · linarith [not_lt.1 hle]
      · positivity
    refine ⟨w x, ((hPs _).1 (P.map_target hxT.2.1)).1, hlt, ?_, χ (w x).2,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, indicator_of_mem hxT _⟩
    rw [← coe_discBundlePolarPartialDiffeomorph IB, P.toPartialEquiv.right_inv hxT.2.1,
      Ψ.toPartialEquiv.right_inv hxT.1]
  -- The support of the function lies in `K`.
  have hsupp : Function.support (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) ⊆ K := by
    intro x hx
    obtain ⟨p, hp0, hlt, hpx, -⟩ := hnz x hx
    exact ⟨p, ⟨mem_univ _, hp0.le, hlt.le⟩, hpx⟩
  have htK : tsupport (T.indicator fun x ↦ χ (w x).2 * g₀ (w x)) ⊆ K :=
    closure_minimal hsupp hKc.isClosed
  -- The cut-off is smooth, with values in `[0, 1]`, equal to `1` up to `r₂ / 4` and to `0` from
  -- `r₂ / 2` on, and its derivative is at most `2 / (r₂ / 4) = 8 / r₂` in absolute value.
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ1 (r : ℝ) (hr : r ≤ r₂ / 4) : χ r = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hχ0 (r : ℝ) (hr : r₂ / 2 ≤ r) : χ r = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hχd (r : ℝ) : |deriv χ r| ≤ 8 / r₂ := by
    refine (Real.smoothTransition.abs_deriv_comp_const_sub_div_le _ _ r).trans_eq ?_
    rw [abs_of_pos (by positivity)]
    field_simp
    norm_num
  -- At `Ψ (discBundlePolar Q k (φ, r))` with `0 < r < r₂`, the function is `χ(r) g₀(φ, r)`.
  have hval (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (hp : 0 < p.2) (hp2 : p.2 < r₂) :
      T.indicator (fun x ↦ χ (w x).2 * g₀ (w x)) (Ψ (discBundlePolar Q k p)) =
        χ p.2 * g₀ p := by
    have hp' : |p.2| < r₂ := by rwa [abs_of_pos hp]
    rw [indicator_of_mem (hmemT p hp hp2), hw]
    dsimp only
    rw [Ψ.toPartialEquiv.left_inv (hband p hp').2, ← coe_discBundlePolarPartialDiffeomorph IB,
      P.toPartialEquiv.left_inv ((hPs p).2 ⟨hp, (hband p hp').1⟩)]
  refine ⟨T.indicator fun x ↦ χ (w x).2 * g₀ (w x), htK.trans hKT, htK, fun x hx ↦ ?_,
    fun p hp hp4 ↦ by rw [hval p hp (by linarith), hχ1 _ hp4, one_mul], hnz, χ, hχs,
    fun r ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hχ1, hχ0, hχd,
    hval⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hxT : x ∈ T
  · -- On the open set `T`, the function is `χ (w x).2 * g₀ (w x)`, which is smooth.
    have hTo : IsOpen T := Ψ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (P.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
        (isOpen_lt continuous_snd continuous_const))
    have hwT : ContMDiffOn I ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ∞ w T :=
      P.symm.contMDiffOn.comp (Ψ.symm.contMDiffOn.mono inter_subset_left) fun _ hx ↦ hx.2.1
    have hFT : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ χ (w x).2 * g₀ (w x)) T :=
      ((hχs.contMDiff.comp contMDiff_snd).comp_contMDiffOn hwT).mul
        (hg₀.comp hwT fun x hx ↦ by
          rw [mem_preimage, mem_ofPred_eq, abs_of_pos ((hPs _).1 (P.map_target hx.2.1)).1]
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
      · exact hxT (hpx ▸ hmemT p (lt_of_le_of_ne hp.2.1 (Ne.symm hp0))
          (by linarith [hp.2.2]))
    exact contMDiffAt_of_notMem (fun h ↦ hxK (htK h)) ∞

end PowerBundle

end SymplecticGeometry

end

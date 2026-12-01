/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarQuotient
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Primitive
import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Descent
public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm

/-!
# The primitives along the tube in polar coordinates, Lemma 7, and the corrected Liouville field

Let `Ψ` be a partial diffeomorphism from the disc bundle `PowerBundle.discBundleOpens Q k` to a
manifold `M`, such as the tube of
`SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet`, and `s` a smooth
section of a vector bundle `V → M` that vanishes on the image of the zero section under `Ψ`.
Along `g = Ψ ∘ discBundlePolar Q k` on the space `S × ℝ` of frames and radii, `s ∘ g = r • ŝ` for
the Hadamard quotient `ŝ` (`Liouville/PolarQuotient.lean`). This file fixes the open set of
`S × ℝ` on which the difference of the primitive of Giroux's Section A and the model primitive
is studied, and defines that difference.

The open set `PowerBundle.polarQuotientOpens Ψ hs h0` consists of the `(φ, r)` with `π k r² < 1`,
whose image under the polar map lies in the source of `Ψ`, and where `ŝ` does not vanish. On it,
`g` is a smooth map (`PowerBundle.tubePolarMap`) and `ŝ` a smooth section along it. It contains
the point `(φ, 0)` of the slice `r = 0` exactly when `ŝ (φ, 0) ≠ 0` and the zero vector lies in
the source of `Ψ`; over a compact base, if this holds on the whole slice and the source of `Ψ`
contains the vectors of norm less than some `r₀ > 0`, then it contains a band `|r| < r₁`.
For the tube around the zero set of a transverse section, the hypothesis on the slice is given
by `exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero_of_transverse`.

For `V = PowerBundle P k`, a circle connection form `α` on `P` and a circle connection form `αQ`
on `Q`, the one-form `PowerBundle.polarPrimitiveDifference` on that open set is `λ̂ - λ₀`, where
`λ̂` is the primitive `zeroSetPrimitive` of the pulled-back connection form `g^* α` and of `ŝ`,
smooth on the whole open set, including the slice `r = 0`, and `λ₀` is the restriction of the
model primitive `spherePrimitive k hαQ`. Where `r ≠ 0`, the section `s` does not vanish at `g p`
and `λ̂` is the pull-back of `zeroSetPrimitive α k hα hs` along `g`
(`SymplecticGeometry.zeroSetPrimitive_apply_mfderiv`), which gives
`PowerBundle.polarPrimitiveDifference_apply_of_ne_zero`.

If moreover `Ψ` is symplectic on its source from the model form `modelForm k τ _` to a two-form
`σ` on `M`, where `α` has curvature `-(2π) σ` and `k F_{αQ} = -(2π k) τ`, then the difference is
closed (`PowerBundle.isClosed_polarPrimitiveDifference`), on the slice `r = 0` too. Indeed `dλ̂`
is `g^* σ` (`SymplecticGeometry.mextDeriv_zeroSetPrimitive`, for the curvature of the pulled-back
connection form, `SymplecticGeometry.IsCircleConnectionForm.curvature_mpullback_pullbackLift`),
and `dλ₀` is the pull-back of the model form along the polar coordinates
(`PowerBundle.mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive`), which on
`polarQuotientOpens` is `g^* σ` as well, since there the polar map is `Bundle.sphereScale` and
`Ψ` carries the model form to `σ`
(`PowerBundle.mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive`).

When `polarQuotientOpens` contains the whole slice `r = 0`, the map `φ ↦ (φ, 0)` is a smooth
embedding `PowerBundle.polarZeroSlice` of `S` into it. For `Q = f *ᵖ P` and `αQ = f^* α`, along a
smooth map `f` into `M`, and when the Hadamard quotient at `(φ, 0)` is a positive multiple of the
first vector of the frame `φ`, as it is for the tube of a transverse section, `λ̂` and `λ₀` both
restrict on the slice to `-(2πk)⁻¹ A_S`, for the connection form `A_S` of `S`
(`SymplecticGeometry.zeroSetPrimitive_apply_mfderiv_eq_sphereConnectionForm` and
`PowerBundle.mpullback_prodMk_zero_spherePrimitive`), so the pull-back of the difference along the
slice is zero. It is a zero pull-back, not a pointwise zero: at `r = 0` the difference may still
be nonzero on the radial direction.

Over a compact Hausdorff base, the closed form `λ̂ - λ₀`, with its zero pull-back to the slice,
is then the differential of a function `g₀` on a band `|r| < r₂` of `S × ℝ` inside
`polarQuotientOpens` (`PowerBundle.exists_pos_mfderiv_eq_polarPrimitiveDifference`), by the
relative Poincaré lemma near the slice,
`TauCeti.SmoothEmbedding.exists_pos_mfderiv_eq_of_mpullback_eq_zero`, which also makes `g₀`
vanish on the slice. Since `g₀` is smooth on the band, it is `O(r)` on each compact band
`|r| ≤ r₃` with `r₃ < r₂`, and so is its derivative along the fundamental vector field of the
circle action on `S`, by Hadamard's lemma (`IsCompact.exists_forall_norm_le_mul_abs_snd` and
`IsCompact.exists_forall_norm_mvfderiv_le_mul_abs_snd`).

Giroux's Lemma 7, `PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`, follows.
The function `g₀` is cut off near `r = r₂ / 2` and carried to `M` through the polar coordinates
and `Ψ` (`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`, in
`Fibration/DiscBundle/Descent.lean`). The result `h` is smooth where `s` does not vanish, since
`s` vanishes on the image of the zero section, and its topological support lies in the target of
`Ψ`. For `0 < r < r₂ / 4`, `h ∘ Ψ ∘ discBundlePolar Q k` is `g₀` near `(φ, r)`, so along
`tubePolarMap` the differential of `h` is `λ̂ - λ₀`, and the pull-back of
`zeroSetPrimitive α k hα hs` minus `dh` is the model primitive `λ₀` there.

Giroux states Lemma 7 for a primitive of the symplectic form on the complement of a symplectic
hypersurface and a tubular neighbourhood of it. Here it is stated for the primitive
`zeroSetPrimitive` given by the section `s` and for the tube `Ψ`, which is the case his
Proposition 5 uses; the exact form `dh` is written through the differential `mfderiv` of `h`,
evaluated along `tubePolarMap`.

Where `σ` is nondegenerate off the zero set of `s`, the corrected primitive
`λ' = zeroSetPrimitive α k hα hs - dh` has a Liouville field `X'` on `nonzeroOpens hs`
(`PowerBundle.correctedLiouvilleField`), the field that Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` gives `λ'` for the restriction of `σ`. At a
point `p` of `polarQuotientOpens` with `r ≠ 0` where the pull-back of `λ'` along `g` is `λ₀`, as
Lemma 7 gives on the punctured band `0 < r < r₁`, the field `X'` at `g p` is `dg_p` of the
Liouville field `X₀ = sphereLiouvilleField IB k` of `λ₀`
(`PowerBundle.correctedLiouvilleField_tubePolarMap`): for a nondegenerate `τ`, the form
`dλ₀ = g^* σ` is nondegenerate at `p`, so `dg_p` is injective, hence onto by the dimension count
through `Ψ`
(`PowerBundle.surjective_mfderiv_tubePolarMap`), and `σ(dg_p X₀, dg_p w) = dλ₀(X₀, w) = λ₀(w)`
is `λ'(dg_p w)`. In the area coordinate `t = π r²`, read on `M` through `g`, this gives
`dt(X') = t - 1/k` there (`PowerBundle.mfderiv_correctedLiouvilleField_tubePolarMap`), from the
same identity for `X₀`.

## Main definitions

* `SymplecticGeometry.PowerBundle.polarQuotientOpens`: the open set of `S × ℝ` described above.
* `SymplecticGeometry.PowerBundle.tubePolarMap`: the map `Ψ ∘ discBundlePolar Q k` on it, as a
  smooth map. `SymplecticGeometry.PowerBundle.contMDiffAt_comp_discBundlePolar`: the map
  `p ↦ Ψ (discBundlePolar Q k p)` of `S × ℝ` is smooth wherever `π k r² < 1` and the polar map
  lands in the source of `Ψ`, in particular on that set.
* `SymplecticGeometry.PowerBundle.polarPrimitiveDifference`: the one-form `λ̂ - λ₀` on it.
* `SymplecticGeometry.PowerBundle.polarZeroSlice`: the slice `φ ↦ (φ, 0)` of it, as a smooth
  embedding.
* `SymplecticGeometry.PowerBundle.correctedLiouvilleField`: the Liouville field `X'` of
  `λ' = zeroSetPrimitive α k hα hs - dh` on `nonzeroOpens hs`.

## Main results

* `SymplecticGeometry.PowerBundle.mk_zero_mem_polarQuotientOpens_iff`: the points of the slice
  `r = 0` that it contains, and
  `SymplecticGeometry.PowerBundle.mk_zero_mem_polarQuotientOpens_of_totalSpaceMk_eq_smul_frame`:
  those where the Hadamard quotient is a nonzero real multiple of a unitary frame.
* `SymplecticGeometry.PowerBundle.exists_pos_setOf_abs_lt_subset_polarQuotientOpens`: over a
  compact base, it contains a band `|r| < r₁`.
* `SymplecticGeometry.PowerBundle.contMDiff_hadamardQuotient_tubePolarMap`: the Hadamard quotient
  is a smooth section along `tubePolarMap`.
* `SymplecticGeometry.PowerBundle.polarPrimitiveDifference_apply_of_ne_zero`: where `r ≠ 0`, the
  form is the pull-back of `zeroSetPrimitive α k hα hs` along `tubePolarMap` minus `λ₀`.
* `SymplecticGeometry.PowerBundle.mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive`: for a
  symplectic `Ψ`, the pull-back of `σ` along `tubePolarMap` is the exterior derivative of `λ₀`.
* `SymplecticGeometry.PowerBundle.isClosed_polarPrimitiveDifference`: for a symplectic `Ψ`, the
  form `λ̂ - λ₀` is closed.
* `SymplecticGeometry.PowerBundle.mpullback_polarZeroSlice_polarPrimitiveDifference`: the form
  pulls back to zero along `polarZeroSlice`.
* `SymplecticGeometry.PowerBundle.exists_pos_mfderiv_eq_polarPrimitiveDifference`: over a compact
  base, the form is the differential of a function on a band `|r| < r₂` around the slice, which
  vanishes on the slice and is `O(r)`, as is its derivative along the circle of the frame.
* `SymplecticGeometry.PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`:
  Giroux's Lemma 7, near the zero set of `s`.
* `SymplecticGeometry.PowerBundle.isLiouvilleVectorField_correctedLiouvilleField`: when the
  curvature of `α` is `-(2π) σ`, the field `X'` is a Liouville field of the restriction of `σ`.
* `SymplecticGeometry.PowerBundle.finrank_prod_eq_finrank_of_mem_source`: when `Ψ` has a
  nonempty source, `S × ℝ` and `M` have the same dimension.
* `SymplecticGeometry.PowerBundle.surjective_mfderiv_tubePolarMap`: for a symplectic `Ψ` and a
  nondegenerate `τ`, the differential of `tubePolarMap` is onto where `r ≠ 0`.
* `SymplecticGeometry.PowerBundle.correctedLiouvilleField_tubePolarMap`: where the pull-back of
  `λ'` is `λ₀`, the field `X'` is the image of `X₀` under the differential of `tubePolarMap`;
* `SymplecticGeometry.PowerBundle.mfderiv_correctedLiouvilleField_tubePolarMap`: there
  `dt(X') = t - 1/k` in the area coordinate `t = π r²`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, Lemma 7
  and its proof, and the proof of Proposition 5.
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

/-! ### The open set of polar coordinates where the quotient does not vanish -/

section Opens

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞)
  {s : Π x, V x}

/-- The open set of the points `p = (φ, r)` of `S × ℝ`, for `S` the bundle of unitary frames of
`PowerBundle Q k`, with `π k r² < 1`, whose image under the polar map lies in the source of `Ψ`,
and at which the Hadamard quotient of `p ↦ s (Ψ (discBundlePolar Q k p))` does not vanish. -/
def polarQuotientOpens (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    Opens (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) where
  carrier := {p | π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ Ψ.source ∧
    hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
      (fun p ↦ s (Ψ (discBundlePolar Q k p))) p ≠ 0}
  is_open' := by
    have hA := isOpen_inter_preimage_discBundlePolar IB Ψ.open_source
    have hc := contMDiffOn_hadamardQuotient_discBundlePolar (n := ⊤) Ψ.open_source
      (Ψ.contMDiffOn.of_le (by exact_mod_cast le_rfl)) (hs.of_le (by exact_mod_cast le_rfl)) h0
    refine isOpen_iff_mem_nhds.2 fun p ⟨h1, h2, h3⟩ ↦ ?_
    have hp : p ∈ {p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' Ψ.source := ⟨h1, h2⟩
    filter_upwards [hA.mem_nhds hp, VectorBundle.eventually_ne_zero ℝ
      (hc.continuousOn.continuousAt (hA.mem_nhds hp)) h3] with q hq hq'
    exact ⟨hq.1, hq.2, hq'⟩

variable {Ψ}

/-- Membership in `polarQuotientOpens`. -/
@[simp]
theorem mem_polarQuotientOpens
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0}
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ} :
    p ∈ polarQuotientOpens Ψ hs h0 ↔ π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ Ψ.source ∧
      hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ s (Ψ (discBundlePolar Q k p))) p ≠ 0 :=
  Iff.rfl

/-- A point `(φ, 0)` of the slice `r = 0` lies in `polarQuotientOpens` exactly when the zero
vector under `φ` lies in the source of `Ψ` and the Hadamard quotient does not vanish at
`(φ, 0)`. -/
theorem mk_zero_mem_polarQuotientOpens_iff
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0}
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)} :
    (φ, 0) ∈ polarQuotientOpens Ψ hs h0 ↔
      discBundleZeroSection IB Q k ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj ∈
          Ψ.source ∧
        hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ s (Ψ (discBundlePolar Q k p))) (φ, 0) ≠ 0 := by
  rw [mem_polarQuotientOpens, ← discBundlePolar_zero IB]
  simp

/-- **A band around the slice.** Over a compact base, if the source of `Ψ` contains the vectors
`v` of the disc bundle with `‖v‖ < r₀`, for some `r₀ > 0`, and the Hadamard quotient of
`p ↦ s (Ψ (discBundlePolar Q k p))` does not vanish on the slice `r = 0`, then
`polarQuotientOpens` contains the points `(φ, r)` with `|r| < r₁`, for some `r₁ > 0`. -/
theorem exists_pos_setOf_abs_lt_subset_polarQuotientOpens [CompactSpace B]
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΨ : {x : discBundleOpens Q k |
      ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r₀} ⊆
        Ψ.source)
    (hne : ∀ φ, hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
      (fun p ↦ s (Ψ (discBundlePolar Q k p))) (φ, 0) ≠ 0) :
    ∃ r₁, 0 < r₁ ∧ {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      |p.2| < r₁} ⊆ polarQuotientOpens Ψ hs h0 := by
  obtain ⟨r₁, hr₁, hr₁₀, h⟩ := exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero hr₀
    hΨ (hs.of_le (by simp)) h0 hne
  -- Near `r = 0`, the inequality `π k r² < 1` holds.
  obtain ⟨ε, hε, hεk⟩ := Metric.eventually_nhds_iff.1 <|
    (show Continuous fun r : ℝ ↦ π * k * r ^ 2 by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show π * k * (0 : ℝ) ^ 2 < 1 by simp))
  refine ⟨min r₁ ε, lt_min hr₁ hε, fun p hp ↦ ?_⟩
  have hpk : π * k * p.2 ^ 2 < 1 := hεk (by
    rw [Real.dist_0_eq_abs]
    exact (show |p.2| < min r₁ ε from hp).trans_le (min_le_right _ _))
  refine ⟨hpk, hΨ ?_, h p.1 p.2 ((show |p.2| < min r₁ ε from hp).trans_le (min_le_left _ _))⟩
  rw [mem_ofPred_eq, norm_snd_discBundlePolar, ite_eq_left hpk]
  exact ((show |p.2| < min r₁ ε from hp).trans_le (min_le_left _ _)).trans_le hr₁₀

variable (Ψ) in
/-- The map `p ↦ Ψ (discBundlePolar Q k p)` on `polarQuotientOpens`, as a smooth map. -/
@[expose] def tubePolarMap (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    C^∞⟮(IB.prod (𝓡 1)).prod 𝓘(ℝ), polarQuotientOpens Ψ hs h0; I, M⟯ :=
  ⟨fun p ↦ Ψ (discBundlePolar Q k p),
    (Ψ.contMDiffOn.comp ((contMDiffOn_discBundlePolar IB Q k).mono inter_subset_left)
      fun _ hp ↦ hp.2).comp_contMDiff contMDiff_subtypeVal fun p ↦
      ⟨(mem_polarQuotientOpens.1 p.property).1, (mem_polarQuotientOpens.1 p.property).2.1⟩⟩

@[simp]
theorem tubePolarMap_apply
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0} (p : polarQuotientOpens Ψ hs h0) :
    tubePolarMap Ψ hs h0 p = Ψ (discBundlePolar Q k p) :=
  rfl

/-- The differential of `tubePolarMap` at `p` is that of `p ↦ Ψ (discBundlePolar Q k p)` at the
underlying point of `p`. -/
theorem mfderiv_tubePolarMap_apply
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0} (p : polarQuotientOpens Ψ hs h0)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v =
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (fun p ↦ Ψ (discBundlePolar Q k p)) p.val v := by
  rw [show ⇑(tubePolarMap Ψ hs h0) = (fun p ↦ Ψ (discBundlePolar Q k p)) ∘ Subtype.val from
    funext tubePolarMap_apply]
  exact Manifold.mfderiv_comp_subtype_val_apply v

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- The map `p ↦ Ψ (discBundlePolar Q k p)` is smooth at each point `p = (φ, r)` of `S × ℝ` with
`π k r² < 1` whose image under the polar map lies in the source of `Ψ`. -/
theorem contMDiffAt_comp_discBundlePolar
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) (hΨ : discBundlePolar Q k p ∈ Ψ.source) :
    ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (fun p ↦ Ψ (discBundlePolar Q k p)) p :=
  (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hΨ)).comp p
    (contMDiffAt_discBundlePolar IB hp)

/-- The Hadamard quotient of `p ↦ s (Ψ (discBundlePolar Q k p))`, restricted to
`polarQuotientOpens`, is a smooth section along `tubePolarMap`. -/
theorem contMDiff_hadamardQuotient_tubePolarMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : polarQuotientOpens Ψ hs h0 ↦ TotalSpace.mk' F (tubePolarMap Ψ hs h0 p)
        (hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ s (Ψ (discBundlePolar Q k p))) p)) :=
  (contMDiffOn_hadamardQuotient_discBundlePolar (n := ⊤) Ψ.open_source
      (Ψ.contMDiffOn.of_le (by exact_mod_cast le_rfl)) (hs.of_le (by exact_mod_cast le_rfl))
      h0).comp_contMDiff contMDiff_subtypeVal fun p ↦
      ⟨(mem_polarQuotientOpens.1 p.property).1, (mem_polarQuotientOpens.1 p.property).2.1⟩

/-- Along `tubePolarMap`, the section `s` is the radius times the Hadamard quotient. -/
theorem apply_tubePolarMap_eq_smul
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0) :
    s (tubePolarMap Ψ hs h0 p) = p.val.2 •
      hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ s (Ψ (discBundlePolar Q k p))) p :=
  (smul_hadamardQuotient_discBundlePolar h0 p).symm

variable [IsManifold I ∞ M]
  {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1} in
/-- **The pulled-back symplectic form in polar coordinates.** For `k ≠ 0`, a two-form `τ` on `B`
with `k F_{αQ} = -(2 π k) τ`, and `Ψ` symplectic on its source from the model form
`modelForm k τ _` to a two-form `σ` on `M`, the pull-back of `σ` along `tubePolarMap` is the
restriction to `polarQuotientOpens` of the exterior derivative of `spherePrimitive k hαQ`. -/
theorem mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hαQ : IsCircleConnectionForm αQ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ) {σ : SmoothTwoForm I M}
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    SmoothForm.mpullback (tubePolarMap Ψ hs h0) (tubePolarMap Ψ hs h0).contMDiff σ =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        (mextDerivₗ _ 1 (spherePrimitive k hαQ)) := by
  -- The polar map on `polarQuotientOpens`, with values in the source of `Ψ`.
  let j : polarQuotientOpens Ψ hs h0 → discBundleOpens Q k := fun p ↦ discBundlePolar Q k p
  have hj : ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞ j :=
    (contMDiffOn_discBundlePolar IB Q k).comp_contMDiff contMDiff_subtypeVal
      fun p ↦ (mem_polarQuotientOpens.1 p.property).1
  have hjs (p : polarQuotientOpens Ψ hs h0) : j p ∈ Ψ.source :=
    (mem_polarQuotientOpens.1 p.property).2.1
  -- Followed by the inclusion of the disc bundle, it is the polar map `sphereScale`.
  have hcomp : (Subtype.val : discBundleOpens Q k → _) ∘ j =
      (fun p ↦ ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
        (Bundle.sphereScale p)) ∘ Subtype.val :=
    funext fun p ↦ val_discBundlePolar (mem_polarQuotientOpens.1 p.property).1
  refine (hΨ.mpullback_comp_eq hj hjs (fun p ↦ Ψ.mdifferentiableAt (by simp) (hjs p))
    (tubePolarMap Ψ hs h0).contMDiff).trans ?_
  rw [← mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive hk hαQ hcurv]
  exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ hcomp _

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [IB.Boundaryless] in
/-- **The dimension count of polar coordinates.** If the source of `Ψ` is nonempty, then the
model space `(EB × ℝ¹) × ℝ` of `S × ℝ`, for `S` the bundle of unitary frames of `PowerBundle Q k`,
has the dimension of the model space `E` of `M`. -/
theorem finrank_prod_eq_finrank_of_mem_source [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {x : discBundleOpens Q k} (hx : x ∈ Ψ.source) :
    Module.finrank ℝ ((EB × EuclideanSpace ℝ (Fin 1)) × ℝ) = Module.finrank ℝ E := by
  have hdim : Module.finrank ℝ (EB × PowerModel k) = Module.finrank ℝ E :=
    (Ψ.isLocalDiffeomorphAt _ _ _ hx).finrank_eq (by simp)
  rw [← hdim, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    PowerModel.finrank_real_eq_two k,
    finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1} in
/-- **The differential of the polar map of the tube is onto off the slice.** Under the hypotheses
of `mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive`, if `τ` is nondegenerate, then at each
point `p = (φ, r)` of `polarQuotientOpens` with `r ≠ 0` the differential of `tubePolarMap` is
surjective. -/
theorem surjective_mfderiv_tubePolarMap (hk : k ≠ 0)
    (hαQ : IsCircleConnectionForm αQ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ) (hτ : SmoothTwoForm.IsNondegenerate τ)
    {σ : SmoothTwoForm I M}
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {p : polarQuotientOpens Ψ hs h0}
    (hp : p.val.2 ≠ 0) :
    Function.Surjective (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p) := by
  -- `d λ₀` is nondegenerate at `p` and is the pull-back of `σ`, so the differential is injective.
  have hinj := SmoothTwoForm.injective_mfderiv_of_mpullback_apply_eq (ω₁ := σ)
    ((SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_subtype_val_iff p).2
      (nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive hk hαQ hcurv hp
        (mem_polarQuotientOpens.1 p.property).1.ne (hτ.nondegenerate_bilinFormAt _)))
    (by
      rw [← SmoothForm.coe_mpullback _ (tubePolarMap Ψ hs h0).contMDiff,
        mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive hk hαQ hcurv hΨ hs h0])
  -- The two tangent spaces have the same dimension, through the differential of `Ψ`.
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (mfderiv
    ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p).toLinearMap) ?_).1 hinj
  rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
    finrank_prod_eq_finrank_of_mem_source (mem_polarQuotientOpens.1 p.property).2.1]

variable (Ψ) in
/-- The slice `φ ↦ (φ, 0)` of `polarQuotientOpens`, as a smooth embedding of the bundle `S` of
unitary frames, when the open set contains the whole slice `r = 0`. -/
def polarZeroSlice (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0)
    (hX : ∀ φ, (φ, 0) ∈ polarQuotientOpens Ψ hs h0) :
    SmoothEmbedding (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
      (polarQuotientOpens Ψ hs h0) :=
  (SmoothEmbedding.prodMkLeft _ _ ∞ (0 : ℝ) (by simp)).codRestrict _
    fun φ ↦ by rw [SmoothEmbedding.prodMkLeft_apply]; exact hX φ

@[simp]
theorem coe_polarZeroSlice_apply
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0}
    (hX : ∀ φ, (φ, 0) ∈ polarQuotientOpens Ψ hs h0)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    (polarZeroSlice Ψ hs h0 hX φ : _ × ℝ) = (φ, 0) := by
  rw [polarZeroSlice, SmoothEmbedding.val_codRestrict_apply,
    SmoothEmbedding.prodMkLeft_apply]

theorem val_comp_polarZeroSlice
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0}
    (hX : ∀ φ, (φ, 0) ∈ polarQuotientOpens Ψ hs h0) :
    Subtype.val ∘ polarZeroSlice Ψ hs h0 hX = fun φ ↦ (φ, 0) := by
  rw [polarZeroSlice, SmoothEmbedding.val_comp_codRestrict, SmoothEmbedding.coe_prodMkLeft]

/-- The differential of `polarZeroSlice` sends `w` to the tangent vector `(w, 0)`. -/
theorem mfderiv_polarZeroSlice_apply
    {hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0}
    (hX : ∀ φ, (φ, 0) ∈ polarQuotientOpens Ψ hs h0)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (w : TangentSpace (IB.prod (𝓡 1)) φ) :
    mfderiv (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (polarZeroSlice Ψ hs h0 hX) φ w =
      (w, (0 : ℝ)) := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply, polarZeroSlice,
    SmoothEmbedding.val_comp_codRestrict]
  exact SmoothEmbedding.mfderiv_prodMkLeft_apply _ _ φ w

end Opens

/-! ### The difference of the primitives -/

section Difference

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {αQ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞}
  {s : Π x, PowerBundle P k x}

omit [IsManifold I ∞ M] in
/-- On `polarQuotientOpens`, the Hadamard quotient, moved into `PowerBundle (g *ᵖ P) k` for
`g = tubePolarMap`, does not vanish. -/
theorem mem_nonzeroOpens_hadamardQuotient_tubePolarMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0) :
    p ∈ nonzeroOpens
      (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
        (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
        (contMDiff_hadamardQuotient_tubePolarMap hs h0)) := by
  rw [mem_nonzeroOpens, ← norm_ne_zero_iff]
  exact (AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm _ _ _).trans_ne
    (norm_ne_zero_iff.2 (mem_polarQuotientOpens.1 p.property).2.2)

omit [IsManifold I ∞ M] in
/-- Where the radius does not vanish, `s` does not vanish at the image of a point of
`polarQuotientOpens` under `tubePolarMap`. -/
theorem tubePolarMap_mem_nonzeroOpens
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {p : polarQuotientOpens Ψ hs h0}
    (hp : p.val.2 ≠ 0) : tubePolarMap Ψ hs h0 p ∈ nonzeroOpens hs := by
  rw [mem_nonzeroOpens, apply_tubePolarMap_eq_smul hs h0 p]
  exact smul_ne_zero hp (mem_polarQuotientOpens.1 p.property).2.2

/-- The map from `polarQuotientOpens` to the open subset of it where the moved Hadamard quotient
does not vanish, which is all of it. -/
def toNonzeroOpensHadamardQuotient
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0) :
    nonzeroOpens
      (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
        (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
        (contMDiff_hadamardQuotient_tubePolarMap hs h0)) :=
  ⟨p, mem_nonzeroOpens_hadamardQuotient_tubePolarMap hs h0 p⟩

omit [IsManifold I ∞ M] in
@[simp]
theorem coe_toNonzeroOpensHadamardQuotient
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0) :
    (toNonzeroOpensHadamardQuotient hs h0 p : polarQuotientOpens Ψ hs h0) = p :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- The map `toNonzeroOpensHadamardQuotient` is smooth. -/
theorem contMDiff_toNonzeroOpensHadamardQuotient
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (toNonzeroOpensHadamardQuotient hs h0) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id

omit [IsManifold I ∞ M] in
/-- The differential of `toNonzeroOpensHadamardQuotient` is the identity of the common model
space of the tangent spaces. -/
theorem mfderiv_toNonzeroOpensHadamardQuotient_apply
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ))
      (toNonzeroOpensHadamardQuotient hs h0) p v = v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  exact congrFun (congrArg DFunLike.coe (mfderiv_id (I := (IB.prod (𝓡 1)).prod 𝓘(ℝ)))) v

variable (α k) in
/-- **The difference of the polar primitives.** On `polarQuotientOpens`, the one-form
`λ̂ - λ₀`, where `λ̂` is the primitive `zeroSetPrimitive` of the pulled-back connection form
`g^* α` and of the Hadamard quotient `ŝ` of `s ∘ g`, moved into `PowerBundle (g *ᵖ P) k`, for
`g = tubePolarMap` (a form on the open set where `ŝ` does not vanish, which is all of
`polarQuotientOpens`), and `λ₀` is the restriction of the model primitive
`spherePrimitive k hαQ` of `S × ℝ`. -/
def polarPrimitiveDifference (hα : IsCircleConnectionForm α) (hαQ : IsCircleConnectionForm αQ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    SmoothForm ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (polarQuotientOpens Ψ hs h0) ℝ 1 :=
  SmoothForm.mpullback (toNonzeroOpensHadamardQuotient hs h0)
      (contMDiff_toNonzeroOpensHadamardQuotient hs h0)
      (zeroSetPrimitive _ k (hα.mpullback_pullbackLift (tubePolarMap Ψ hs h0))
        (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
          (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
          (contMDiff_hadamardQuotient_tubePolarMap hs h0))) -
    SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (spherePrimitive k hαQ)

theorem polarPrimitiveDifference_def (hα : IsCircleConnectionForm α)
    (hαQ : IsCircleConnectionForm αQ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    polarPrimitiveDifference k α hα hαQ hs h0 =
      SmoothForm.mpullback (toNonzeroOpensHadamardQuotient hs h0)
      (contMDiff_toNonzeroOpensHadamardQuotient hs h0)
          (zeroSetPrimitive _ k (hα.mpullback_pullbackLift (tubePolarMap Ψ hs h0))
            (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
              (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
              (contMDiff_hadamardQuotient_tubePolarMap hs h0))) -
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (spherePrimitive k hαQ) :=
  (rfl)

variable (α k) in
/-- The value of `polarPrimitiveDifference` on a tangent vector: that of the primitive of the
pulled-back connection form and of the Hadamard quotient, minus that of `spherePrimitive`. -/
theorem polarPrimitiveDifference_apply (hα : IsCircleConnectionForm α)
    (hαQ : IsCircleConnectionForm αQ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) (p : polarQuotientOpens Ψ hs h0)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (polarPrimitiveDifference k α hα hαQ hs h0).val p ![v] =
      (zeroSetPrimitive _ k (hα.mpullback_pullbackLift (tubePolarMap Ψ hs h0))
          (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
            (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
            (contMDiff_hadamardQuotient_tubePolarMap hs h0))).val
          ⟨p, mem_nonzeroOpens_hadamardQuotient_tubePolarMap hs h0 p⟩ ![v] -
        (spherePrimitive k hαQ).val p ![v] := by
  rw [polarPrimitiveDifference_def, SmoothBundleForm.sub_apply, ContinuousAlternatingMap.sub_apply,
    SmoothForm.mpullback_apply_one, SmoothForm.coe_mpullback_subtype_val_apply,
    mfderiv_toNonzeroOpensHadamardQuotient_apply]
  rfl

variable (α k) in
/-- **The difference of the polar primitives off the slice.** At a point `p = (φ, r)` of
`polarQuotientOpens` with `r ≠ 0`, the value of `polarPrimitiveDifference` on `v` is that of
`zeroSetPrimitive α k hα hs` at `g p` on `mfderiv g p v`, for `g = tubePolarMap`, minus that of
`spherePrimitive k hαQ` at `p` on `v`. -/
theorem polarPrimitiveDifference_apply_of_ne_zero (hα : IsCircleConnectionForm α)
    (hαQ : IsCircleConnectionForm αQ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) {p : polarQuotientOpens Ψ hs h0}
    (hp : p.val.2 ≠ 0) (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (polarPrimitiveDifference k α hα hαQ hs h0).val p ![v] =
      (zeroSetPrimitive α k hα hs).val ⟨tubePolarMap Ψ hs h0 p,
          tubePolarMap_mem_nonzeroOpens hs h0 hp⟩
          ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
        (spherePrimitive k hαQ).val p ![v] := by
  rw [polarPrimitiveDifference_apply,
    zeroSetPrimitive_apply_mfderiv α k (tubePolarMap Ψ hs h0) hα hs
      (contMDiff_hadamardQuotient_tubePolarMap hs h0) (apply_tubePolarMap_eq_smul hs h0)
      (tubePolarMap_mem_nonzeroOpens hs h0 hp) v]

variable (α k) [I.Boundaryless] in
/-- **The difference of the polar primitives is closed.** For `k ≠ 0`, a circle connection form
`α` on `P` with curvature `-(2 π) σ`, a two-form `τ` on `B` with `k F_{αQ} = -(2 π k) τ`, and `Ψ`
symplectic on its source from the model form `modelForm k τ _` to `σ`, the one-form
`polarPrimitiveDifference` is closed on `polarQuotientOpens`, including the slice `r = 0`. -/
theorem isClosed_polarPrimitiveDifference (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    (hαQ : IsCircleConnectionForm αQ) {σ : SmoothTwoForm I M}
    (hασ : hα.curvature = -(2 * π) • σ) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hαQ.curvature = -(2 * π * k) • τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hαQ))) σ Ψ Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    (polarPrimitiveDifference k α hα hαQ hs h0).IsClosed := by
  -- The exterior derivative of `λ̂` is the restriction of `g^* σ`, for `g = tubePolarMap`.
  have hcurv' : (hα.mpullback_pullbackLift (tubePolarMap Ψ hs h0)).curvature =
      -(2 * π) • SmoothForm.mpullback (tubePolarMap Ψ hs h0) (tubePolarMap Ψ hs h0).contMDiff σ :=
    by rw [hα.curvature_mpullback_pullbackLift, hασ, _root_.map_smul]
  have hd := mextDeriv_zeroSetPrimitive _ (hα.mpullback_pullbackLift (tubePolarMap Ψ hs h0))
    hcurv' hk (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
      (tubePolarMap Ψ hs h0) ℂ (tubePolarMap Ψ hs h0).contMDiff
      (contMDiff_hadamardQuotient_tubePolarMap hs h0))
  rw [← mextDerivₗ_apply] at hd
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, polarPrimitiveDifference_def, map_sub,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mpullback, Subtype.ext hd,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ contMDiff_id
      (show Subtype.val ∘ toNonzeroOpensHadamardQuotient hs h0 = id from
        funext (coe_toNonzeroOpensHadamardQuotient hs h0)),
    SmoothForm.mpullback_id,
    LinearMap.id_apply, mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive hk hαQ hcurv hΨ,
    sub_self]

end Difference

/-! ### The difference of the primitives on the slice `r = 0` -/

section Slice

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {s : Π x, PowerBundle P k x}

omit [IsManifold I ∞ M] in
/-- Let `φ` be a unitary frame of `PowerBundle (f *ᵖ P) k` over `y = π φ`, with
`e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`, such that the zero vector over `y`
lies in the source of `Ψ`. If the Hadamard quotient of `p ↦ s (Ψ (discBundlePolar _ k p))` at
`(φ, 0)` is the point `(f y, e y (c • φ 1))` of the total space of `PowerBundle P k`, for a real
`c ≠ 0`, then `(φ, 0)` lies in `polarQuotientOpens`, since the quotient has norm `|c|`. -/
theorem mk_zero_mem_polarQuotientOpens_of_totalSpaceMk_eq_smul_frame
    {hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x)}
    {h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0}
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)}
    (hφ : discBundleZeroSection IB ((f : B → M) *ᵖ P) k
        ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj ∈ Ψ.source)
    {c : ℝ} (hc : c ≠ 0)
    (hŝ : TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)))
          (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
            (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) (φ, 0)) =
        TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (c • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1))) :
    (φ, 0) ∈ polarQuotientOpens Ψ hs h0 := by
  refine mk_zero_mem_polarQuotientOpens_iff.2 ⟨hφ, ?_⟩
  rw [← norm_ne_zero_iff,
    congrArg (fun z : TotalSpace (PowerModel k) (PowerBundle P k) ↦ ‖z.snd‖) hŝ,
    AssociatedBundle.norm_pullbackContinuousLinearEquiv]
  simp [norm_smul, hc]

/-- **The difference of the polar primitives pulls back to zero on the slice.** Let `f : B → M`
be smooth, `S` the bundle of unitary frames of `PowerBundle (f *ᵖ P) k`, and suppose that
`polarQuotientOpens` contains the whole slice `r = 0`, and that at each frame `φ` over `y`, the
Hadamard quotient `ŝ (φ, 0)`, as a point of the total space of `PowerBundle P k`, is the image of
`c φ • φ 1` in the fibre at `f y`, for a positive function `c`. Then the pull-back of
`polarPrimitiveDifference`, for the model primitive of the pulled-back connection form `f^* α`,
along the slice `polarZeroSlice` is zero.

For the tube of `exists_partialDiffeomorph_discBundle_zeroSet`, the hypothesis on `ŝ` holds with
`c φ = √(c' y)` for the function `c'` of the tube, by
`totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt`. -/
theorem mpullback_polarZeroSlice_polarPrimitiveDifference (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hX : ∀ φ, (φ, 0) ∈ polarQuotientOpens Ψ hs h0)
    {c : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hŝ : ∀ φ, TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)))
          (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
            (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) (φ, 0)) =
        TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1))) :
    SmoothForm.mpullback (polarZeroSlice Ψ hs h0 hX) (polarZeroSlice Ψ hs h0 hX).contMDiff
        (polarPrimitiveDifference k α hα (hα.mpullback_pullbackLift f) hs h0) = 0 := by
  have hj (φ) := (congrArg (fun p ↦ TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar _ k p))
    (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
      (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
      (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) p))
    (coe_polarZeroSlice_apply hX φ)).trans (hŝ φ)
  rw [polarPrimitiveDifference_def, map_sub, SmoothForm.mpullback_mpullback (g := Subtype.val),
    SmoothForm.mpullback_congr (g := fun φ ↦ (φ, 0)) _ (contMDiff_id.prodMk contMDiff_const)
      (val_comp_polarZeroSlice hX),
    mpullback_prodMk_zero_spherePrimitive, sub_eq_zero]
  refine SmoothBundleForm.ext_eval₁ fun φ w ↦ ?_
  rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one,
    mfderiv_toNonzeroOpensHadamardQuotient_apply, SmoothBundleForm.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  -- The point `toNonzeroOpensHadamardQuotient hs h0 (j φ)` is `j φ` with its membership proof.
  exact zeroSetPrimitive_apply_mfderiv_eq_sphereConnectionForm (tubePolarMap Ψ hs h0) f hα
    (contMDiff_hadamardQuotient_tubePolarMap hs h0) hc hj
    ((polarZeroSlice Ψ hs h0 hX).contMDiff.mdifferentiableAt (by simp)) w

variable [I.Boundaryless] in
/-- **A primitive of the difference of the polar primitives near the slice.** Over a compact
Hausdorff base `B`, under the hypotheses of `isClosed_polarPrimitiveDifference` (for the
pulled-back connection form `f^* α` on `f *ᵖ P`) and of
`mpullback_polarZeroSlice_polarPrimitiveDifference`, except that the zero section is asked to
lie in the source of `Ψ` in place of the slice lying in `polarQuotientOpens` (which then holds
by `mk_zero_mem_polarQuotientOpens_of_totalSpaceMk_eq_smul_frame`), there are `r₂ > 0`, with
the band `|r| < r₂` of `S × ℝ` inside `polarQuotientOpens`, and a function `g₀ : S × ℝ → ℝ`,
smooth on that band, whose differential at each point `p` of the band is the value of
`polarPrimitiveDifference` at `p`, and which vanishes on the slice `r = 0`. Moreover, for every
`r₃ < r₂` there is `C` such that, at each `p = (φ, r)` with `|r| ≤ r₃`, both `|g₀ p|` and the
derivative of `g₀` at `p` along the vector `(ξ_φ, 0)`, for the fundamental vector field `ξ` of
`circleLieGenerator` on `S`, are at most `C * |r|`. -/
theorem exists_pos_mfderiv_eq_polarPrimitiveDifference [CompactSpace B] [T2Space B] (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm I M} (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hsrc : ∀ b, discBundleZeroSection IB ((f : B → M) *ᵖ P) k b ∈ Ψ.source)
    {c : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hŝ : ∀ φ, TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)))
          (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
            (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) (φ, 0)) =
        TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1))) :
    ∃ r₂ : ℝ, 0 < r₂ ∧
      {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₂} ⊆
        polarQuotientOpens Ψ hs h0 ∧
      ∃ g₀ : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ → ℝ,
        ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g₀ {p | |p.2| < r₂} ∧
        (∀ p : polarQuotientOpens Ψ hs h0, |p.val.2| < r₂ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) g₀ p v =
              (polarPrimitiveDifference k α hα (hα.mpullback_pullbackLift f) hs h0).val p ![v]) ∧
        (∀ φ, g₀ (φ, 0) = 0) ∧
        ∀ r₃ < r₂, ∃ C : ℝ, ∀ p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ, |p.2| ≤ r₃ →
          |g₀ p| ≤ C * |p.2| ∧
            |mvfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) g₀ p
              (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator p.1, (0 : ℝ))| ≤
              C * |p.2| := by
  have hX (φ) : (φ, 0) ∈ polarQuotientOpens Ψ hs h0 :=
    mk_zero_mem_polarQuotientOpens_of_totalSpaceMk_eq_smul_frame f (hsrc _) (hc φ).ne' (hŝ φ)
  obtain ⟨r₂, hr₂, hband, g₀, hg₀, hdg₀, hg₀0⟩ :=
    SmoothEmbedding.exists_pos_mfderiv_eq_of_mpullback_eq_zero (polarZeroSlice Ψ hs h0 hX)
      (coe_polarZeroSlice_apply hX)
      (isClosed_polarPrimitiveDifference k α hk hα _ hασ hcurv hΨ hs h0)
      (mpullback_polarZeroSlice_polarPrimitiveDifference f hα hs h0 hX hc hŝ)
  refine ⟨r₂, hr₂, hband, g₀, hg₀, hdg₀, hg₀0, fun r₃ hr₃ ↦ ?_⟩
  -- The bounds hold on the compact band `|r| ≤ r₃`, inside the open band `|r| < r₂`.
  have hK : IsCompact (univ ×ˢ Metric.closedBall (0 : ℝ) r₃ : Set (ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ)) :=
    isCompact_univ.prod (isCompact_closedBall 0 r₃)
  have hmem {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ} :
      p ∈ univ ×ˢ Metric.closedBall (0 : ℝ) r₃ ↔ |p.2| ≤ r₃ := by
    simp
  have hKW : univ ×ˢ Metric.closedBall (0 : ℝ) r₃ ⊆ {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₂} :=
    fun p hp ↦ (hmem.1 hp).trans_lt hr₃
  have hW : IsOpen {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₂} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hW0 (φ) (_ : (φ, (0 : ℝ)) ∈ {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₂}) :
      g₀ (φ, 0) = 0 :=
    hg₀0 φ
  obtain ⟨C₁, hC₁⟩ := hK.exists_forall_norm_le_mul_abs_snd hKW hW (hg₀.of_le (by simp)) hW0
  obtain ⟨C₂, hC₂⟩ := hK.exists_forall_norm_mvfderiv_le_mul_abs_snd hKW hW
    (hg₀.of_le (by simp)) hW0 (A := fun p ↦ rightFundamentalVectorField (IB.prod (𝓡 1))
      circleLieGenerator p.1)
    (((PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (by simp)
      circleLieGenerator).comp contMDiff_fst).contMDiffOn)
  refine ⟨max C₁ C₂, fun p hp ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ p (hmem.2 hp)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (abs_nonneg _))
  · exact (hC₂ p (hmem.2 hp)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (abs_nonneg _))

end Slice

/-! ### Lemma 7: the cut-off primitive carried to `M` -/

section Lemma7

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {s : Π x, PowerBundle P k x}

variable [I.Boundaryless] in
/-- **Giroux's Lemma 7, near the zero set.** Over a compact Hausdorff base `B`, for a Hausdorff
`M` and under the hypotheses of `exists_pos_mfderiv_eq_polarPrimitiveDifference`, there are a
function `h : M → ℝ`, smooth where `s` does not vanish and with topological support in the target
of `Ψ`, and `r₁ > 0`, with the band `|r| < r₁` of `S × ℝ` inside `polarQuotientOpens`, such that
at each point `p = (φ, r)` with `0 < r < r₁`, the pull-back of `zeroSetPrimitive α k hα hs - dh`
along `g = tubePolarMap` is the model primitive `spherePrimitive` of the pulled-back connection
form: on each tangent vector `v` at `p`, the value of `zeroSetPrimitive α k hα hs` at `g p` on
`dg_p v`, minus `dh_{g p} (dg_p v)`, is that of `spherePrimitive` at `p` on `v`. -/
theorem exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive [CompactSpace B] [T2Space B]
    [T2Space M] (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm I M} (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hsrc : ∀ b, discBundleZeroSection IB ((f : B → M) *ᵖ P) k b ∈ Ψ.source)
    {c : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hŝ : ∀ φ, TotalSpace.mk' (PowerModel k) (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)))
          (hadamardQuotient (IB.prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))
            (fun p ↦ s (Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p))) (φ, 0)) =
        TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1))) :
    ∃ (h : M → ℝ) (r₁ : ℝ), 0 < r₁ ∧ tsupport h ⊆ Ψ.target ∧
      ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs) ∧
      {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
        polarQuotientOpens Ψ hs h0 ∧
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
              (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v] := by
  obtain ⟨r₂, hr₂, hband, g₀, hg₀, hdg₀, -⟩ :=
    exists_pos_mfderiv_eq_polarPrimitiveDifference f hk hα hασ hcurv hΨ hs h0 hsrc hc hŝ
  obtain ⟨h, hsupp, hsmooth, hhg, -⟩ :=
    exists_tsupport_subset_target_and_apply_discBundlePolar_eq hr₂
      (fun p hp ↦ ⟨(hband hp).1, (hband hp).2.1⟩) hg₀
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs) :=
    hsmooth.mono fun _ hx b hb ↦ mem_nonzeroOpens.1 hx (hb ▸ h0 b)
  refine ⟨h, r₂ / 4, by positivity, hsupp, hsm, fun p hp ↦ hband ?_, fun p hp hp1 v ↦ ?_⟩
  · have hp' : |p.2| < r₂ / 4 := hp
    rw [mem_ofPred_eq]
    linarith
  -- Near `p`, the function `h ∘ tubePolarMap` is `g₀`.
  have hev : h ∘ tubePolarMap Ψ hs h0 =ᶠ[𝓝 p] g₀ ∘ Subtype.val := by
    filter_upwards [((continuous_snd.comp continuous_subtypeVal).continuousAt
      (x := p)).eventually (Ioo_mem_nhds hp hp1)] with q hq
    exact hhg q.val hq.1 hq.2.le
  have hd : MDifferentiableAt I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p) :=
    (hsm.contMDiffAt ((nonzeroOpens hs).isOpen.mem_nhds
      (tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'))).mdifferentiableAt (by simp)
  -- So the differential of `h` along `tubePolarMap` is the difference of the primitives.
  have hdh : mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
      (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v) =
        (polarPrimitiveDifference k α hα (hα.mpullback_pullbackLift f) hs h0).val p ![v] := by
    rw [← mfderiv_comp_apply (hg := hd)
        (hf := (tubePolarMap Ψ hs h0).contMDiff.mdifferentiableAt (by simp)),
      hev.mfderiv_eq, ContinuousLinearMap.comp_apply]
    exact (Manifold.mfderiv_comp_subtype_val_apply v).trans
      (hdg₀ p (by rw [abs_of_pos hp]; linarith) v)
  dsimp only
  rw [hdh, polarPrimitiveDifference_apply_of_ne_zero k α hα _ hs h0 hp.ne', sub_sub_cancel]

end Lemma7

/-! ### The Liouville field of the corrected primitive -/

section LiouvilleField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}

variable (α k) in
/-- The **Liouville field of the corrected primitive**: for a function `h`, smooth where the
section `s` does not vanish, and `σ` nondegenerate there, the vector field `X'` on the open
submanifold `nonzeroOpens hs` with `ι_{X'} σ = λ' = zeroSetPrimitive α k hα hs - dh`, given by Tau
Ceti's `SmoothTwoForm.IsNondegenerate.interiorEquiv`. -/
def correctedLiouvilleField (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) :
    Cₛ^∞⟮I; E, TangentSpace I (M := nonzeroOpens hs)⟯ :=
  hσ.interiorEquiv.symm (zeroSetPrimitive α k hα hs -
    mextDerivₗ I 0 (SmoothForm.ofFunction
      ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))

variable (α k) in
/-- The Liouville field of the corrected primitive is the field that `interiorEquiv` gives the
restriction of `zeroSetPrimitive α k hα hs - dh` to `nonzeroOpens hs`. -/
theorem correctedLiouvilleField_def (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) :
    correctedLiouvilleField k α hα hs hσ hh = hσ.interiorEquiv.symm (zeroSetPrimitive α k hα hs -
      mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)) :=
  (rfl)

/-- The Liouville field `X'` of the corrected primitive contracts the restriction of `σ` to
`nonzeroOpens hs` into `λ' = zeroSetPrimitive α k hα hs - dh`: `ι_{X'} σ = λ'`. -/
theorem interior_correctedLiouvilleField (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) :
    RoughForm.interior (correctedLiouvilleField k α hα hs hσ hh)
        (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ).val =
      (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val := by
  rw [correctedLiouvilleField_def]
  exact hσ.interior_interiorEquiv_symm _

omit [FiniteDimensional ℝ E] in
/-- The corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` pairs with a tangent vector
`u` at a point `x` where `s` does not vanish to `λ_s(u) - dh_x(u)`. -/
theorem zeroSetPrimitive_sub_mextDerivₗ_apply (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) (x : nonzeroOpens hs)
    (u : TangentSpace I x) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val x
        ![u] =
      (zeroSetPrimitive α k hα hs).val x ![u] - (show ℝ from mfderiv I 𝓘(ℝ) h x u) := by
  rw [AddSubgroupClass.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  congr 1
  exact ((SmoothForm.mextDerivₗ_ofFunction_apply _ x u).trans
    (mvfderiv_apply_eq_mfderiv_apply ..)).trans (Manifold.mfderiv_comp_subtype_val_apply u)

/-- The Liouville field of the corrected primitive contracts with the restriction of `σ` to
`λ' = zeroSetPrimitive α k hα hs - dh`: at a point `x` where `s` does not vanish, it pairs with a
tangent vector `u` to `λ_s(u) - dh_x(u)`. -/
theorem eval₂_correctedLiouvilleField (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) (x : nonzeroOpens hs)
    (u : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ (x : M) (correctedLiouvilleField k α hα hs hσ hh x) u =
      (zeroSetPrimitive α k hα hs).val x ![u] - (show ℝ from mfderiv I 𝓘(ℝ) h x u) := by
  rw [correctedLiouvilleField_def]
  refine (SmoothForm.eval₂_mpullback_subtypeVal σ x _ u).symm.trans ?_
  rw [hσ.eval₂_interiorEquiv_symm]
  exact zeroSetPrimitive_sub_mextDerivₗ_apply hα hs hh x u

/-- If the curvature of `α` is `-(2π) σ` and `k ≠ 0`, the Liouville field `X'` of the corrected
primitive `λ' = zeroSetPrimitive α k hα hs - dh` is a Liouville vector field of the restriction of
`σ` to `nonzeroOpens hs`: `L_{X'} σ = dλ' = σ`. -/
theorem isLiouvilleVectorField_correctedLiouvilleField [I.Boundaryless] (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) :
    IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ).val
      (correctedLiouvilleField k α hα hs hσ hh) := by
  rw [isLiouvilleVectorField_iff, correctedLiouvilleField_def,
    SmoothTwoForm.IsSymplectic.mlieDerivForm_interiorEquiv_symm
      ⟨(hα.isClosed_of_curvature_eq_smul (neg_ne_zero.2 two_pi_pos.ne') hασ).mpullback _ _,
        hσ⟩,
    mextDeriv_zeroSetPrimitive_sub_mextDerivₗ α hα hασ hk hs]

variable (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

/-- **The Liouville field of the corrected primitive on the punctured tube.** In the setting of
`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`, for a nondegenerate `τ` and `σ`
nondegenerate where `s` does not vanish, let `p = (φ, r)` be a point of `polarQuotientOpens` with
`r ≠ 0` at which the pull-back of `λ' = zeroSetPrimitive α k hα hs - dh` along
`g = tubePolarMap` is the model primitive `λ₀`, as Lemma 7 gives for `0 < r < r₁`. Then the
Liouville field `X'` of `λ'` at `g p` is the image `dg_p (X₀ p)` of the Liouville field
`X₀ = sphereLiouvilleField IB k` of `λ₀`. -/
theorem correctedLiouvilleField_tubePolarMap (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs))
    {p : polarQuotientOpens Ψ hs h0}
    (hp : p.val.2 ≠ 0)
    (hprim : ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
        (zeroSetPrimitive α k hα hs).val
            ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp⟩
            ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
          (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
            (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
        (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v]) :
    correctedLiouvilleField k α hα hs hσ hh
        ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp⟩ =
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p
        (sphereLiouvilleField IB k p.val) := by
  set q : nonzeroOpens hs := ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp⟩
  -- `X' q` is the vector pairing in `σ` with each `u = dg_p w` to `λ'(u)`; so is `dg_p X₀`.
  rw [correctedLiouvilleField_def]
  refine (hσ.interiorEquiv_symm_apply_eq_iff _).2 fun u ↦ ?_
  obtain ⟨w, rfl⟩ := surjective_mfderiv_tubePolarMap hk (hα.mpullback_pullbackLift f) hcurv hτ
    hΨ hs h0 hp u
  refine Eq.trans ?_ (hσ.eval₂_interiorEquiv_symm _ q _)
  rw [← correctedLiouvilleField_def k α hα hs hσ hh]
  refine Eq.symm <| (SmoothForm.eval₂_mpullback_subtypeVal _ _ _ _).trans <|
    ((eval₂_correctedLiouvilleField hα hs hσ hh q _).trans (hprim w)).trans <|
    Eq.trans ?_ (SmoothForm.eval₂_mpullback_subtypeVal _ _ _ _).symm
  -- In polar coordinates, `σ` is `d λ₀`, which pairs `X₀` with `w` to `λ₀(w)`.
  refine (eval₂_mextDerivₗ_spherePrimitive_sphereLiouvilleField hk _ hcurv hp w).symm.trans <|
    (SmoothForm.eval₂_mpullback_subtypeVal _ p _ w).symm.trans <|
    (congrArg (fun β ↦ SmoothBundleForm.eval₂ β p (sphereLiouvilleField IB k p.val) w)
      (mpullback_tubePolarMap_eq_mextDerivₗ_spherePrimitive hk (hα.mpullback_pullbackLift f) hcurv
        hΨ hs h0).symm).trans
    (SmoothForm.eval₂_mpullback _ (tubePolarMap Ψ hs h0).contMDiff σ p _ w)

/-- **The Liouville field of the corrected primitive in the area coordinate.** Under the
hypotheses of `correctedLiouvilleField_tubePolarMap`, let `t : M → ℝ` be differentiable at `g p`,
for `g = tubePolarMap`, and equal near `p` along `g` to the area coordinate `π r²`. Then
`dt(X') = t - 1/k` at `g p`: the derivative of `t` along `X'` there is `π r² - 1/k`. -/
theorem mfderiv_correctedLiouvilleField_tubePolarMap (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs))
    {p : polarQuotientOpens Ψ hs h0}
    (hp : p.val.2 ≠ 0)
    (hprim : ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
        (zeroSetPrimitive α k hα hs).val
            ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp⟩
            ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
          (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
            (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
        (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    {t : M → ℝ} (ht : MDifferentiableAt I 𝓘(ℝ) t (tubePolarMap Ψ hs h0 p))
    (htg : t ∘ tubePolarMap Ψ hs h0 =ᶠ[𝓝 p] fun q ↦ π * q.val.2 ^ 2) :
    mfderiv I 𝓘(ℝ) t (tubePolarMap Ψ hs h0 p)
        (correctedLiouvilleField k α hα hs hσ hh
          ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp⟩) =
      π * p.val.2 ^ 2 - (k : ℝ)⁻¹ := by
  rw [correctedLiouvilleField_tubePolarMap f hk hα hcurv hτ hΨ hs h0 hσ hh hp hprim]
  refine (mfderiv_comp_apply p ht
    ((tubePolarMap Ψ hs h0).contMDiff.mdifferentiableAt (by simp)) _).symm.trans ?_
  rw [htg.mfderiv_eq]
  exact (Manifold.mfderiv_comp_subtype_val_apply
    (f := fun q : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦ π * q.2 ^ 2) _).trans
    (mfderiv_pi_mul_sq_snd_sphereLiouvilleField p.val hp)

end LiouvilleField

end PowerBundle

end SymplecticGeometry

end

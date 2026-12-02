/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.SmallCorrection
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Tube
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.TruncatedCompletion
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# The complement of the zero set of a section is a Liouville filling

This file proves Giroux's Proposition 5 in the setting of Section A of [Giroux2017]: on a
closed symplectic manifold `(M, σ)` with a compatible `J` and a prequantum circle bundle `P` with
connection form `α` of curvature `-(2π) σ`, let `s` be a smooth section of `PowerBundle P k`,
`0 < k`, whose derivative at each zero has a smaller complex-antilinear than complex-linear part.
Its zero set `Z` is then a closed symplectic submanifold of codimension two, with inclusion
`ι = SmoothEmbedding.ofTransverseSection …`, and the complement `nonzeroOpens hs = (range ι)ᶜ`
is the interior of a compact strong filling `W` whose boundary is the bundle `S` of unitary
frames of `PowerBundle (ι *ᵖ P) k`, a principal `Circle`-bundle over `Z`, and which maps
continuously to `M`, collapsing each circle of `∂W` to its base point on `Z`.

The data of Section A around `Z` are collected in
`SymplecticGeometry.PowerBundle.exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`:
the symplectic tube `Φ` of `exists_partialDiffeomorph_discBundle_zeroSet` around `Z`, its
Hadamard quotient on the slice `r = 0`
(`totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt`),
and the corrected primitive of Giroux's Lemma 7
(`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`). The proof of Proposition 5 feeds
them into the abstract statement
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`, and
that of Giroux's Corollary 8 (`Complement/DiscBundle/Basic.lean`) into its analogue for the
disc bundle.

## Main results

* `SymplecticGeometry.PowerBundle.exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`:
  the tube around `Z` and the corrected primitive near `Z`.
* `SymplecticGeometry.PowerBundle.exists_isStrongFilling_compl_zeroSet`: Giroux's
  Proposition 5.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Proposition 5 and its proof.
-/

public section

open Bundle Set Module TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

universe u

namespace SymplecticGeometry

namespace PowerBundle

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] {k : ℤ}
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, PowerBundle P k x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The data of Section A of [Giroux2017] around the zero set `Z` of `s`, in the setting of
`exists_isStrongFilling_compl_zeroSet`, with `ι` the inclusion of `Z`: the pull-back of `σ` to
`Z` is nondegenerate, and there are a partial diffeomorphism `Φ` from the disc bundle of
`PowerBundle (ι *ᵖ P) k` to `M`, a function `h : M → ℝ`, smooth off `Z`, and `r₁ > 0` such that
* `Φ` is symplectic on its source, from the model form to `σ`;
* `Φ` maps the zero section by `ι`, onto `Z`;
* the band `|r| < r₁` lies in `polarQuotientOpens Φ hs h0`;
* on that band, for `r > 0`, the polar map of `Φ` pulls `zeroSetPrimitive α k hα hs - dh` back
  to `spherePrimitive`;
* for the given neighbourhood `U` of `Z` and `ε > 0`, `tsupport h ⊆ U`, and
  `‖s x‖ * ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, for the metric of `(σ, J)`.

`Φ` is the tube of `exists_partialDiffeomorph_discBundle_zeroSet` and `h` the function of
Giroux's Lemma 7 (`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`). The transversality
`hT` of `s` follows from `hdom` (`isTransverse_of_norm_dbar_lt`); it is a hypothesis so that
the statement names the charted structure of `Z` through it, and any proof of it gives the same
structure. -/
theorem exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * π) • σ)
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
    (hT : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I _root_.id s x))
    {U : Set M} (hU : U ∈ 𝓝ˢ {x | s x = 0}) {ε : ℝ} (hε : 0 < ε) [Nonempty M] :
    letI := transverseZeroSetChartedSpace (by simp) hs hT hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs hT hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
        (ManifoldTotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :=
      inferInstance
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback ι ι.contMDiff σ) ∧
    ∃ (Φ : PartialDiffeomorph (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) M ∞)
      (h0 : ∀ z,
        s (Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)) = 0)
      (h : M → ℝ) (_ : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) (r₁ : ℝ),
      SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback
          (Subtype.val : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k (SmoothForm.mpullback ι ι.contMDiff σ)
            (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift ι.toContMDiffMap))))
        σ Φ Φ.source ∧
      (∀ z, Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = ι z) ∧
      (∀ x, s x = 0 →
        ∃ z, Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = x) ∧
      0 < r₁ ∧
      {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) × ℝ |
          |p.2| < r₁} ⊆
        polarQuotientOpens Φ hs h0 ∧
      (∀ (p : polarQuotientOpens Φ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((𝓘(ℝ, E').prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Φ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((𝓘(ℝ, E').prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Φ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Φ hs h0 p)
              (mfderiv ((𝓘(ℝ, E').prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Φ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift ι.toContMDiffMap)).val p ![v]) ∧
      tsupport h ⊆ U ∧
      letI := hc.riemannianBundle
      ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε := by
  intro ι
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  have := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  have hι := (isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
    (PowerBundle.finrank_eq_one P k) D hs hdom hE).hasSymplecticTangentImages
  -- The tube `Φ` around `Z`.
  obtain ⟨c, -, hc0, Φ, -, hΦ, hΦσ⟩ :=
    exists_partialDiffeomorph_discBundle_zeroSet hk hα hσ hc hασ D hs hdom hE
  have hΦι (z) : Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) =
      ι z := (hΦ z).2.1
  have h0 (z) : s (Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)) =
      0 := (hΦι z).symm ▸ SmoothEmbedding.ofTransverseSection_apply_eq_zero _ hs hT hE z
  -- The Hadamard quotient of `s` along `Φ` on the slice `r = 0`.
  have hŝ (φ) : TotalSpace.mk' (PowerModel k)
        (Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k (φ, 0)))
        (hadamardQuotient (𝓘(ℝ, E').prod (𝓡 1)) (PowerModel k)
          (fun p ↦ Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k p))
          (fun p ↦ s (Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k p))) (φ, 0)) =
      TotalSpace.mk' (PowerModel k)
        ((ι.toContMDiffMap : _ → M) ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ ι.toContMDiffMap ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (√(c ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj) •
            ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)) := by
    obtain ⟨⟨z, φ⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective φ
    rw [Homeomorph.symm_apply_apply]
    exact totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt hk hα hσ hc hασ
      D hs hdom hE hc0 (by exact hΦ) z φ
  have hcurv := hα.smul_curvature_mpullback_pullbackLift ι.toContMDiffMap hασ k
  have hτ := (hι.isSymplectic_mpullback hσ ι.contMDiff
    (ι.isImmersion.mfderiv_injective (by simp))).isNondegenerate
  have hzero (x : M) (hx : s x = 0) :
      ∃ z, Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = x :=
    ⟨⟨x, hx⟩, (hΦι _).trans (by rw [SmoothEmbedding.coe_ofTransverseSection])⟩
  -- The image of the zero section under `Φ` is `Z`, so `U` is a neighbourhood of it.
  have hrange : (range fun z ↦
      Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)) =
      {x | s x = 0} :=
    Subset.antisymm (range_subset_iff.2 h0) fun x hx ↦ hzero x hx
  -- Giroux's Lemma 7: the corrected primitive near `Z`, with the correction supported in `U`
  -- and small.
  let _ := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨h, r₁, hr₁, -, hhU, hh, hbandr, hprim, hsmall⟩ :=
    exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive ι.toContMDiffMap hk hα hασ hcurv
      (by exact hτ) (by exact hΦσ) hs h0 (fun z ↦ (hΦ z).1) (fun φ ↦ Real.sqrt_pos.2 (hc0 _))
      hŝ (hrange ▸ hU) hε
  exact ⟨hτ, Φ, h0, h, hh, r₁, hΦσ, hΦι, hzero, hr₁, hbandr, hprim, hhU, hsmall⟩

/-- **Giroux's Proposition 5.** Let `M` be a nonempty closed manifold of dimension `n + 1` with a
symplectic form `σ` and a compatible almost complex structure `J`, let `α` be a circle
connection form on `P → M` of curvature `-(2π) σ`, let `0 < k`, and let `s` be a smooth section
of `PowerBundle P k` whose derivative for a covariant derivative `D` has, at each zero, a
complex-antilinear part smaller than its complex-linear part, for the metric of `(σ, J)`. Let `Z`
be its zero set, modelled on `E'` with `dim E' + 2 = dim E`, with inclusion `ι`, and `S` the
bundle of unitary frames of `PowerBundle (ι *ᵖ P) k`, a principal `Circle`-bundle over `Z`, with
projection `π v = ((ManifoldTotalSpace.homeomorph _ _).symm v).proj` to `Z`. Then there are a
compact manifold `W` with boundary, modelled on the half-space of dimension `n + 1`, a form
`σ_W` and a field `Y` making `W` a strong filling with `U = univ`, a continuous map `q : W → M`, a
diffeomorphism `e` of `∂W` onto `S`, a diffeomorphism `Ψ` of the charted interior of `W` onto
the complement `nonzeroOpens hs` of `Z`
(`Bundle.coe_nonzeroOpens_eq_compl_range_ofTransverseSection`), a function `h : M → ℝ`,
smooth on that complement, a real `T` and a function `H : W → ℝ` such that
* `q` is `Ψ` on the interior;
* `Ψ` pulls the restriction of `σ` back to that of `σ_W`;
* `Ψ` pulls the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` of `σ` back to the
  restriction of `ι_Y σ_W` to the interior;
* on the boundary, `q x = ι (π (e x))`;
* the correction is small and close to `Z`, for a given neighbourhood `U` of `Z` and `ε > 0`:
  `tsupport h ⊆ U`, and `‖s x‖ * ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, for the norm of
  `mvfderiv I h x` dual to the metric of `(σ, J)`;
* `H` is a height on `W`: `0 < T`, `H` is smooth, equal to `T` on the boundary and less than
  `T` on the interior, and its derivative along `Y` is `1` wherever `H ≥ 0`.

The last two points go beyond Giroux's statement; they are what the Weinstein domain built on
the complement needs. In the construction, `W` is a truncation `{completionHeight ≤ T}` of the
completion of a smaller filling and `H` is the restriction of `completionHeight`.

Compared with Giroux's statement: he takes `M ∖ Z` with a Liouville form that differs from the
primitive `λ_s = -(2πk)⁻¹ β` of `σ` by an exact form `dh` supported near `Z`, `β` being the
connection one-form of the unit section `s / ‖s‖`, and makes it the interior of a compact
Liouville domain. Here the Liouville domain is the strong filling `W` with `U = univ`, its
Liouville form on the interior is `λ'`, and the compactification is made explicit by `q` and
`e`: `∂W` is identified with `S`, and `S` with the unit circle bundle of the normal bundle of `Z`
through `circleBundleDiffeomorph`, which takes a unitary frame to its unit vector in
`PowerBundle (ι *ᵖ P) k`, the identification of `PowerBundle (ι *ᵖ P) k` with
`ι *ᵖ PowerBundle P k` (Tau Ceti's `TauCeti.AssociatedBundle.pullbackDiffeomorph`), and the
inverse of `normalSpaceEquivOfTransverseSection`, for the fibre metric carried along it; `q`
then collapses each circle onto its base point. The normalization is Giroux's: `Z` is dual to
the Euler class of `PowerBundle P k` (`dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`),
whose real image is `k [σ]` by Chern–Weil, since `α` has curvature `-(2π) σ`. The zero set `Z`
is not empty, since otherwise `λ_s` would be a primitive of `σ` on all of the closed manifold
`M` (`zeroSet_nonempty`). -/
theorem exists_isStrongFilling_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1) (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * π) • σ)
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
    {U : Set M} (hU : U ∈ 𝓝ˢ {x | s x = 0}) {ε : ℝ} (hε : 0 < ε) [Nonempty M] :
    letI := transverseZeroSetChartedSpace (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
      (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, 𝓘(ℝ, E').prod (𝓡 1)⟯
        ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ))
      (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs)
      (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) (T : ℝ) (H : W → ℝ),
      IsStrongFilling σW univ Y ∧
      (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
      SmoothTwoForm.IsSymplecticMap
        (SmoothForm.mpullback Subtype.val
          ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
        (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) Ψ ∧
      mpullback (𝓡 (n + 1)) I Ψ
          (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
            ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val =
        mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y σW.val) ∧
      (∀ x : (𝓡∂ (n + 1)).boundary W,
        q x = ι ((ManifoldTotalSpace.homeomorph _ _).symm (e x)).proj) ∧
      tsupport h ⊆ U ∧
      (letI := hc.riemannianBundle
        ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) ∧
      0 < T ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ H ∧
      (∀ x : (𝓡∂ (n + 1)).boundary W, H x = T) ∧
      (∀ x : (𝓡∂ (n + 1)).interior W, H x < T) ∧
      ∀ x, 0 ≤ H x → mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1 := by
  intro ι
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (PowerBundle.finrank_eq_one P k) D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  have := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  obtain ⟨hτ, Φ, h0, h, hh, r₁, hΦσ, hΦι, hzero, hr₁, hbandr, hprim, hhU, hsmall⟩ :=
    exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive hk.ne' hα hσ hc hασ D hs
      hdom hE hT hU hε
  have hcurv := hα.smul_curvature_mpullback_pullbackLift ι.toContMDiffMap hασ k
  obtain ⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ, T, H, hW, hqΨ, hΨσ, hΨl, hqe, hHT⟩ :=
    exists_isStrongFilling_interior_diffeomorph_nonzeroOpens ι.toContMDiffMap hn hk hα hασ hcurv
      (by exact hτ) (by exact hΦσ) hs h0 hzero (hσ.isNondegenerate.mpullback_subtype_val _) hh
      hr₁ hbandr hprim
  refine ⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ, h, hh, T, H, hW, hqΨ, hΨσ, hΨl, fun x ↦ ?_, hhU,
    hsmall, hHT⟩
  rw [hqe, discBundlePolar_zero 𝓘(ℝ, E')]
  exact hΦι _

end PowerBundle

end SymplecticGeometry

end

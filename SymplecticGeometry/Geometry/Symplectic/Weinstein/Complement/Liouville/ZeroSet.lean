/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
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
is the interior of a compact strong filling `W` whose boundary is the unit circle bundle `S` of
`PowerBundle (ι *ᵖ P) k`, and which maps continuously to `M`, collapsing each circle of `∂W` to
its base point on `Z`.

The proof feeds the data of Section A into the abstract statement
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`: the
symplectic tube `Φ` of `exists_partialDiffeomorph_discBundle_zeroSet` around `Z`, its Hadamard
quotient on the slice `r = 0`
(`totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt`),
and the corrected primitive of Giroux's Lemma 7
(`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`).

## Main results

* `SymplecticGeometry.PowerBundle.coe_nonzeroOpens_eq_compl_range_ofTransverseSection`: the open
  set where `s` does not vanish is the complement of the image of `ι`.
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
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, PowerBundle P k x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [∀ x, Nonempty (P x)] in
/-- The open set where a transverse section of `PowerBundle P k` does not vanish is the
complement of the image of the inclusion of its zero set. -/
theorem coe_nonzeroOpens_eq_compl_range_ofTransverseSection
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hT : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I _root_.id s x))
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) :
    letI := transverseZeroSetChartedSpace (by simp) hs hT hE
    (nonzeroOpens hs : Set M) =
      (range (SmoothEmbedding.ofTransverseSection (by simp) hs hT hE))ᶜ := by
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  rw [SmoothEmbedding.range_ofTransverseSection]
  ext x
  simp

/-- **Giroux's Proposition 5.** Let `M` be a closed manifold of dimension `n + 1` with a
symplectic form `σ` and a compatible almost complex structure `J`, let `α` be a circle
connection form on `P → M` of curvature `-(2π) σ`, let `0 < k`, and let `s` be a smooth section
of `PowerBundle P k` whose derivative for a covariant derivative `D` has, at each zero, a
complex-antilinear part smaller than its complex-linear part, for the metric of `(σ, J)`. Let `Z`
be its zero set, assumed nonempty, modelled on `E'` with `dim E' + 2 = dim E`, with inclusion
`ι`, and `S` the unit circle bundle of `PowerBundle (ι *ᵖ P) k`, with projection
`π v = ((ManifoldTotalSpace.homeomorph _ _).symm v).proj` to `Z`. Then there are a compact
manifold `W` with boundary, modelled on the half-space of dimension `n + 1`, a form `σ_W` and a
field `Y` making `W` a strong filling with `U = univ`, a continuous map `q : W → M`, a
diffeomorphism `e` of `∂W` onto `S`, a diffeomorphism `Ψ` of the charted interior of `W` onto
the complement `nonzeroOpens hs` of `Z`
(`coe_nonzeroOpens_eq_compl_range_ofTransverseSection`), and a function `h : M → ℝ`, smooth on
that complement, such that
* `q` is `Ψ` on the interior;
* `Ψ` pulls the restriction of `σ` back to that of `σ_W`;
* `Ψ` pulls the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` of `σ` back to the
  restriction of `ι_Y σ_W` to the interior;
* on the boundary, `q x = ι (π (e x))`.

Compared with Giroux's statement: he takes `M ∖ Z` with a Liouville form that differs from the
primitive `λ_s = -(2πk)⁻¹ β` of `σ` by an exact form `dh` supported near `Z`, `β` being the
connection one-form of the unit section `s / ‖s‖`, and makes it the interior of a compact
Liouville domain. Here the Liouville domain is the strong filling `W` with `U = univ`, its
Liouville form on the interior is `λ'`, and the compactification is made explicit by `q` and
`e`: `∂W` is identified with `S`, and `S` with the unit circle bundle of the normal bundle of `Z`
through `circleBundleDiffeomorph` onto the unit vectors of `PowerBundle (ι *ᵖ P) k`, the
identification of `PowerBundle (ι *ᵖ P) k` with `ι *ᵖ PowerBundle P k` (Tau Ceti's
`TauCeti.AssociatedBundle.pullbackDiffeomorph`), and the inverse of
`normalSpaceEquivOfTransverseSection`, for the fibre metric carried along it; `q` then collapses
each circle onto its base point. The normalization is Giroux's: `Z` is dual to the Euler class
of `PowerBundle P k` (`dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`), whose real
image is `k [σ]` by Chern–Weil, since `α` has curvature `-(2π) σ`. The hypothesis that `Z` is
nonempty holds whenever `M` is: otherwise `λ_s` would be a primitive of `σ` on all of the closed
manifold `M`. It is not derived here. -/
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
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
      (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, 𝓘(ℝ, E').prod (𝓡 1)⟯
        ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ))
      (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs)
      (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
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
      ∀ x : (𝓡∂ (n + 1)).boundary W,
        q x = ι ((ManifoldTotalSpace.homeomorph _ _).symm (e x)).proj := by
  intro ι
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (PowerBundle.finrank_eq_one P k) D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  have := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  have hι := (isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
    (PowerBundle.finrank_eq_one P k) D hs hdom hE).hasSymplecticTangentImages
  -- The tube `Φ` around `Z`.
  obtain ⟨c, -, hc0, Φ, -, hΦ, hΦσ⟩ :=
    exists_partialDiffeomorph_discBundle_zeroSet hk.ne' hα hσ hc hασ D hs hdom hE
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
    exact totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt hk.ne' hα hσ hc hασ
      D hs hdom hE hc0 (by exact hΦ) z φ
  -- The slice `r = 0` lies in `polarQuotientOpens`.
  have hX (φ) : (φ, 0) ∈ polarQuotientOpens Φ hs h0 := by
    refine mk_zero_mem_polarQuotientOpens_iff.2 ⟨(hΦ _).1, fun h ↦ ?_⟩
    have key := hŝ φ
    rw [h] at key
    generalize Φ (discBundlePolar _ k (φ, 0)) = x at key
    obtain ⟨rfl, hv⟩ := TotalSpace.mk.inj key
    exact smul_ne_zero (Real.sqrt_pos.2 (hc0 _)).ne'
      (((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame.map_ne_zero_iff.2 one_ne_zero)
      ((AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ ι.toContMDiffMap _).injective
          ((eq_of_heq hv).symm.trans (map_zero _).symm))
  have hcurv := hα.smul_curvature_mpullback_pullbackLift ι.toContMDiffMap hασ k
  -- Giroux's Lemma 7: the corrected primitive near `Z`.
  obtain ⟨h, r₁, hr₁, -, hh, hbandr, hprim⟩ :=
    exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive ι.toContMDiffMap hk.ne' hα hασ hcurv
      (by exact hΦσ) hs h0 hX (fun φ ↦ Real.sqrt_pos.2 (hc0 _)) hŝ
  have hτ := (hι.isSymplectic_mpullback hσ ι.contMDiff
    (ι.isImmersion.mfderiv_injective (by simp))).isNondegenerate
  have hzero (x : M) (hx : s x = 0) :
      ∃ z, Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = x :=
    ⟨⟨x, hx⟩, (hΦι _).trans (by rw [SmoothEmbedding.coe_ofTransverseSection])⟩
  obtain ⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ, hW, hqΨ, hΨσ, hΨl, hqe⟩ :=
    exists_isStrongFilling_interior_diffeomorph_nonzeroOpens ι.toContMDiffMap hn hk hα hασ hcurv
      (by exact hτ) (by exact hΦσ) hs h0 hzero (hσ.isNondegenerate.mpullback_subtype_val _) hh
      hr₁ hbandr hprim
  refine ⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ, h, hh, hW, hqΨ, hΨσ, hΨl, fun x ↦ ?_⟩
  rw [hqe, discBundlePolar_zero 𝓘(ℝ, E')]
  exact hΦι _

end PowerBundle

end SymplecticGeometry

end

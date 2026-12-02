/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.DiscBundle.Symplectic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Tube
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.ZeroSet
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# The disc bundle decomposition of the complement of a zero set

This file proves Giroux's Corollary 8 in the setting of Section A of [Giroux2017], the setting of
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_compl_zeroSet` (Giroux's Proposition 5):
a closed symplectic manifold `(M, σ)` with a compatible `J`, a prequantum circle bundle `P` with
connection form `α` of curvature `-(2π) σ`, and a smooth section `s` of `PowerBundle P k`,
`0 < k`, whose derivative at each zero has a smaller complex-antilinear than complex-linear part,
with zero set `Z` and inclusion `ι = SmoothEmbedding.ofTransverseSection …`.

Besides the strong filling of Proposition 5, for the same function `h`, there are an open set
`V` of `M` and a symplectic diffeomorphism `Θ` from the whole disc bundle of area `1/k` of
`PowerBundle (ι *ᵖ P) k` onto `V`, from the model form to `σ`, that sends the zero section to
`ι`, pulls the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` back to the model
primitive `spherePrimitive` on the punctured disc bundle, and whose complement in `M ∖ Z` is the
set of points from which an integral curve of the Liouville field `X'` of `λ'` starts that is
defined for all times `t ≥ 0`.

The proof feeds the data of Section A into the abstract statement
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens`
exactly as the proof of `exists_isStrongFilling_compl_zeroSet` feeds them into
`exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`: the symplectic tube `Φ` of
`exists_partialDiffeomorph_discBundle_zeroSet` around `Z`, its Hadamard quotient on the slice
`r = 0` (`totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt`), and the corrected
primitive of Giroux's Lemma 7 (`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`).

## Main results

* `SymplecticGeometry.PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet`: Giroux's
  Corollary 8.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Proposition 5 and Corollary 8.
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

section Tube

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] [CompactSpace B]
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

omit [SecondCountableTopology M] in
/-- `exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens` for a tube `Ψ` whose
zero section is `f`: the boundary of the filling and the zero section of `Θ` are then described
by `f`. A step of the proof of `exists_discBundleOpens_diffeomorph_compl_zeroSet`. -/
private theorem exists_isStrongFilling_and_discBundleOpens_diffeomorph_of_zeroSection {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1)
    (hk : 0 < k) (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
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
    (hΨf : ∀ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = f b)
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hzero : ∀ x, s x = 0 → ∃ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = x)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hbandr : {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v]) :
    (∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
      (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, IB.prod (𝓡 1)⟯
        ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
      (Ψ' : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs),
      IsStrongFilling σW univ Y ∧
      (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ' x) ∧
      SmoothTwoForm.IsSymplecticMap
        (SmoothForm.mpullback Subtype.val
          ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
        (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) Ψ' ∧
      mpullback (𝓡 (n + 1)) I Ψ'
          (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
            ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val =
        mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y σW.val) ∧
      ∀ x : (𝓡∂ (n + 1)).boundary W,
        q x = f ((ManifoldTotalSpace.homeomorph _ _).symm (e x)).proj) ∧
    ∃ (V : TopologicalSpace.Opens M)
      (Θ : discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V),
      (∀ b, (Θ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) : M) = f b) ∧
      SmoothTwoForm.IsSymplecticMap
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f))))
        (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) Θ ∧
      (∀ φ r, 0 < r → π * k * r ^ 2 < 1 →
        ∃ hx : (Θ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) : M) ∈ nonzeroOpens hs,
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r),
            (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
                ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
                ⟨_, hx⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
                  (fun p ↦ (Θ (discBundlePolar ((f : B → M) *ᵖ P) k p) : M)) (φ, r) v] =
              (spherePrimitive k (hα.mpullback_pullbackLift f)).val (φ, r) ![v]) ∧
      ∀ x : nonzeroOpens hs, (x : M) ∉ V ↔
        ∃ γ : ℝ → nonzeroOpens hs, γ 0 = x ∧
          IsMIntegralCurveOn γ (correctedLiouvilleField k α hα hs hσ hh) (Ici 0) := by
  obtain ⟨⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ', hW, hqΨ, hΨσ, hΨl, hqe⟩, V, Θ, hΘ0, hΘ⟩ :=
    exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens f hn hk hα hασ hcurv hτ hΨ
      hs h0 hzero hσ hh hr₁ hbandr hprim
  refine ⟨⟨W, iW, cW, mW, kW, σW, Y, q, e, Ψ', hW, hqΨ, hΨσ, hΨl, fun x ↦ ?_⟩, V, Θ,
    fun b ↦ (hΘ0 b).trans (hΨf b), hΘ⟩
  rw [hqe, discBundlePolar_zero IB, hΨf]

end Tube

/-- **Giroux's Corollary 8.** In the setting of `exists_isStrongFilling_compl_zeroSet`
(Giroux's Proposition 5), with `Z` the zero set of `s`, `ι` its inclusion and `S`, `π` as
there, there is a function `h : M → ℝ`, smooth on the complement `nonzeroOpens hs` of `Z`, such
that
* the conclusion of `exists_isStrongFilling_compl_zeroSet` holds for this `h`: a compact strong
  filling `W` with `U = univ`, a continuous map `q : W → M`, a diffeomorphism `e` of `∂W` onto
  `S` and a diffeomorphism `Ψ` of the interior of `W` onto `nonzeroOpens hs`, with `q = Ψ` on the
  interior, `Ψ` symplectic, `Ψ` pulling `λ' = zeroSetPrimitive α k hα hs - dh` back to the
  Liouville form `ι_Y σ_W`, and `q x = ι (π (e x))` on `∂W`;
* and there are an open set `V` of `M` and a diffeomorphism `Θ` from the disc bundle
  `discBundleOpens (ι *ᵖ P) k` of area `1/k` onto `V` such that
  * `Θ` sends the point of the zero section over `z ∈ Z` to `ι z`;
  * `Θ` is a symplectic map from the restriction of the model form `modelForm k (ι^* σ) _` to
    the restriction of `σ` to `V`;
  * at `(φ, r)` with `0 < r` and `π k r² < 1`, the point `Θ (discBundlePolar (φ, r))` lies off
    `Z`, and `Θ ∘ discBundlePolar` pulls `λ'` back to the model primitive `spherePrimitive`
    there;
  * a point `x` off `Z` lies outside `V` exactly when some integral curve of the Liouville field
    `X' = correctedLiouvilleField` of `λ'`, defined on `[0, ∞)`, starts at `x`.

Compared with Giroux's statement: he cuts `M` into a Liouville domain and a standard symplectic
disc bundle neighbourhood of `Z`, glued along their common boundary. Here the Liouville domain
is the filling `W` of Proposition 5, whose boundary `q` collapses onto `Z`, and the disc bundle
is the whole open disc bundle of area `1/k`, embedded by `Θ` onto the complement of the skeleton
of `X'`, the set of points whose forward orbit exists for all times. Giroux's two pieces are
recovered for each `0 < δ < 1/k`: `Θ` of the closed disc bundle of area `δ`, and the rest of
`M`, a compact subset of `M ∖ Z` containing the skeleton, which the backward flow of `X'` takes
into every neighbourhood of it. Since `Θ` pulls `λ'` back to `spherePrimitive`, it carries the
model Liouville field to `X'` on the punctured disc bundle. -/
theorem exists_discBundleOpens_diffeomorph_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hk : 0 < k) (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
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
    [Nonempty M] :
    letI := transverseZeroSetChartedSpace (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs
      (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) (PowerBundle.finrank_eq_one P k) D
        (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
        (ManifoldTotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :=
      inferInstance
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∃ (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
      (∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
        (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
        (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, 𝓘(ℝ, E').prod (𝓡 1)⟯
          ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ))
        (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs),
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
          q x = ι ((ManifoldTotalSpace.homeomorph _ _).symm (e x)).proj) ∧
      ∃ (V : TopologicalSpace.Opens M)
        (Θ : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k
          ≃ₘ⟮𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k), I⟯ V),
        (∀ z, (Θ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) : M) =
          ι z) ∧
        SmoothTwoForm.IsSymplecticMap
          (SmoothForm.mpullback
            (Subtype.val : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k → _)
            contMDiff_subtypeVal
            (modelForm k (SmoothForm.mpullback ι ι.contMDiff σ)
              (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift ι.toContMDiffMap))))
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) Θ ∧
        (∀ φ r, 0 < r → π * k * r ^ (2 : ℕ) < 1 →
          ∃ hx : (Θ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k
              (φ, r)) : M) ∈ nonzeroOpens hs,
            ∀ v : TangentSpace ((𝓘(ℝ, E').prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r),
              (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
                  ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
                  ⟨_, hx⟩
                  ![mfderiv ((𝓘(ℝ, E').prod (𝓡 1)).prod 𝓘(ℝ)) I
                    (fun p ↦ (Θ (discBundlePolar
                      ((ι.toContMDiffMap : _ → M) *ᵖ P) k p) : M))
                    (φ, r) v] =
                (spherePrimitive k (hα.mpullback_pullbackLift ι.toContMDiffMap)).val (φ, r)
                  ![v]) ∧
        ∀ x : nonzeroOpens hs, (x : M) ∉ V ↔
          ∃ γ : ℝ → nonzeroOpens hs, γ 0 = x ∧
            IsMIntegralCurveOn γ (correctedLiouvilleField (σ := σ) k α hα hs
              (hσ.isNondegenerate.mpullback_subtype_val _) hh) (Ici 0) := by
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
  have hcurv := hα.smul_curvature_mpullback_pullbackLift ι.toContMDiffMap hασ k
  -- Giroux's Lemma 7: the corrected primitive near `Z`.
  obtain ⟨h, r₁, hr₁, -, hh, hbandr, hprim⟩ :=
    exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive ι.toContMDiffMap hk.ne' hα hασ hcurv
      (by exact hΦσ) hs h0 (fun z ↦ (hΦ z).1) (fun φ ↦ Real.sqrt_pos.2 (hc0 _)) hŝ
  have hτ := (hι.isSymplectic_mpullback hσ ι.contMDiff
    (ι.isImmersion.mfderiv_injective (by simp))).isNondegenerate
  have hzero (x : M) (hx : s x = 0) :
      ∃ z, Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = x :=
    ⟨⟨x, hx⟩, (hΦι _).trans (by rw [SmoothEmbedding.coe_ofTransverseSection])⟩
  have hσ' := hσ.isNondegenerate.mpullback_subtype_val (nonzeroOpens hs)
  exact ⟨h, hh, exists_isStrongFilling_and_discBundleOpens_diffeomorph_of_zeroSection
    ι.toContMDiffMap hn hk hα hασ hcurv hτ hΦσ hs hΦι h0 hzero hσ' hh hr₁ hbandr hprim⟩

end PowerBundle

end SymplecticGeometry

end

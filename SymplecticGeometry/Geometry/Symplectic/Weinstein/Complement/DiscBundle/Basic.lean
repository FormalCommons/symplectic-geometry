/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.DiscBundle.Symplectic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Pullback.SmoothEmbedding
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.ZeroSet

/-!
# The disc bundle decomposition of the complement of a zero set

This file proves Giroux's Corollary 8 in the setting of Section A of [Giroux2017], the setting of
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_compl_zeroSet` (Giroux's Proposition 5):
a closed symplectic manifold `(M, σ)` with a compatible `J`, a prequantum circle bundle `P` with
connection form `α` of curvature `-(2π) σ`, and a smooth section `s` of `PowerBundle P k`,
`0 < k`, whose derivative at each zero has a smaller complex-antilinear than complex-linear part,
with zero set `Z` and inclusion `ι = SmoothEmbedding.ofNormDbarLt …`.

Besides the strong filling of Proposition 5 (`SymplecticGeometry.HasCollapsingFilling`), for the
same function `h`, there are (`SymplecticGeometry.PowerBundle.HasDiscBundleEmbedding`) an open
set `V` of `M` and a symplectic diffeomorphism `Θ` from the whole disc bundle of area `1/k` of
`PowerBundle (ι *ᵖ P) k` onto `V`, from the model form to `σ`, that sends the zero section to
`ι`, pulls the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` back to the model
primitive `spherePrimitive` on the punctured disc bundle, and whose complement in `M ∖ Z` is the
set of points from which an integral curve of the Liouville field `X'` of `λ'` starts that is
defined for all times `t ≥ 0`.

The proof feeds the data of Section A, as
`SymplecticGeometry.PowerBundle.exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`
gives them, into the abstract statement
`SymplecticGeometry.PowerBundle.exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens`
just as the proof of `exists_isStrongFilling_compl_zeroSet` feeds them into
`exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`.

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

/-- Tau Ceti's line `ℂ` on which the circle acts through the character `z ↦ zᵏ`. -/
local notation "𝕃[" k "]" => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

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

/-- **Giroux's Corollary 8.** In the setting of `exists_isStrongFilling_compl_zeroSet`
(Giroux's Proposition 5), with `Z` the zero set of `s`, `ι` its inclusion, `S` as there and
`pr : S → Z` its projection (`π` there), there is a function `h : M → ℝ`, smooth on the
complement `nonzeroOpens hs` of `Z`, such that
* `h` is small, as in `exists_isStrongFilling_compl_zeroSet`: its support closure lies in the
  given neighbourhood `U` of `Z`, and `‖s x‖ * ‖dh x‖ ≤ ε` off `Z`, for the given `ε > 0`;
* the filling conclusion `HasCollapsingFilling` of `exists_isStrongFilling_compl_zeroSet` holds
  for this `h`: a compact manifold `W` with a form `σ_W` and a field `Y` making all of `W` a
  strong filling (`IsStrongFilling σW univ Y`), a continuous map `q : W → M`, a diffeomorphism
  `e` of `∂W` onto `S` and a diffeomorphism `Ψ` of the interior of `W` onto `nonzeroOpens hs`,
  with `q = Ψ` on the interior, `Ψ` symplectic, `Ψ` pulling
  `λ' = zeroSetPrimitive α k hα hs - dh` back to the Liouville form `ι_Y σ_W`,
  `q x = ι (pr (e x))` on `∂W`, and a height `H` on `W`;
* and `HasDiscBundleEmbedding` holds for `λ'`, its Liouville field and `ι`: there are an open
  set `V` of `M` and a diffeomorphism `Θ` from the disc bundle `discBundleOpens (ι *ᵖ P) k` of
  area `1/k` onto `V` such that
  * `Θ` sends the point of the zero section over `z ∈ Z` to `ι z`;
  * `Θ` is a symplectic map from the restriction of the model form `modelForm k (ι^* σ) _` to
    the restriction of `σ` to `V`;
  * at `(φ, r)` with `0 < r` and `π k r² < 1`, the point `Θ (discBundlePolar (φ, r))` lies off
    `Z`, and `Θ ∘ discBundlePolar` pulls `λ'` back to the model primitive `spherePrimitive`
    there;
  * a point `x` off `Z` lies outside `V` exactly when some integral curve of the Liouville field
    `X' = correctedLiouvilleField` of `λ'`, defined on `[0, ∞)`, starts at `x`.

Compared with Giroux's statement: his Corollary 8 takes any symplectic hypersurface of degree
`k` and any Liouville compactification of its complement, and says that the complement of the
skeleton has full measure and is a standard symplectic disc bundle of area `1/k`. This theorem
gives the second claim, for the skeleton of `X'`, the set of points off `Z` whose forward orbit
exists for all times: `Θ` maps the whole open disc bundle of area `1/k` onto its complement `V`.
It does so only for the zero set of a section `s` satisfying `hdom`, not for every symplectic
hypersurface of degree `k`, and only for the one compactification built here, the filling `W`
of Proposition 5, whose boundary `q` collapses onto `Z`; and it says nothing of measure.
`ERRATA.md` records this as *Giroux's Corollary 8 for one compactification, without full
measure*, and the restriction to zero sets as *Giroux's Proposition 5 only for zero sets of
sections*. The disc bundle here carries the linear fibre coordinate of the line bundle, not the
polar coordinate of the published text, in which the form is not smooth on the zero section;
`ERRATA.md` explains this under *Giroux's standard disc bundle in a radial coordinate*. Since
`Θ` pulls `λ'` back to `spherePrimitive`, it carries the model Liouville field to `X'` on the
punctured disc bundle. It follows that for each `0 < δ < 1/k`, `M` is the union
of `Θ` of the closed disc bundle of area `δ`, a neighbourhood of `Z`, and `M ∖ Θ(D_δ)`, with
`D_δ` the open disc bundle of area `δ`, a compact subset of `M ∖ Z` that contains the skeleton
and that the backward flow of `X'` takes into every neighbourhood of it; the two pieces meet
along `Θ` of the circle bundle of area `δ`. -/
theorem exists_discBundleOpens_diffeomorph_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hk : 0 < k) (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * π) • σ)
    (D : CovariantDerivative I (𝕃[k]) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) ∞ fun x ↦ TotalSpace.mk' (𝕃[k]) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ (𝕃[k]) = finrank ℝ E)
    {U : Set M} (hU : U ∈ 𝓝ˢ {x | s x = 0}) {ε : ℝ} (hε : 0 < ε) [Nonempty M] :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    ∃ (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
      tsupport h ⊆ U ∧
      (letI := hc.riemannianBundle
        ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) ∧
      HasCollapsingFilling n σ (nonzeroOpens hs)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
        (𝓘(ℝ, E').prod (𝓡 1))
        (fun φ : ManifoldTotalSpace Circle
            (Fiber ℂ (𝕃[k]) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ) ↦
          ι (ManifoldTotalSpace.proj _ _ φ)) ∧
      HasDiscBundleEmbedding ι ι.contMDiff k σ hα
        (SmoothForm.mpullback ι ι.contMDiff σ)
        (nonzeroOpens hs)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
        (correctedLiouvilleField (σ := σ) k α hα hs
          (hσ.isNondegenerate.mpullback_subtype_val _) hh)
        fun z ↦ ι z := by
  intro ι
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  obtain ⟨hτ, Φ, h0, h, hh, r₁, hΦσ, hΦι, hzero, hr₁, hbandr, hprim, hhU, hsmall⟩ :=
    exists_tube_and_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive hk.ne' hα hσ hc hασ D hs
      hdom hE hU hε
  have hcurv := hα.smul_curvature_mpullback_pullbackLift ι ι.contMDiff
    hασ k
  have hσ' := hσ.isNondegenerate.mpullback_subtype_val (nonzeroOpens hs)
  obtain ⟨hF, hΘ⟩ := exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens
    ι ι.contMDiff hn hk hα hασ hcurv hτ hΦσ hs h0 hzero hσ' hh hr₁
    hbandr hprim
  refine ⟨h, hh, hhU, hsmall, hF.congr fun φ ↦ ?_, hΘ.congr hΦι⟩
  rw [discBundlePolar_zero 𝓘(ℝ, E')]
  exact hΦι _

end PowerBundle

end SymplecticGeometry

end

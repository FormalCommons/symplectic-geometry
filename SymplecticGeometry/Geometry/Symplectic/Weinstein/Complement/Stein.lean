/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Weinstein
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Domain
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints

/-!
# The Stein structure of the complement of a zero set

Let `(M, σ, J)` and `s` be as in
`SymplecticGeometry.PowerBundle.exists_isWeinsteinDomain_compl_zeroSet`: a closed manifold with a
symplectic form and a compatible almost complex structure, and a `κ`-quasiholomorphic section `s`
of `PowerBundle P k`, `κ < 1`, such that `φ = -log ‖s‖` is Morse on the complement of the zero set
`Z` of `s`. This file puts a complex structure on that complement, with a negative strictly
plurisubharmonic potential of `σ` and a Stein function, following the corrected reading of
Giroux's Section C recorded in `ERRATA.md`.

## Main results

* `SymplecticGeometry.PowerBundle.exists_isSteinFunction_compl_zeroSet`: given a complex vector
  space `F` of real dimension `n + 1`, there are a complex manifold `N` modelled on `F`, a smooth
  function `ψ < 0` on `N`, strictly plurisubharmonic everywhere with compact sublevels
  `{ψ ≤ -ε}`, `ε > 0`, and a diffeomorphism `e` from `N` onto the complement of `Z` pulling `σ`
  back to the form `ω_ψ = d(-dψ ∘ i)` of `ψ`. The function `ψ` has finitely many critical points,
  all in one sublevel `{ψ ≤ -ε}` with `ε > 0`, so none near `Z`, and `-log (-ψ)` is a Stein
  function with the same critical points.

## Implementation notes

Row 26 (`exists_isWeinsteinDomain_compl_zeroSet`) gives a compact Weinstein domain `W` and a
symplectic diffeomorphism `Ψ` from its interior onto the complement of `Z`. The interior of `W` is
diffeomorphic to a complex manifold `N` with a negative potential `ψ` of the restricted form
(`SymplecticGeometry.IsWeinsteinDomain.exists_diffeomorph_interior_mpullback_eq`), and `e` is the
inverse of that diffeomorphism followed by `Ψ`. The Stein function and its critical points come
from `SymplecticGeometry.isSteinFunction_neg_log_neg` and
`SymplecticGeometry.criticalPoints_neg_log_comp`.

The function `ψ` itself is not a Stein function: it is proper only as a map to `(-∞, 0)`, and on a
noncompact complement its image lies in a compact interval of `ℝ` without being compact. The
`ε`-conjunct states that no critical point lies near `Z`: the complement in `M` of the compact set
`e '' (ψ ⁻¹' Iic (-ε))` is an open neighbourhood of `Z` without critical points.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section C, the proof
  of Theorem 1
-/

public section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold
open Set Module TauCeti TauCeti.SmoothAlmostComplexStructure Bundle

namespace SymplecticGeometry.PowerBundle

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

universe u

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

/-- **The Stein structure of the complement of a zero set.** Let `M`, `σ`, `J`, `α`, `k > 0` and
`s` be as in `exists_isWeinsteinDomain_compl_zeroSet`: `M` is a nonempty closed manifold of
dimension `n + 1`, `s` is `κ`-quasiholomorphic with `κ < 1`, and every critical point of
`-log ‖s‖` on the complement `nonzeroOpens hs` of the zero set of `s` is nondegenerate. Let `F`
be a finite-dimensional complex normed space of real dimension `n + 1`. Then there are a complex
manifold `N` modelled on `F`, a smooth function `ψ` on `N` and a diffeomorphism `e` of `N` onto
`nonzeroOpens hs` such that
* `ψ < 0`, `ψ` is strictly plurisubharmonic at every point, and every `ψ ⁻¹' Iic (-ε)`,
  `ε > 0`, is compact;
* `e` pulls the restriction of `σ` back to the form `ω_ψ = d(-dψ ∘ i)` of `ψ`;
* `ψ` has finitely many critical points, all in `ψ ⁻¹' Iic (-ε)` for some `ε > 0`;
* `-log (-ψ)` is a Stein function on `N`, with the same critical points as `ψ`. -/
theorem exists_isSteinFunction_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1) (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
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
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) [Nonempty M]
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s)
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hF : finrank ℝ F = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℂ, F) ∞ N) (ψ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
      (e : N ≃ₘ⟮𝓘(ℝ, F), I⟯ nonzeroOpens hs),
      (∀ p, ψ p < 0) ∧ (∀ p, IsManifoldStrictlyPlurisubharmonicAt F ψ p) ∧
      (∀ ε > 0, IsCompact (ψ ⁻¹' Iic (-ε))) ∧
      SmoothForm.mpullback e e.contMDiff
          (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) =
        mextDerivₗ 𝓘(ℝ, F) 1 ((ofComplexManifold F N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ψ))) ∧
      (criticalPoints 𝓘(ℝ, F) ψ).Finite ∧
      (∃ ε > 0, criticalPoints 𝓘(ℝ, F) ψ ⊆ ψ ⁻¹' Iic (-ε)) ∧
      IsSteinFunction F (fun p ↦ -Real.log (-ψ p)) ∧
      criticalPoints 𝓘(ℝ, F) (fun p ↦ -Real.log (-ψ p)) = criticalPoints 𝓘(ℝ, F) ψ := by
  obtain ⟨W, _, _, _, _, σW, Y, f, c, -, -, Ψ, hW, -, hΨσ, -⟩ :=
    exists_isWeinsteinDomain_compl_zeroSet hn hk hα hσ hc hασ D hs hdom hE hκ₁ hq hmorse
  have : T2Space W := sorry
  obtain ⟨N, _, _, _, ψ, e₁, hneg, hpsh, hK, hω, hfin, hε⟩ :=
    hW.exists_diffeomorph_interior_mpullback_eq hF
  -- `Ψ` pulls `σ°` back to `σW°`, which `e₁` pulls `ω_ψ` back to; so `e₁⁻¹ ≫ Ψ` pulls `σ°`
  -- back to `ω_ψ`.
  rw [SmoothTwoForm.isSymplecticMap_iff_mpullback_eq Ψ.contMDiff] at hΨσ
  have hform : SmoothForm.mpullback (e₁.symm.trans Ψ) (e₁.symm.trans Ψ).contMDiff
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) =
      mextDerivₗ 𝓘(ℝ, F) 1 ((ofComplexManifold F N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ψ))) := by
    rw [SmoothForm.mpullback_congr _ (Ψ.contMDiff.comp e₁.symm.contMDiff)
      (Diffeomorph.coe_trans e₁.symm Ψ),
      ← SmoothForm.mpullback_mpullback _ _ e₁.symm.contMDiff Ψ.contMDiff, hΨσ, ← hω,
      SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ contMDiff_id
        (funext e₁.apply_symm_apply : ⇑e₁ ∘ ⇑e₁.symm = id), SmoothForm.mpullback_id,
      LinearMap.id_apply]
  have hψd : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ) fun p ↦ -ψ p :=
    (ψ.contMDiff.neg).mdifferentiable (by simp)
  refine ⟨N, _, _, ‹_›, ψ, e₁.symm.trans Ψ, hneg, hpsh, hK, hform, hfin, hε,
    isSteinFunction_neg_log_neg ψ.contMDiff hneg hpsh hK, ?_⟩
  exact (criticalPoints_neg_log_comp hψd fun p ↦ (neg_pos.2 (hneg p)).ne').trans
    criticalPoints_neg

end SymplecticGeometry.PowerBundle

end

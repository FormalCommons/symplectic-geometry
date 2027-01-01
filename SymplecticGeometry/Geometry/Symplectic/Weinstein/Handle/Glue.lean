/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StandardSphere
import TauCeti.Geometry.Contact.Legendrian.Germ
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph

/-!
# Gluing a critical Weinstein handle

This file builds the attachment of a critical Weinstein handle of index `k + 1` to a Weinstein
domain `W` of dimension `2 (k + 1)` along a sphere `Λ : Sᵏ → ∂W` that is horizontal for the
contact form `fillingContactForm` of `∂W`.

## Legendrian neighbourhoods

The first step identifies a neighbourhood of the sphere in `∂W` with a neighbourhood of the
attaching sphere of the standard handle in its lower level, by a strict contactomorphism that
carries one parametrization to the other
(`SymplecticGeometry.exists_diffeomorph_opens_mpullback_eq_modelHandle`). It is stated for any
boundaryless manifold `N` of dimension `2 k + 1` with a contact form `α`, Hausdorff and second
countable, such as `∂W` with `fillingContactForm σ Y`
(`SymplecticGeometry.IsStrongFilling.isContactForm_fillingContactForm`).

* A smooth embedding of `Sᵏ` into `N`, horizontal for `ker α`, is Legendrian, since `Sᵏ` has
  dimension `k` (`TauCeti.isLegendrianImmersion_iff_finrank_le`).
* The attaching sphere `u ↦ ι₀ (√(c / a) • u)` of the standard handle `modelHandle (k + 1) 0 a b`
  is a Legendrian embedding into the boundary of the sublevel `{modelHandle (k + 1) 0 a b ≤ -c}`
  (`SymplecticGeometry.exists_isLegendrianEmbedding_modelHandle`).
* Tau Ceti's strict contactomorphism of Legendrian neighbourhood germs,
  `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`,
  applied to the two embeddings and the identity of `Sᵏ` gives a partial diffeomorphism, which
  is a diffeomorphism between its source and its target
  (`TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff`).

Neither theorem needs positive dimension, so the case `k = 0`, where the spheres are pairs of
points on curves, needs no separate argument.

## Main results

* `SymplecticGeometry.exists_diffeomorph_opens_mpullback_eq_modelHandle`: the strict
  contactomorphism of neighbourhoods of the two spheres.

## References

* [A. Weinstein, *Contact surgery and symplectic handlebodies*][Weinstein1991]
* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §6
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.3, for the standard handle.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  109, Cambridge University Press, 2008, §2.5 (cited by Tau Ceti's proof of the neighbourhood
  germ theorem).
-/

public section

open Function Metric Module Set TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {k n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- **Legendrian neighbourhoods of an attaching sphere and of the standard handle's sphere.**
Let `α` be a contact form on a boundaryless manifold `N`, Hausdorff and second countable, of the
dimension `n = 2 k + 1` of the levels of the standard handle of index `k + 1` in `ℂᵏ⁺¹`, and let
`Λ : Sᵏ → N` be a smooth embedding of the unit sphere of `ℝᵏ⁺¹`, horizontal for `ker α`. For
`0 < a`, `0 < b` and `0 < c`, give the boundary `∂W'` of the sublevel
`W' = {modelHandle (k + 1) 0 a b ≤ -c}` the contact form `α' = fillingContactForm σ X` of the
strong filling `isStrongFilling_modelHandle`. Then there are open sets `V ⊇ Λ (Sᵏ)` of `N` and
`V'` of `∂W'`, and a diffeomorphism `Ψ : V ≃ V'` that pulls `α'` back to `α` and carries `Λ u` to
the point `ι₀ (√(c / a) • u)` of the attaching sphere of the handle.

For `N = ∂W`, the boundary of a Weinstein domain with its contact form `fillingContactForm`, this
identifies a neighbourhood of a horizontal sphere in `∂W` with a neighbourhood of the attaching
sphere in the lower level of the handle, the first step of Weinstein's handle attachment
[Weinstein1991], as in [GirouxPardon2017], §6. -/
theorem exists_diffeomorph_opens_mpullback_eq_modelHandle {α : SmoothForm (𝓡 n) N ℝ 1}
    (hα : α.IsContactForm) {Λ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → N}
    (hΛ : Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 n) ∞ Λ)
    (hΛα : IsHorizontalMap (𝓡 k) α.kerDistribution Λ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c)
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff
    ∃ (V : Opens N) (V' : Opens ((𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c}))
      (Ψ : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ V'),
      range Λ ⊆ V ∧
      (∀ u (hu : Λ u ∈ V), (((Ψ ⟨Λ u, hu⟩ : (𝓡∂ (n + 1)).boundary
          {p | modelHandle (k + 1) 0 a b p ≤ -c}) : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
            EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
        modelDisc (k + 1) 0 (√(c / a) • (u : EuclideanSpace ℝ (Fin (k + 1))))) ∧
      SmoothForm.mpullback Ψ Ψ.contMDiff (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
          (fillingContactForm
            (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
                (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
                (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff)
              ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
                (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth)
            (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection)) =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal α := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have := isManifold_boundary (n := n) (k := 2) {p | modelHandle (k + 1) 0 a b p ≤ -c}
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨γ, hγ, hγL⟩ := exists_isLegendrianEmbedding_modelHandle ha hb hc hn
  -- `Λ` is Legendrian: it is horizontal and `Sᵏ` has half the dimension of `N` minus one.
  have hfin : n = 2 * k + 1 := by
    have : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
        2 * (k + 1) := by
      rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      ring
    omega
  have hΛL : IsLegendrianImmersion (𝓡 k) α.kerDistribution Λ := by
    have hD := SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution (n := 1) |>.1 hα
    refine (isLegendrianImmersion_iff_finrank_le hD le_rfl hΛ.isImmersion hΛα).2 ?_
    simp [hfin]
  have hΛe := SmoothEmbedding.coe_ofIsSmoothEmbedding Λ hΛ
  have hγe := SmoothEmbedding.coe_ofIsSmoothEmbedding γ hγL.isSmoothEmbedding
  obtain ⟨Φ, hsrc, hcomp, hpull⟩ :=
    SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion
      (.ofIsSmoothEmbedding Λ hΛ) (hΛe ▸ hΛL) (.ofIsSmoothEmbedding γ hγL.isSmoothEmbedding)
      (hγe ▸ hγL.toIsLegendrianImmersion) (Diffeomorph.refl (𝓡 k) _ ∞)
  rw [hΛe] at hsrc
  rw [hΛe, hγe] at hcomp
  refine ⟨⟨Φ.source, Φ.open_source⟩, ⟨Φ.target, Φ.open_target⟩, Φ.toDiffeomorphSourceTarget,
    hsrc, fun u hu ↦ ?_, (SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff Φ).2 hpull⟩
  have h : Φ (Λ u) = γ u := by simpa using congrFun hcomp u
  rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe, ← hγ u]
  exact congrArg (fun y : (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c} ↦
    ((y : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
      EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0))) h

end SymplecticGeometry

end

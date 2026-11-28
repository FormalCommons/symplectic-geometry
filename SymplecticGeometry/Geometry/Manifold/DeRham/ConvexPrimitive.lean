/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import Mathlib.Analysis.Calculus.MeanValue
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected

/-!
# Primitives of closed one-forms on convex open sets

Let `s` be a convex open subset of a finite-dimensional real normed space `F`, seen as a manifold,
and `φ` a closed smooth `1`-form on `s` with values in a complete space. If `φ` vanishes at the
points of a convex set `t ⊆ s`, then `φ` has a smooth primitive that vanishes on `t`
(`TauCeti.exists_mextDeriv_ofFunction_eq_of_convex_of_eq_zero`).

A convex set is simply connected (Tau Ceti's `Convex.isSimplyConnected`), so `φ` has a smooth
primitive `g` (Tau Ceti's `TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace`). The derivative
of `g` vanishes at the points of `t`, so `g` is constant on the convex set `t`, by the mean value
inequality (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`); subtracting that constant
gives the primitive.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields* (the Poincaré lemma for `1`-forms on star-shaped open sets).
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Primitives vanishing on a convex set.** Let `s` be an open convex set in a real normed
space of finite dimension, and let `φ` be a closed smooth `1`-form on `s` that vanishes at the
points of a convex set `t ⊆ s`. Then `φ = dh` for a smooth function `h` on `s` that vanishes at
the points of `t`. -/
theorem exists_mextDeriv_ofFunction_eq_of_convex_of_eq_zero {s : Opens F}
    (hs : Convex ℝ (s : Set F)) {t : Set F} (ht : Convex ℝ t) (hts : t ⊆ s)
    {φ : SmoothForm 𝓘(ℝ, F) s G 1} (hφ : SmoothForm.IsClosed φ)
    (hφt : ∀ z : s, (z : F) ∈ t → φ.val z = 0) :
    ∃ h : s → G, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ h ∧
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, F) h) = φ.val ∧ ∀ z : s, (z : F) ∈ t → h z = 0 := by
  classical
  rcases isEmpty_or_nonempty s with hse | ⟨⟨x₀, hx₀⟩⟩
  · exact ⟨0, contMDiff_const, funext fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z⟩
  have : SimplyConnectedSpace s := hs.isSimplyConnected ⟨x₀, hx₀⟩
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top
    φ.isSmoothForm ((SmoothForm.isClosed_def _).1 hφ)
  rw [RoughForm.eq_ofFunction ψ] at hψ hdψ
  set g : s → G := fun z ↦ ψ z 0
  have hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g := isSmoothForm_ofFunction_iff.1 hψ
  rcases t.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨g, hg, hdψ, fun _ h ↦ h.elim⟩
  -- Extended by `0` to `F`, `g` has zero derivative at the points of `t`.
  set g' : F → G := fun z ↦ if hz : z ∈ s then g ⟨z, hz⟩ else 0
  have hg' : g' ∘ (Subtype.val : s → F) = g := funext fun z ↦ dite_eq_left z.property
  have hg'd (z : F) (hz : z ∈ t) : HasFDerivWithinAt g' (0 : F →L[ℝ] G) t z := by
    have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g' z :=
      contMDiffAt_subtype_iff (U := s) (x := ⟨z, hts hz⟩).1 (by rw [← hg'] at hg; exact hg _)
    have h0 : fderiv ℝ g' z = 0 := by
      ext v
      refine (mfderiv_modelSpace_comp_subtypeVal_apply (f := g') (x := ⟨z, hts hz⟩) v).symm.trans ?_
      rw [hg', mextDeriv_ofFunction_apply_eq_zero_iff.1 ((congrFun hdψ _).trans (hφt _ hz))]
      -- The tangent space of `s` at `z` is `F`, and the two zero maps are the same map.
      rfl
    exact h0 ▸ ((hc.mdifferentiableAt (by simp)).differentiableAt).hasFDerivAt.hasFDerivWithinAt
  -- So `g` is constant on `t`, and `g - g y₀` is the primitive.
  have hy₀s : y₀ ∈ s := hts hy₀
  have hgc (z : s) (hz : (z : F) ∈ t) : g z = g ⟨y₀, hy₀s⟩ := by
    have h := ht.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g') (C := 0) hg'd
      (fun _ _ ↦ by simp) hy₀ hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact (congrFun hg' z).symm.trans (h.trans (congrFun hg' ⟨y₀, hy₀s⟩))
  refine ⟨fun z ↦ g z - g ⟨y₀, hy₀s⟩, hg.sub contMDiff_const, funext fun z ↦ ?_,
    fun z hz ↦ sub_eq_zero.2 (hgc z hz)⟩
  rw [← hdψ]
  exact mextDeriv_ofFunction_eq_of_eventuallyEq_add_const
    (Filter.Eventually.of_forall fun _ ↦ sub_eq_add_neg _ _)

end TauCeti

end

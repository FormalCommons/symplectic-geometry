/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Covering

/-!
# Forward orbits in the interior of a Weinstein domain and in its completion

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`, `Ŵ` the completion of its
Liouville domain, with Liouville field `Ŷ`, and `F` a function on `Ŵ` as in
`SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`, which makes `Ŵ` a
Weinstein manifold with flow `φ`. Write `Y'` for the restriction of `Y` to the interior of `W`
(Tau Ceti's `ModelWithCorners.restrictInterior`) and `j` for the inclusion of the interior in `Ŵ`.

The skeleton of `W` is the set of interior points from which an integral curve of `Y'` on
`[0, ∞)` starts. This file identifies these points with those of the interior whose forward orbit
under `φ` stays in `{F < c}`, and identifies the curves with the orbits.

The inclusion `j` is an injective local diffeomorphism carrying `Y'` to `Ŷ`, so a curve `Γ` in
the interior is an integral curve of `Y'` exactly when `j ∘ Γ` is one of `Ŷ`
(`SymplecticGeometry.IsStrongFilling.isMIntegralCurveOn_toCompletion_comp_iff`): one direction is
Tau Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`, the other Tau Ceti's
`IsLocalDiffeomorph.isMIntegralCurveOn_of_comp`, with `Γ` continuous since `j` is an open
embedding. Uniqueness of integral curves on `[0, ∞)`
(`IsMIntegralCurveOn.flowOf_eq_of_Ici`) then makes `j ∘ Γ` the orbit of `j (Γ 0)` at times
`t ≥ 0`, and that orbit stays in `{F < c}`, since `F < c` on the image of the interior
(`SymplecticGeometry.IsWeinsteinDomain.lt_of_mem_interior_completion`). Conversely, the points
of `Ŵ` where `F < c` are images of interior points
(`SymplecticGeometry.IsStrongFilling.exists_mem_interior_toCompletion_eq_of_lt`), since `F ≥ c`
on the end, and an orbit that stays there lifts to an integral curve of `Y'`.

`SymplecticGeometry.Geometry.Symplectic.Liouville.Skeleton` is about another set: the flow-out
of the boundary of `W` in its completion, the complement of the points whose forward orbit stays
in `W`.

## Main results

* `SymplecticGeometry.IsStrongFilling.isMIntegralCurveOn_toCompletion_comp_iff`: a curve in the
  interior of `W` is an integral curve of `Y'` exactly when its image in the completion is one of
  `Ŷ`.
* `SymplecticGeometry.IsStrongFilling.toCompletion_apply_eq_flow`: the image in the completion of
  an integral curve of `Y'` on `[0, ∞)` is, at each time `t ≥ 0`, the orbit under `φ` of the image
  of its initial point.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isMIntegralCurveOn_Ici_iff`: an interior point `x`
  is the initial point of an integral curve of `Y'` on `[0, ∞)` exactly when `F (φ_t (j x)) < c`
  for all `t ≥ 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

variable (h : IsStrongFilling σ univ Y)

/-- The inclusion of the interior of `W` in the completion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toCompletion_comp_subtypeVal :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (h.toCompletion ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → h.Completion) := fun p ↦
  ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior p).comp
    (hg := h.isLocalDiffeomorphAt_toCompletion p.property)

/-- The inclusion of the interior of `W` in the completion is an open embedding. -/
theorem isOpenEmbedding_toCompletion_comp_subtypeVal :
    Topology.IsOpenEmbedding
      (h.toCompletion ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → h.Completion) :=
  h.isLocalDiffeomorph_toCompletion_comp_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_injective
    (h.injective_toCompletion.comp Subtype.val_injective)

/-- The inclusion of the interior of `W` in the completion sends the restriction of `Y` to the
interior to the Liouville field of the completion. -/
theorem mfderiv_toCompletion_comp_subtypeVal_apply (p : (𝓡∂ (n + 1)).interior W) :
    mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (h.toCompletion ∘ Subtype.val) p
        ((𝓡∂ (n + 1)).restrictInterior Y p) =
      h.completionField (h.toCompletion p) := by
  rw [ModelWithCorners.mfderiv_comp_subtypeVal_interior p
    (h.contMDiff_toCompletion.mdifferentiableAt (by simp)), ModelWithCorners.restrictInterior_apply]
  exact h.mfderiv_toCompletion_apply p.val

/-- **Integral curves in the interior and in the completion.** A curve `Γ` in the interior of `W`
is an integral curve on `s` of the restriction of `Y` to the interior exactly when its image in
the completion is an integral curve on `s` of the Liouville field of the completion. -/
theorem isMIntegralCurveOn_toCompletion_comp_iff {Γ : ℝ → (𝓡∂ (n + 1)).interior W}
    {s : Set ℝ} :
    IsMIntegralCurveOn (h.toCompletion ∘ Subtype.val ∘ Γ) h.completionField s ↔
      IsMIntegralCurveOn Γ ((𝓡∂ (n + 1)).restrictInterior Y) s := by
  refine ⟨fun hΓ ↦ ?_, fun hΓ ↦ ?_⟩
  · refine h.isLocalDiffeomorph_toCompletion_comp_subtypeVal.isMIntegralCurveOn_of_comp
      (by simp) (fun t _ ↦ h.mfderiv_toCompletion_comp_subtypeVal_apply (Γ t)) ?_ hΓ
    exact h.isOpenEmbedding_toCompletion_comp_subtypeVal.isInducing.continuousOn_iff.2
      hΓ.continuousOn
  · exact hΓ.map_of_mfderiv_eq (f := h.toCompletion ∘ Subtype.val)
      (fun t _ ↦ (h.isLocalDiffeomorph_toCompletion_comp_subtypeVal (Γ t)).mdifferentiableAt
        (by simp))
      fun t _ ↦ h.mfderiv_toCompletion_comp_subtypeVal_apply (Γ t)

/-- **Forward integral curves in the interior are orbits of the completion.** Let `F` make the
completion, with its form and Liouville field, a Weinstein structure, with flow `φ`. If `Γ` is an
integral curve on `[0, ∞)` of the restriction of `Y` to the interior of `W`, then for `t ≥ 0` its
image at time `t` in the completion is `φ_t` of the image of `Γ 0`. -/
theorem toCompletion_apply_eq_flow {F : h.Completion → ℝ}
    (hŴ : IsWeinsteinStructure h.completionForm h.completionField F)
    {Γ : ℝ → (𝓡∂ (n + 1)).interior W}
    (hΓ : IsMIntegralCurveOn Γ ((𝓡∂ (n + 1)).restrictInterior Y) (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    h.toCompletion (Γ t) = hŴ.flow t (h.toCompletion (Γ 0)) := by
  rw [← hŴ.flowOf_eq_flow]
  exact ((h.isMIntegralCurveOn_toCompletion_comp_iff.2 hΓ).flowOf_eq_of_Ici
    (hŴ.contMDiff_field.of_le (by simp)) ht).2.symm

end IsStrongFilling

namespace IsWeinsteinDomain

variable [CompactSpace W] {f : W → ℝ} {c ε δ : ℝ}

/-- **Forward orbits of the interior of a Weinstein domain.** Let `(W, σ, Y, f)` be a compact
Weinstein domain with top level `c`, and `F` a function on its completion as in
`exists_isWeinsteinStructure_completion`: `F` makes the completion a Weinstein structure, with
flow `φ`, is `f` on `W` away from the image of `(-δ, 0] × ∂W` under the collar map, is
`c + ε (eˢ − 1)` on the end `s ≥ 0` for some `ε ≥ 0`, and has `dF(Ŷ) > 0` on the image of
`(-2δ, ∞) × ∂W` under the end map, where `2δ` is less than the width of the collar. Then a
point `x` of the interior of `W` is the initial point of an integral curve on `[0, ∞)` of the
restriction of `Y` to the interior exactly when `F < c` along the forward orbit
under `φ` of its image in the completion. -/
theorem exists_isMIntegralCurveOn_Ici_iff (hW : IsWeinsteinDomain σ Y f c) (hε : 0 ≤ ε)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {F : hW.isStrongFilling.Completion → ℝ}
    (hŴ : IsWeinsteinStructure hW.isStrongFilling.completionForm
      hW.isStrongFilling.completionField F)
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    (x : (𝓡∂ (n + 1)).interior W) :
    (∃ γ : ℝ → (𝓡∂ (n + 1)).interior W,
        γ 0 = x ∧ IsMIntegralCurveOn γ ((𝓡∂ (n + 1)).restrictInterior Y) (Ici 0)) ↔
      ∀ t ≥ 0, F (hŴ.flow t (hW.isStrongFilling.toCompletion x)) < c := by
  set h := hW.isStrongFilling
  set j : (𝓡∂ (n + 1)).interior W → h.Completion := h.toCompletion ∘ Subtype.val
  refine ⟨fun ⟨γ, hγ0, hγ⟩ t ht ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← hγ0, ← h.toCompletion_apply_eq_flow hŴ hγ ht]
    exact hW.lt_of_mem_interior_completion hδ hFf (hW.apply_completionEnd_zero_of_eq hFend) hFpos
      (γ t).property
  -- The orbit stays where `F < c`, so in the image of the interior: lift it there.
  have hmem (t : ℝ) (ht : 0 ≤ t) : hŴ.flow t (j x) ∈ range j := by
    obtain ⟨p, hp, hpz⟩ := h.exists_mem_interior_toCompletion_eq_of_lt
      (fun s hs y ↦ by
        rw [hFend s hs y]
        exact le_add_of_nonneg_right (mul_nonneg hε (sub_nonneg.2 (Real.one_le_exp hs))))
      (hlt t ht)
    exact ⟨⟨p, hp⟩, hpz⟩
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨x⟩
  refine ⟨fun t ↦ invFun j (hŴ.flow (max t 0) (j x)), ?_, ?_⟩
  · dsimp only
    rw [max_self, hŴ.flow.map_zero_apply]
    exact leftInverse_invFun (h.injective_toCompletion.comp Subtype.val_injective) x
  · have heq : EqOn (fun t ↦ hŴ.flow t (j x))
        (j ∘ fun t ↦ invFun j (hŴ.flow (max t 0) (j x))) (Ici 0) := fun t ht ↦ by
      dsimp only [comp_apply]
      rw [max_eq_left (mem_Ici.1 ht)]
      exact (invFun_eq (hmem t ht)).symm
    exact h.isMIntegralCurveOn_toCompletion_comp_iff.1
      (((hŴ.isMIntegralCurve_flow (j x)).isMIntegralCurveOn _).congr heq.symm)

end IsWeinsteinDomain

end SymplecticGeometry

end

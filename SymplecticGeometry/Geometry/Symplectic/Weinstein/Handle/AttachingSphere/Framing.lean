/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Scale

/-!
# Any two attaching spheres define the same framing

Let `(ω, X, f)` be a Weinstein structure with flow `φ`, `p` a point and `a` a level such that `f`
has no critical point in `f ⁻¹' Ico a (f p)`. An attaching sphere of `p` at the level `a`
(`SymplecticGeometry.IsWeinsteinStructure.IsAttachingSphere`) depends on a local stable disc
`D`, a map `L` normalizing the critical Hessian and a scale `s`. This file shows that the
framing it defines does not depend on these choices: any two attaching spheres of `p` at the
level `a`, as smooth embeddings of the unit sphere, are related by `SymplecticGeometry.FramingRel`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.framingRel_of_isAttachingSphere`: two smooth
  embeddings that are attaching spheres of `p` at the level `a` define the same framing.
* `SymplecticGeometry.IsElementaryWeinsteinCobordism.framingRel_of_isAttachingSphere`: the same
  for a critical point `p` of `f` in the region `f ⁻¹' Icc a b` of an elementary Weinstein
  cobordism between `a` and `b`.

## Implementation notes

Let the two spheres come from `(D₁, L₁, s₁)` and `(D₂, L₂, s₂)`. The two discs agree on a ball
about `0` (`IsWeinsteinStructure.LocalStableDisc.exists_pos_forall_ι_eq`), and `L₁ = L₂ ∘ B` for an
orthogonal matrix `B`, so that `‖L₁‖ = ‖L₂‖`
(`SymplecticGeometry.exists_orthogonalGroup_of_neg_criticalHessian_eq`). Take a scale
`s ≤ min s₁ s₂` so small that `L₂` maps the closed ball of radius `s` into that ball. Each given
sphere defines the same framing as the attaching sphere of its disc and map at the scale `s`
(`IsWeinsteinStructure.framingRel_of_forall_eq_flow_levelCrossingTime_smul`), and at that scale
the sphere of `(D₁, L₁)` is the sphere of `(D₂, L₂)` composed with the action of `B`, which does
not change the framing (`SymplecticGeometry.framingRel_comp_orthogonal`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  for Weinstein structures and the stable manifolds of their critical points
-/

public section

open Function Metric Set TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

variable {hW : IsWeinsteinStructure ω X f} {p : M} {m : ℕ} {a : ℝ}

/-- The attaching sphere of the disc `D` and the map `L` at a scale `s ∈ (0, s₁]`, as a smooth
embedding, defines the same framing as the attaching sphere `γ` of `D` and `L` at the scale
`s₁`. -/
private theorem exists_framingRel_smul
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅)
    {D : hW.LocalStableDisc p (sectionLinearization (F := E) 𝓘(ℝ, E) id X p : E →L[ℝ] E)}
    {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ]
      (ContinuousLinearMap.stableSubspace (X := E)
        (sectionLinearization (F := E) 𝓘(ℝ, E) id X p))}
    {ρ' s s₁ : ℝ}
    (hHL : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2)
    (hρ' : ρ' ∈ Ioc 0 D.ρ) (hdec : D.IsHessianStrictAntiRadius ρ') (hs : 0 < s)
    (hs₁ : s ≤ s₁) (hsL : s₁ * ‖L.toContinuousLinearMap‖ < ρ')
    (hO : ∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
      ∀ v, ‖v‖ ≤ s₁ → D.ι (L v) ∈ O)
    (ha : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, a < f (D.ι (s₁ • L u)))
    (γ : SmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) M)
    (hγ : ∀ u, γ u =
      hW.flow (Flow.levelCrossingTime hW.flow f a (D.ι (s₁ • L u))) (D.ι (s₁ • L u))) :
    ∃ η : SmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞)
        (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) M,
      (∀ u, η u =
        hW.flow (Flow.levelCrossingTime hW.flow f a (D.ι (s • L u))) (D.ι (s • L u))) ∧
      FramingRel η γ := by
  have hA := (isStableDiscSphere_smul_of_le hHL hρ' hdec hs hs₁ hsL hO).isAttachingSphere
    (lt_apply_ι_smul_of_le hHL hρ' hdec hs hs₁ hsL hO ha)
  set η := SmoothEmbedding.ofIsSmoothEmbedding _ (hA.isSmoothEmbedding hc)
  have hη (u) : η u =
      hW.flow (Flow.levelCrossingTime hW.flow f a (D.ι (s • L u))) (D.ι (s • L u)) :=
    SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ u
  exact ⟨η, hη, framingRel_of_forall_eq_flow_levelCrossingTime_smul hc hHL hρ' hdec hs hs₁ hsL hO
    ha η γ hη hγ⟩

open scoped ContDiff in
/-- **Any two attaching spheres define the same framing.** Let `(ω, X, f)` be a Weinstein
structure, `p` a point and `a` a level such that `f` has no critical point in
`f ⁻¹' Ico a (f p)`. If `γ₁` and `γ₂` are smooth embeddings of the unit sphere of
`EuclideanSpace ℝ (Fin (m + 1))` into `M` that are both attaching spheres of `p` at the level `a`
(`IsAttachingSphere`), possibly built from different local stable discs, normalizing maps and
scales, then `γ₁` and `γ₂` define the same framing. -/
theorem framingRel_of_isAttachingSphere
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅)
    (γ₁ γ₂ : SmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) M)
    (hγ₁ : hW.IsAttachingSphere p a γ₁) (hγ₂ : hW.IsAttachingSphere p a γ₂) :
    FramingRel γ₁ γ₂ := by
  obtain ⟨σ₁, hσ₁s, ha₁, he₁⟩ := (hW.isAttachingSphere_def p a _).1 hγ₁
  obtain ⟨σ₂, hσ₂s, ha₂, he₂⟩ := (hW.isAttachingSphere_def p a _).1 hγ₂
  obtain ⟨D₁, L₁, ρ₁, s₁, hHL₁, hρ₁, hdec₁, hs₁, hsL₁, hO₁, hσ₁⟩ :=
    (hW.isStableDiscSphere_def p σ₁).1 hσ₁s
  obtain ⟨D₂, L₂, ρ₂, s₂, hHL₂, hρ₂, hdec₂, hs₂, hsL₂, hO₂, hσ₂⟩ :=
    (hW.isStableDiscSphere_def p σ₂).1 hσ₂s
  obtain ⟨B, -, -, -, hBF⟩ := exists_orthogonalGroup_of_neg_criticalHessian_eq L₁ L₂ hHL₁ hHL₂
  obtain ⟨r, hr, hD⟩ := D₁.exists_pos_forall_ι_eq D₂
  -- A common scale `s`, at which `L₂` maps the sphere into the ball where the discs agree.
  set L₂' := L₂.toContinuousLinearMap
  obtain ⟨t, ht, htr⟩ := exists_pos_mul_lt hr ‖L₂'‖
  set s := min (min s₁ s₂) t
  have hs : 0 < s := lt_min (lt_min hs₁ hs₂) ht
  have hsr : s * ‖L₂'‖ < r :=
    calc s * ‖L₂'‖ ≤ t * ‖L₂'‖ := by gcongr; exact min_le_right _ _
      _ = ‖L₂'‖ * t := mul_comm _ _
      _ < r := htr
  obtain ⟨η₁, hη₁, h₁⟩ := exists_framingRel_smul hc hHL₁ hρ₁ hdec₁ hs
    ((min_le_left _ _).trans (min_le_left _ _)) hsL₁ hO₁ (fun u ↦ hσ₁ u ▸ ha₁ u) γ₁
    fun u ↦ by rw [he₁, hσ₁]
  obtain ⟨η₂, hη₂, h₂⟩ := exists_framingRel_smul hc hHL₂ hρ₂ hdec₂ hs
    ((min_le_left _ _).trans (min_le_right _ _)) hsL₂ hO₂ (fun u ↦ hσ₂ u ▸ ha₂ u) γ₂
    fun u ↦ by rw [he₂, hσ₂]
  -- At the scale `s`, the sphere of `(D₁, L₁)` is that of `(D₂, L₂)` composed with `B`.
  have hη : η₁ = η₂.compDiffeomorph (orthogonalToDiffSphere m ∞ B) := by
    refine SmoothEmbedding.ext fun u ↦ ?_
    have hu : D₁.ι (s • L₁ u) = D₂.ι (s • L₂ (orthogonalToDiffSphere m ∞ B u)) := by
      rw [show D₁.ι (s • L₁ u) = _ from congrFun (hBF D₁.ι s) u, comp_apply]
      exact hD _ (mem_ball_zero_iff.2 (norm_smul_apply_coe_sphere_lt (L := L₂') hs.le hsr _))
    rw [SmoothEmbedding.compDiffeomorph_apply, hη₁, hη₂, hu]
  rw [hη] at h₁
  exact h₁.symm.trans ((framingRel_comp_orthogonal η₂ B).trans h₂)

end IsWeinsteinStructure

namespace IsElementaryWeinsteinCobordism

/-- **Any two attaching spheres of a critical point of an elementary cobordism define the same
framing.** Let `(ω, X, f)` be an elementary Weinstein cobordism between the levels `a` and `b`,
and `x` a critical point of `f` in the region `f ⁻¹' Icc a b`. If `γ₁` and `γ₂` are smooth
embeddings of the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))` into `M` that are both
attaching spheres of `x` at the level `a`, then `γ₁` and `γ₂` define the same framing. -/
theorem framingRel_of_isAttachingSphere {a b : ℝ} {m : ℕ}
    (hW : IsElementaryWeinsteinCobordism ω X f a b) {x : M}
    (hx : x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b)
    (γ₁ γ₂ : SmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) M)
    (hγ₁ : hW.isWeinsteinStructure.IsAttachingSphere x a γ₁)
    (hγ₂ : hW.isWeinsteinStructure.IsAttachingSphere x a γ₂) :
    FramingRel γ₁ γ₂ :=
  IsWeinsteinStructure.framingRel_of_isAttachingSphere
    (hW.criticalPoints_inter_preimage_Ico_eq_empty hx) γ₁ γ₂ hγ₁ hγ₂

end IsElementaryWeinsteinCobordism

end SymplecticGeometry

end

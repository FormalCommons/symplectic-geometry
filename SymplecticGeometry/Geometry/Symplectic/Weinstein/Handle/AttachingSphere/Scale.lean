/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Parametrized
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Framing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Family
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# Attaching spheres at two scales of one stable disc

Let `(ω, X, f)` be a Weinstein structure with flow `φ`, `p` a point, `D` a local stable disc of
`p`, and `L` a map normalizing the critical Hessian, as in
`SymplecticGeometry.IsWeinsteinStructure.IsStableDiscSphere`. This file shows that the attaching
sphere `u ↦ φ_{τ(u)} (D.ι (s • L u))` at a level `a` does not depend on the scale `s`, up to
`SymplecticGeometry.FramingRel`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.isStableDiscSphere_smul_of_le`: the conditions on the
  scale `s` in `IsStableDiscSphere` hold for every smaller positive scale.
* `SymplecticGeometry.IsWeinsteinStructure.lt_apply_ι_smul_of_le`: if the sphere at the scale
  `s₂` lies above the level `a`, so does the sphere at every scale `s ∈ (0, s₂]`.
* `SymplecticGeometry.IsWeinsteinStructure.framingRel_of_forall_eq_flow_levelCrossingTime_smul`:
  if `a < f p` and `f` has no critical point in `f ⁻¹' Ico a (f p)`, the attaching spheres at the
  level `a` of the scales `s₁ ≤ s₂`, as smooth embeddings, are related by `FramingRel`.

## Implementation notes

A sphere at a smaller scale `s` lies on the forward orbits of the sphere at the scale `s₂`: the
orbit of `D.ι (s • L u)` meets the larger sphere at some time `t`
(`IsStableDiscSphere.exists_flow_apply_mem_range`), and `t ≤ 0` because `-H ∘ D.π` decreases
along the forward orbits and is `s ^ 2` at the start and `s₂ ^ 2` at time `t`. Since `f`
increases along the orbits, the smaller sphere lies above the level `a` too.

For the framing, the scale follows the path `c t = s₁ + (s₂ - s₁) * smoothTransition t`, which
stays in `[s₁, s₂]` for every real `t`. The attaching spheres `γ_{c t}` are smooth embeddings with
the same image (`IsAttachingSphere.range_eq`), so `γ_{s₁}⁻¹ ∘ γ_{c t}` is a diffeomorphism `e t`
of the sphere (`Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`). The family `e` is
jointly smooth, because composed with the embedding `γ_{s₁}` it is the map
`(t, u) ↦ φ_{τ} (D.ι (c t • L u))`, smooth by the smoothness of the map carrying points down to the
level (`IsWeinsteinStructure.contMDiffOn_flow_levelCrossingTime`). The path `t ↦ e t`, `t ∈ [0, 1]`,
starts at the identity, so it is a diffeotopy (`TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`)
whose final diffeomorphism `e 1` carries `γ_{s₁}` to `γ_{s₂}`; `framingRel_comp_final`
concludes.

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

variable {hW : IsWeinsteinStructure ω X f} {p : M} {m : ℕ}
  {D : hW.LocalStableDisc p (sectionLinearization (F := E) 𝓘(ℝ, E) id X p : E →L[ℝ] E)}
  {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ]
    (ContinuousLinearMap.stableSubspace (X := E)
      (sectionLinearization (F := E) 𝓘(ℝ, E) id X p))}
  {ρ' s s₁ s₂ a : ℝ}

/-- **Smaller scales of a sphere of a local stable disc.** If the disc `D`, the map `L`, the
radius `ρ'` and the scale `s₂` meet the conditions of `IsStableDiscSphere`, then so do `D`, `L`,
`ρ'` and every scale `s ∈ (0, s₂]`: the map `u ↦ D.ι (s • L u)` is a sphere of a local stable disc
of `p`. -/
theorem isStableDiscSphere_smul_of_le
    (hHL : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2)
    (hρ' : ρ' ∈ Ioc 0 D.ρ) (hdec : D.IsHessianStrictAntiRadius ρ') (hs : 0 < s)
    (hs₂ : s ≤ s₂) (hsL : s₂ * ‖L.toContinuousLinearMap‖ < ρ')
    (hO : ∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
      ∀ v, ‖v‖ ≤ s₂ → D.ι (L v) ∈ O) :
    hW.IsStableDiscSphere p fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      D.ι (s • L u) := by
  obtain ⟨O, hO, hOι, hOv⟩ := hO
  exact (hW.isStableDiscSphere_def p _).2 ⟨D, L, ρ', s, hHL, hρ', hdec, hs,
    (mul_le_mul_of_nonneg_right hs₂ (norm_nonneg L.toContinuousLinearMap)).trans_lt hsL,
    ⟨O, hO, hOι, fun v hv ↦ hOv v (hv.trans hs₂)⟩, fun _ ↦ rfl⟩

/-- **Smaller spheres of a local stable disc lie higher.** Under the conditions of
`IsStableDiscSphere` for `D`, `L`, `ρ'` and the scale `s₂`, if the sphere `u ↦ D.ι (s₂ • L u)`
lies above the level `a`, then so does the sphere `u ↦ D.ι (s • L u)` for every scale
`s ∈ (0, s₂]`. -/
theorem lt_apply_ι_smul_of_le
    (hHL : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2)
    (hρ' : ρ' ∈ Ioc 0 D.ρ) (hdec : D.IsHessianStrictAntiRadius ρ') (hs : 0 < s)
    (hs₂ : s ≤ s₂) (hsL : s₂ * ‖L.toContinuousLinearMap‖ < ρ')
    (hO : ∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
      ∀ v, ‖v‖ ≤ s₂ → D.ι (L v) ∈ O)
    (ha : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, a < f (D.ι (s₂ • L u)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    a < f (D.ι (s • L u)) := by
  set L' := L.toContinuousLinearMap
  have h₂ := isStableDiscSphere_smul_of_le hHL hρ' hdec (hs.trans_le hs₂) le_rfl hsL hO
  have hxr := (isStableDiscSphere_smul_of_le hHL hρ' hdec hs hs₂ hsL hO).range_subset ⟨u, rfl⟩
  have hxp : D.ι (s • L u) ≠ p := fun h ↦ hxr.1.2.ne (congrArg f h)
  obtain ⟨t, w, hw⟩ := h₂.exists_flow_apply_mem_range hxr.1.1 hxp
  -- The larger sphere is met at a time `t ≤ 0`, since `-H ∘ D.π` decreases along the orbit.
  have ht : t ≤ 0 := by
    by_contra! ht
    have hz (r : ℝ) (hr : 0 ≤ r) (hr₂ : r ≤ s₂)
        (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        r • L v ∈ ball 0 ρ' :=
      mem_ball_zero_iff.2 (norm_smul_apply_coe_sphere_lt (L := L') hr
        ((mul_le_mul_of_nonneg_right hr₂ (norm_nonneg _)).trans_lt hsL) v)
    have hπ (r : ℝ) (hr : 0 ≤ r) (hr₂ : r ≤ s₂)
        (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        -criticalHessian 𝓘(ℝ, E) f p (D.π (D.ι (r • L v)) : E) (D.π (D.ι (r • L v)) : E) =
          r ^ 2 := by
      rw [D.π_ι (ball_subset_ball hρ'.2 (hz r hr hr₂ v)), ← map_smul, hHL,
        norm_smul_of_mem_sphere hr v]
    have hz0 : s • L u ≠ 0 := by
      rw [← map_smul, ne_eq, L.map_eq_zero_iff]
      exact fun h ↦ hs.ne' (by rw [← norm_smul_of_mem_sphere hs.le u, h, norm_zero])
    have hanti := (((D.isHessianStrictAntiRadius_def ρ').1 hdec _ (hz s hs.le hs₂ u)).2 hz0).2
      (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
    simp only [Flow.map_zero_apply, ← hw] at hanti
    rw [hπ s hs.le hs₂ u, hπ s₂ (hs.le.trans hs₂) le_rfl w] at hanti
    nlinarith
  -- `f` increases along the orbit, so it is larger at time `0` than at time `t`.
  calc a < f (D.ι (s₂ • L w)) := ha w
    _ = f (hW.flow t (D.ι (s • L u))) := congrArg f hw
    _ ≤ f (hW.flow 0 (D.ι (s • L u))) :=
      (hW.strictMono_comp_flow_of_mem_stableSet hxr.1.1 hxp).monotone ht
    _ = f (D.ι (s • L u)) := by rw [Flow.map_zero_apply]

/-- **An attaching sphere does not depend on the scale, up to framing.** Let `(ω, X, f)` be a
Weinstein structure with flow `φ`, `p` a point and `a < f p` a level such that `f` has no critical
point in `f ⁻¹' Ico a (f p)`. Let `D`, `L`, `ρ'` and the scale `s₂` meet the conditions of
`IsStableDiscSphere`, with the sphere `u ↦ D.ι (s₂ • L u)` above the level `a`, and let
`0 < s₁ ≤ s₂`. If `γ₁` and `γ₂` are smooth embeddings of the unit sphere into `M` with
`γᵢ u = φ_{τ} (D.ι (sᵢ • L u))`, `τ` being the time at which the orbit of `D.ι (sᵢ • L u)` crosses
the level `a`, that is, the attaching spheres at the level `a` of the two scales
(`IsAttachingSphere`), then `γ₁` and `γ₂` define the same framing. -/
theorem framingRel_of_forall_eq_flow_levelCrossingTime_smul (ha : a < f p)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅)
    (hHL : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2)
    (hρ' : ρ' ∈ Ioc 0 D.ρ) (hdec : D.IsHessianStrictAntiRadius ρ') (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) (hsL : s₂ * ‖L.toContinuousLinearMap‖ < ρ')
    (hO : ∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
      ∀ v, ‖v‖ ≤ s₂ → D.ι (L v) ∈ O)
    (ha₂ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, a < f (D.ι (s₂ • L u)))
    (γ₁ γ₂ : SmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) M)
    (hγ₁ : ∀ u, γ₁ u =
      hW.flow (Flow.levelCrossingTime hW.flow f a (D.ι (s₁ • L u))) (D.ι (s₁ • L u)))
    (hγ₂ : ∀ u, γ₂ u =
      hW.flow (Flow.levelCrossingTime hW.flow f a (D.ι (s₂ • L u))) (D.ι (s₂ • L u))) :
    FramingRel γ₁ γ₂ := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  set V := EuclideanSpace ℝ (Fin (m + 1))
  set B : M → M := fun y ↦ hW.flow (Flow.levelCrossingTime hW.flow f a y) y
  -- The path of scales from `s₁` to `s₂`, which stays in `[s₁, s₂]`.
  set c : ℝ → ℝ := fun t ↦ s₁ + (s₂ - s₁) * Real.smoothTransition t
  have hc₁ (t : ℝ) : s₁ ≤ c t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hs) (Real.smoothTransition.nonneg t))
  have hc₂ (t : ℝ) : c t ≤ s₂ := by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.2 hs)
    simp only [c]
    linarith
  have hc0 (t : ℝ) : 0 < c t := hs₁.trans_le (hc₁ t)
  have hA (t : ℝ) : hW.IsAttachingSphere p a fun u : sphere (0 : V) 1 ↦ B (D.ι (c t • L u)) :=
    (isStableDiscSphere_smul_of_le hHL hρ' hdec (hc0 t) (hc₂ t) hsL hO).isAttachingSphere
      (lt_apply_ι_smul_of_le hHL hρ' hdec (hc0 t) (hc₂ t) hsL hO ha₂)
  have hA₁ : hW.IsAttachingSphere p a γ₁ :=
    (hW.isAttachingSphere_def p a _).2 ⟨_, isStableDiscSphere_smul_of_le hHL hρ' hdec hs₁ hs hsL hO,
      lt_apply_ι_smul_of_le hHL hρ' hdec hs₁ hs hsL hO ha₂, hγ₁⟩
  -- The diffeomorphisms `e t = γ₁⁻¹ ∘ γ_{c t}` of the sphere.
  choose e he using fun t ↦ ((hA t).isSmoothEmbedding ha hc).exists_diffeomorph_of_range_eq
    γ₁.isSmoothEmbedding (by rw [(hA t).range_eq ha hc, hA₁.range_eq ha hc])
  -- They form a jointly smooth family.
  have hf : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) (⊤ : ℕ∞)
      fun z : ℝ × sphere (0 : V) 1 ↦ e z.1 z.2 := by
    rw [γ₁.isSmoothEmbedding.contMDiff_iff_comp]
    have hg : ContMDiff (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, _) (⊤ : ℕ∞)
        fun z : ℝ × sphere (0 : V) 1 ↦ c z.1 • L (z.2 : V) :=
      ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
        contMDiff_fst).smul (L.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd))
    intro z
    have hzρ : c z.1 • L (z.2 : V) ∈ ball 0 D.ρ :=
      ball_subset_ball hρ'.2 (mem_ball_zero_iff.2 (norm_smul_apply_coe_sphere_lt
        (L := L.toContinuousLinearMap) (hc0 z.1).le
        ((mul_le_mul_of_nonneg_right (hc₂ z.1) (norm_nonneg _)).trans_lt hsL) z.2))
    have hfz : f (D.ι (c z.1 • L (z.2 : V))) ∈ Ioo a (f p) :=
      ⟨lt_apply_ι_smul_of_le hHL hρ' hdec (hc0 z.1) (hc₂ z.1) hsL hO ha₂ z.2,
        ((isStableDiscSphere_smul_of_le hHL hρ' hdec (hc0 z.1) (hc₂ z.1) hsL hO).range_subset
          ⟨z.2, rfl⟩).1.2⟩
    have hB := (hW.contMDiffOn_flow_levelCrossingTime hc).contMDiffAt
      ((isOpen_Ioo.preimage hW.isGeneralizedMorse.contMDiff.continuous).mem_nhds hfz)
    have h := hB.comp z ((D.contMDiffAt_ι _ hzρ).comp z (hg z))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' ↦ ?_)
    simp only [comp_apply]
    exact he z'.1 z'.2
  have hγ0 (x : sphere (0 : V) 1) : e ((fun t : unitInterval ↦ (t : ℝ)) 0) x = x := by
    refine γ₁.isSmoothEmbedding.isEmbedding.injective ?_
    simp only [Set.Icc.coe_zero]
    rw [he, hγ₁]
    simp [B, c, Real.smoothTransition.zero]
  obtain ⟨Φ, hΦ⟩ := Diffeotopy.exists_apply_eq_of_contMDiff e hf (by simp)
    contMDiff_subtypeVal_Icc hγ0
  -- The final diffeomorphism `e 1` carries `γ₁` to `γ₂`.
  have h₂ : γ₂ = γ₁.compDiffeomorph Φ.final := SmoothEmbedding.ext fun x ↦ by
    rw [SmoothEmbedding.compDiffeomorph_apply, Diffeotopy.final_apply, hΦ, he, hγ₂]
    simp [B, c, Real.smoothTransition.one]
  rw [h₂]
  exact (framingRel_comp_final γ₁ Φ).symm

end IsWeinsteinStructure

end SymplecticGeometry

end

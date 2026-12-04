/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Opposite.Sphere
import SymplecticGeometry.Geometry.Manifold.RegularValue.LevelBand

/-!
# A Stein germ near the attaching sphere, read through the chart along the disc

Let `Φ : ℂᵏ × ℂᵐ → M` be a chart along a disc `ι : F → M` whose boundary sphere lies on the
level `0` of `φ`, with `Φ (ι₀ x) = ι (L x)` on the unit sphere for the model disc
`ι₀ = modelDisc k m` and a linear isometry `L`. The chart of
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` is of this
form, since its reparametrization `σ` fixes the unit sphere. Let `φ'` be `C¹` on an open
`D ⊇ ι '' sphere 0 1` and equal to `φ` on `{φ ≤ 0}`. This file reads the two lemmas of
`Surround/Opposite/Sphere.lean` on `M` through `Φ`.

It takes as a hypothesis that `φ ∘ Φ` has the differential of the model level at the points of
the core on the unit sphere. For the chart of the normal form of `φ`, this is what
`SymplecticGeometry.IsJOrthogonallyAttached.mvfderiv_eq_mvfderiv_modelLevel_comp_symm` says on
`M`; the statement of `exists_surround_comp_modelChart_symm` does not include it.

At a point `p = ι₀ x` with `‖x‖ = 1`, the model level `modelLevel k m` and the model handle
function `modelHandle k m 1 64` have the same differential
(`SymplecticGeometry.fderiv_modelHandle_one_modelDisc`), which is not zero
(`SymplecticGeometry.fderiv_modelLevel_modelDisc_ne_zero`). If `φ ∘ Φ` has that differential
too, then `Φ p` is a regular point of `φ` on the level `0`, so `φ'` and `φ` have the same
differential there (`SymplecticGeometry.mfderiv_eq_of_eqOn_setOf_le`), and so do `φ' ∘ Φ` and
`φ ∘ Φ`. By `SymplecticGeometry.exists_isOpen_norm_fderiv_sub_lt`, the differentials of `φ ∘ Φ`,
of the model level and of the model handle function then lie within `‖v‖ / 8` of
`v = d(φ' ∘ Φ)` on an open set around the sphere of the core, which depends on `φ`, `φ'`, `D`
and `Φ` alone. There, `SymplecticGeometry.ne_neg_smul_of_near_segments` rules out
`d(θ ∘ Φ) = -μ • v` and `d(θ' ∘ Φ) = -μ • v` for functions `θ`, `θ'` with the two bounds on
their differentials that `exists_surround_comp_modelChart_symm` exports, and the chain rule
carries this to `M`.

## Main results

* `SymplecticGeometry.exists_isOpen_mfderiv_ne_neg_smul_of_near_segments`:
  the open set `N ⊇ ι '' sphere 0 1` inside `Φ.target ∩ D` on which neither `dθ` nor `dθ'` is a
  nonpositive multiple of `dφ'`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5
-/

public section

open Manifold Set Metric
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Differentials that cannot be opposite near the attaching sphere, on `M`.** Let `φ : M → ℝ`
be of class `C¹` and vanish on `ι '' sphere 0 1`, and let `Φ : ℂᵏ × ℂᵐ → M` be a partial
diffeomorphism defined at the points `ι₀ x` with `‖x‖ = 1`, with `Φ (ι₀ x) = ι (L x)` there for a
linear isometry `L`, and such that `φ ∘ Φ` has there the differential of the model level
`modelLevel k m`. Let `φ'` be `C¹` on an open `D ⊇ ι '' sphere 0 1` and equal to `φ` on
`{φ ≤ 0}`.

Then there is an open `N` with `ι '' sphere 0 1 ⊆ N ⊆ Φ.target ∩ D` such that the following
holds for every `η ≤ 1 / 8` and all differentiable `θ`, `θ' : M → ℝ` such that, at every
`p ∈ Φ.source`, `d(θ ∘ Φ)` lies within `η ‖d(φ ∘ Φ)‖` of a point of the segment from `d(φ ∘ Φ)` to
`d(modelLevel k m)`, and `d(θ' ∘ Φ)` within `η ‖d(θ ∘ Φ)‖` of a point of the segment from
`d(θ ∘ Φ)` to `d(modelHandle k m 1 64)`: at every point of `N`, neither `dθ` nor `dθ'` is
`-μ • dφ'` with `0 ≤ μ`. -/
theorem exists_isOpen_mfderiv_ne_neg_smul_of_near_segments
    {φ : M → ℝ} {ι : F → M} (hφι : ∀ y, ‖y‖ = 1 → φ (ι y) = 0)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 φ)
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    (hval : ∀ x, ‖x‖ = 1 → Φ (modelDisc k m x) = ι (L x))
    (hsrc : ∀ x, ‖x‖ = 1 → modelDisc k m x ∈ Φ.source)
    (hφL : ∀ x, ‖x‖ = 1 →
      fderiv ℝ (φ ∘ Φ) (modelDisc k m x) = fderiv ℝ (modelLevel k m) (modelDisc k m x))
    {φ' : M → ℝ} {D : Set M} (hD : IsOpen D) (hιD : ι '' sphere 0 1 ⊆ D)
    (hφ'D : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 φ' D) (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0)) :
    ∃ N : Set M, IsOpen N ∧ ι '' sphere 0 1 ⊆ N ∧ N ⊆ Φ.target ∩ D ∧
      ∀ η ≤ 1 / 8, ∀ θ θ' : M → ℝ, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) θ →
        MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) θ' →
        (∀ p ∈ Φ.source, ∃ t ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ (θ ∘ Φ) p - ((1 - t) • fderiv ℝ (φ ∘ Φ) p +
            t • fderiv ℝ (modelLevel k m) p)‖ ≤ η * ‖fderiv ℝ (φ ∘ Φ) p‖) →
        (∀ p ∈ Φ.source, ∃ t ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ (θ' ∘ Φ) p - ((1 - t) • fderiv ℝ (θ ∘ Φ) p +
            t • fderiv ℝ (modelHandle k m 1 64) p)‖ ≤ η * ‖fderiv ℝ (θ ∘ Φ) p‖) →
        ∀ x ∈ N, ∀ μ : ℝ, 0 ≤ μ →
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ) θ x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x ∧
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ) θ' x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x := by
  set O := Φ.source ∩ Φ ⁻¹' D
  have hO : IsOpen O := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hD
  set K := modelDisc k m '' sphere 0 1
  -- The points of `K` are sent by `Φ` to the sphere, which lies on the level `0` of `φ`.
  have hΦK {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) : φ (Φ (modelDisc k m x)) = 0 := by
    rw [hval x hx]
    exact hφι _ (by simpa using hx)
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    exact ⟨hsrc x hx, by rw [mem_preimage, hval x hx]; exact hιD ⟨L x, by simpa using hx, rfl⟩⟩
  -- The chain rule for a function differentiable at a point of `Φ.target`. Below, equalities of
  -- differentials on `M` are applied pointwise, as the tangent spaces of `ℝ` at different values
  -- are not syntactically equal.
  have hchain {g : M → ℝ} {p} (hp : p ∈ Φ.source)
      (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (Φ p)) :
      fderiv ℝ (g ∘ Φ) p = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g (Φ p)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ p) := by
    have := mfderiv_comp p hg (Φ.mdifferentiableAt (by simp) hp)
    rwa [mfderiv_eq_fderiv] at this
  have hφ'O {p} (hp : p ∈ O) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ' (Φ p) :=
    (hφ'D.contMDiffAt (hD.mem_nhds hp.2)).mdifferentiableAt one_ne_zero
  -- On `K`, the four differentials agree and do not vanish.
  have hφ'K {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
      fderiv ℝ (φ' ∘ Φ) (modelDisc k m x) = fderiv ℝ (φ ∘ Φ) (modelDisc k m x) := by
    have hp : modelDisc k m x ∈ O := hKO ⟨x, by simpa using hx, rfl⟩
    have hφp := (hφ (Φ (modelDisc k m x))).mdifferentiableAt one_ne_zero
    have hreg : Φ (modelDisc k m x) ∉ TauCeti.criticalPoints 𝓘(ℝ, E) φ := by
      rw [TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero]
      intro h0
      apply fderiv_modelLevel_modelDisc_ne_zero (m := m) (x := x)
        (by rintro rfl; simp at hx)
      rw [← hφL x hx, hchain hp.1 hφp]
      exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h0 _
    have heq := mfderiv_eq_of_eqOn_setOf_le (hφ'O hp) hreg (by
      intro y hy
      exact hφ'φ (by simpa [hΦK hx] using hy))
    rw [hchain hp.1 (hφ'O hp), hchain hp.1 hφp]
    exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun heq _
  have hK0 : ∀ p ∈ K, fderiv ℝ (φ' ∘ Φ) p ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    rw [hφ'K hx, hφL x hx]
    exact fderiv_modelLevel_modelDisc_ne_zero (by rintro rfl; simp at hx)
  have hφ'C : ContDiffOn ℝ 1 (φ' ∘ Φ) O := contMDiffOn_iff_contDiffOn.1
    (hφ'D.comp ((Φ.contMDiffOn.of_le (by simp)).mono inter_subset_left) fun _ hp ↦ hp.2)
  have hφC : ContDiffOn ℝ 1 (φ ∘ Φ) O := contMDiffOn_iff_contDiffOn.1
    (hφ.comp_contMDiffOn ((Φ.contMDiffOn.of_le (by simp)).mono inter_subset_left))
  have hκ : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨U₁, hU₁, hKU₁, hU₁O, hU₁b⟩ := exists_isOpen_norm_fderiv_sub_lt hO hφC hφ'C hKO
    (by rintro _ ⟨x, hx, rfl⟩; exact (hφ'K (by simpa using hx)).symm) hK0 hκ
  obtain ⟨U₂, hU₂, hKU₂, -, hU₂b⟩ := exists_isOpen_norm_fderiv_sub_lt hO
    (contDiff_modelLevel (k := k) (m := m)).contDiffOn hφ'C hKO
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx
      rw [hφ'K hx, hφL x hx]) hK0 hκ
  obtain ⟨U₃, hU₃, hKU₃, -, hU₃b⟩ := exists_isOpen_norm_fderiv_sub_lt hO
    (contDiff_modelHandle (k := k) (m := m) 1 64).contDiffOn hφ'C hKO
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx
      rw [hφ'K hx, hφL x hx, fderiv_modelHandle_one_modelDisc]) hK0 hκ
  set U := U₁ ∩ U₂ ∩ U₃
  have hUO : U ⊆ O := fun p hp ↦ hU₁O hp.1.1
  refine ⟨Φ '' U, Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    ((hU₁.inter hU₂).inter hU₃) fun p hp ↦ (hUO hp).1, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖L.symm y‖ = 1 := by simpa using hy
    refine ⟨modelDisc k m (L.symm y), ?_, by rw [hval _ hy', L.apply_symm_apply]⟩
    have hK : modelDisc k m (L.symm y) ∈ K := ⟨_, by simpa using hy', rfl⟩
    exact ⟨⟨hKU₁ hK, hKU₂ hK⟩, hKU₃ hK⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Φ.map_source (hUO hp).1, (hUO hp).2⟩
  rintro η hη θ θ' hθ hθ' hθb hθ'b _ ⟨p, hp, rfl⟩ μ hμ
  have hpO := hUO hp
  obtain ⟨t₀, ht₀, hd⟩ := hθb p hpO.1
  obtain ⟨t₁, ht₁, hd'⟩ := hθ'b p hpO.1
  have ha := hU₁b p hp.1.1
  have hv : fderiv ℝ (φ' ∘ Φ) p ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at ha
    exact (norm_nonneg _).not_gt ha
  obtain ⟨h₁, h₂⟩ := ne_neg_smul_of_near_segments hv le_rfl hη ha.le (hU₂b p hp.1.2).le
    (hU₃b p hp.2).le ht₀ ht₁ hd hd' hμ
  -- An equality of differentials on `M` gives one through `Φ`, by the chain rule.
  have hcomp {g : M → ℝ} (hg : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) g)
      (hne : fderiv ℝ (g ∘ Φ) p ≠ -μ • fderiv ℝ (φ' ∘ Φ) p) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g (Φ p) ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' (Φ p) := by
    intro heq
    apply hne
    rw [hchain hpO.1 (hg _), hchain hpO.1 (hφ'O hpO)]
    exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun heq _
  exact ⟨hcomp hθ h₁, hcomp hθ' h₂⟩

end SymplecticGeometry

end

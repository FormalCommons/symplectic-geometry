/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Critical points and Lefschetz charts of the pencil on the blowup, off the model piece

Let `c` be a blowup chart of `M` at `p₀`, `B` a finite set of points of `M` and
`π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)`. The pencil map `Blowup.pencilMap c π g` of the blowup is
`π ∘ blowdown` at the points off the exceptional divisor whose blowdown is not in `B`, and the
blowdown is a local diffeomorphism there. So at such a point `x` the pencil map of the blowup has
the same local behaviour as `π` at the blowdown of `x`: `x` is a critical point exactly when its
blowdown is one of `π`, and a Lefschetz chart of `π` there, read through the blowdown, is one of
the pencil map of the blowup for the almost complex blowup of `J`, since the blowdown is
pseudoholomorphic.

For a normalized ball embedding `ψ` whose image of the closed ball `B(l + ε)` lies in the source
of the blowup chart, the image of `L(l + ε)` under its lift `ψ̃` lies in the part of the blowup
that comes from the model, where `Pencil/BlowupMap.lean` describes the pencil map.

## Main results

* `SymplecticGeometry.Blowup.mem_range_inr_of_blowdown_mem_source`: a point of the blowup whose
  blowdown is in the source of `c` lies in the range of `inr`, the part that comes from the
  model.
* `SymplecticGeometry.IsNormalizedBallEmbedding.image_closedNbhd_subset_range_inr`: the image of
  `L(l + ε)` under the lift of a normalized ball embedding lies in the range of `inr`, when the
  image of `B(l + ε)` lies in the source of the blowup chart.
* `SymplecticGeometry.Blowup.exists_isLocalDiffeomorphAt_lift_blowdown`: off the exceptional
  divisor, near a point whose blowdown is not in `B`, the blowdown lifts to a local diffeomorphism
  into `B.complOpens`.
* `SymplecticGeometry.Blowup.pencilMap_eventuallyEq_comp`: off the exceptional divisor and off
  `blowdownPreimage c B`, the pencil map of the blowup agrees near the point with `π` composed
  with any lift of the blowdown to `B.complOpens`.
* `SymplecticGeometry.Blowup.mem_criticalSet_pencilMap_iff`: such a point is a critical point of
  the pencil map of the blowup exactly when its blowdown is one of `π`.
* `SymplecticGeometry.Blowup.exists_isLefschetzChart_pencilMap`: if `π` is a Lefschetz fibration
  for the restriction of `J`, the pencil map of the blowup has a Lefschetz chart, for the almost
  complex blowup of `J`, at each such critical point, whose source avoids the exceptional divisor
  and `blowdownPreimage c B`. It is the chart of `π` pulled back along the blowdown
  (`SymplecticGeometry.IsLefschetzChart.exists_trans_of_isLocalDiffeomorphAt`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 (Theorem 7.1.21) and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti GluedAlong

namespace Blowup

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M] {p₀ : M}
  {c : BlowupChart (n := n) M p₀}

/-- A point of the blowup whose blowdown lies in the source of `c` is in the range of `inr`, the
part of the blowup that comes from the model. -/
theorem mem_range_inr_of_blowdown_mem_source {z : Blowup c} (hz : blowdown c z ∈ c.source) :
    z ∈ range (inr (gluingHomeomorph c)) := by
  rcases GluedAlong.exists_inl_or_exists_inr _ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [range_inr]
    exact Or.inr ⟨x, by simpa only [blowdown_inl, mem_ofPred_eq] using hz, rfl⟩
  · exact mem_range_self y

end Blowup

namespace IsNormalizedBallEmbedding

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {p₀ : M} {δ : ℝ} {ψ₀ : StdSpace (Fin (n + 1)) → M} {hN : IsNormalizedAt σ J p₀ δ ψ₀}
  {ψ : StdSpace (Fin (n + 1)) → M} {r l ε : ℝ}

/-- If a normalized ball embedding `ψ` maps the closed ball `B(l + ε)` into the source
`ψ₀ '' B(δ)` of the blowup chart, then its lift `ψ̃` maps `L(l + ε)` into the range of `inr`, the
part of the blowup that comes from the model. -/
theorem image_closedNbhd_subset_range_inr (hψ : IsNormalizedBallEmbedding hN ψ r l ε)
    (hsub : ψ '' closedBall 0 (l + ε) ⊆ ψ₀ '' ball 0 δ) :
    hψ.ballLiftPartialDiffeomorph '' BlowupModel.closedNbhd n (l + ε) ⊆
      range (inr (Blowup.gluingHomeomorph hN.blowupChart)) := by
  rintro _ ⟨y, hy, rfl⟩
  have hyr : y ∈ BlowupModel.openNbhd n r :=
    BlowupModel.closedNbhd_subset_openNbhd hψ.weight_add_width_lt hy
  have h := hψ.ballLiftPartialDiffeomorph_apply ⟨y, hyr⟩
  dsimp only at h
  refine Blowup.mem_range_inr_of_blowdown_mem_source ?_
  rw [h, hψ.blowdown_ballLift, hN.blowupChart_source]
  exact hsub ⟨_, mem_closedBall_zero_iff.2 (BlowupModel.mem_closedNbhd_iff.1 hy), rfl⟩

end IsNormalizedBallEmbedding

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] [T1Space M] {p₀ : M}
  {c : BlowupChart (n := 1) M p₀} {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
  {g : GL (Fin 2) ℂ}

/-- A point off the exceptional divisor and off `blowdownPreimage c B` has its blowdown in the
complement of `B`. -/
theorem blowdown_mem_complOpens {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hx : x ∉ blowdownPreimage c B) : blowdown c x ∈ B.complOpens :=
  Finset.mem_complOpens.2 fun h ↦ hx (mem_blowdownPreimage.2
    ⟨h, by rwa [Ne, blowdown_eq_center_iff]⟩)

/-- The points off the exceptional divisor whose blowdown is not in `B` form an open set. -/
theorem isOpen_compl_exceptionalDivisor_inter_preimage :
    IsOpen ((exceptionalDivisor c)ᶜ ∩ blowdown c ⁻¹' (B.complOpens : Set M)) :=
  (isClosed_exceptionalDivisor c).isOpen_compl.inter
    (B.complOpens.isOpen.preimage (blowdown c).continuous)

/-- Near a point off the exceptional divisor whose blowdown is not in `B`, the pencil map of the
blowup is `π ∘ f`, for every map `f` to `B.complOpens` that agrees with the blowdown near the
point. -/
theorem pencilMap_eventuallyEq_comp {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) {f : Blowup c → B.complOpens}
    (hf : Subtype.val ∘ f =ᶠ[𝓝 x] blowdown c) :
    pencilMap c π g =ᶠ[𝓝 x] π ∘ f := by
  filter_upwards [isOpen_compl_exceptionalDivisor_inter_preimage.mem_nhds ⟨hD, hB⟩, hf]
    with y hy hfy
  rw [pencilMap_of_notMem hy.1 hy.2, comp_apply]
  exact congrArg π (Subtype.ext hfy.symm)

variable [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M]
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]

/-- Off the exceptional divisor, the blowdown lifts near the point to a local diffeomorphism into
the complement of `B`, when the blowdown of the point is not in `B`. -/
theorem exists_isLocalDiffeomorphAt_lift_blowdown {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) :
    ∃ f : Blowup c → B.complOpens, IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ f x ∧
      Subtype.val ∘ f =ᶠ[𝓝 x] blowdown c ∧ f x = ⟨blowdown c x, hB⟩ := by
  obtain ⟨f, hfl, hf⟩ :=
    (isLocalDiffeomorphAt_blowdown_real c hD).exists_subtypeVal_comp_eventuallyEq
    (W := B.complOpens) hB
  exact ⟨f, hfl, hf, Subtype.ext hf.eq_of_nhds⟩

/-- **Critical points of the pencil map of the blowup off the model piece.** A point off the
exceptional divisor whose blowdown is not in `B` is a critical point of the pencil map of the
blowup exactly when its blowdown is a critical point of `π`. -/
theorem mem_criticalSet_pencilMap_iff {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) :
    x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g) ↔
      (⟨blowdown c x, hB⟩ : B.complOpens) ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π := by
  obtain ⟨f, hfl, hf, hfx⟩ := exists_isLocalDiffeomorphAt_lift_blowdown hD hB
  have he := pencilMap_eventuallyEq_comp (π := π) (g := g) hD hB hf
  rw [mem_criticalSet_iff, mem_criticalSet_iff, ← hfx, ← hfl.isRegularPoint_comp_iff (by simp)]
  exact not_congr ⟨fun h ↦ h.congr_of_eventuallyEq he.symm, fun h ↦ h.congr_of_eventuallyEq he⟩

/-- **Lefschetz charts of the pencil map of the blowup off the model piece.** If `π` is a
Lefschetz fibration for the restriction of `J` to the complement of `B`, then at each critical
point of the pencil map of the blowup off the exceptional divisor whose blowdown is not in `B`,
the pencil map has a Lefschetz chart for the almost complex blowup of `J`, whose source avoids
the exceptional divisor and the points whose blowdown is in `B`. -/
theorem exists_isLefschetzChart_pencilMap (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M)
    (hJ : IsPseudoholomorphicOn J
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) c c.source)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) B.complOpens}
    (hπ : IsLefschetzFibration σ (J.restrictOpen B.complOpens) π) {x : Blowup c}
    (hD : x ∉ exceptionalDivisor c) (hB : blowdown c x ∈ B.complOpens)
    (hx : x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g)) :
    ∃ φ i, IsLefschetzChart (almostComplexStructure c J hJ) (pencilMap c π g) x φ i ∧
      φ.source ⊆ (exceptionalDivisor c)ᶜ ∩ blowdown c ⁻¹' (B.complOpens : Set M) := by
  obtain ⟨f, hfl, hf, hfx⟩ := exists_isLocalDiffeomorphAt_lift_blowdown hD hB
  have hcrit : f x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π :=
    hfx ▸ (mem_criticalSet_pencilMap_iff hD hB).1 hx
  obtain ⟨ψ, i, hψ⟩ := hπ.exists_model (f x) hcrit
  have hU := (isOpen_compl_exceptionalDivisor_inter_preimage (c := c)).mem_nhds ⟨hD, hB⟩
  -- Near `x`, `f` is pseudoholomorphic into the restriction of `J`, as the blowdown is into `J`.
  have hJf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt (almostComplexStructure c J hJ)
      (J.restrictOpen B.complOpens) f y := by
    filter_upwards [hU, hf.eventuallyEq_nhds] with y hy hfy
    have hfly : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ f y :=
      IsLocalDiffeomorphAt.subtypeVal_comp_iff.1
        ((isLocalDiffeomorphAt_blowdown_real c hy.1).congr_of_eventuallyEq hfy)
    exact IsPseudoholomorphicAt.of_comp
      ((isPseudoholomorphicAt_blowdown c J hJ y).congr_of_eventuallyEq hfy)
      (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val B.complOpens) (f y))
      ((isLocalDiffeomorph_subtype_val (n := ∞) (f y)).isInvertible_mfderiv (by simp)).injective
      (hfly.mdifferentiableAt (by simp))
  obtain ⟨Φ, hΦU, -, hΦ⟩ := hψ.exists_trans_of_isLocalDiffeomorphAt hfl hJf
    (pencilMap_eventuallyEq_comp hD hB hf) hU
  refine ⟨Φ.trans ψ, i, hΦ, fun y hy ↦ hΦU ?_⟩
  rw [PartialDiffeomorph.trans_source] at hy
  exact hy.1

end Blowup

end SymplecticGeometry

end

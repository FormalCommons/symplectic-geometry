/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.NormalizedBaseData
public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Orientation
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupCritical
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.FiberClosure
import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.AlmostComplex
import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Connected

/-!
# One blowup step of a Lefschetz pencil with normalized base data

Let `M` be a compact connected Hausdorff four-manifold, modelled on `Fin 2 → ℂ`, with a symplectic
form `σ`, a Lefschetz pencil `π` for `(σ, J)` with base locus `B`, and normalized base data for
`(σ, J, B, π)`. Blowing up one base point `b₀` gives a manifold `X` of the same kind, with a
symplectic form `σ'` compatible with an almost complex structure `J'` on all of `X`, a Lefschetz
pencil `π'` with base locus `B'` of one point less, normalized base data for `(σ', J', B', π')`,
and a blowdown map `β : X → M`. This file collects these facts in one statement, so that the
blowup of all the base points is an induction on the number of base points that only composes
such steps.

The blowdown `β` is smooth and pseudoholomorphic, maps a closed set `E` (the exceptional divisor)
to `b₀` and is a diffeomorphism from its complement onto that of `b₀`; it maps `B'` bijectively
onto `B \ {b₀}`, the critical points of `π'` bijectively onto those of `π`, and each fibre
closure of `π'` homeomorphically onto the fibre closure of `π` over the same point; and `π'` is
`π ∘ β` off `E ∪ B'`. For the volume orientations of `σ` and `σ'`, the blowup has one more
summand `ℙ²‾` than `M` in the sense of `SymplecticGeometry.IsReversedProjectiveSum`.

The manifold `X` is the blowup `Blowup c` at the blowup chart `c` of the normalization at `b₀`,
with the normalized blowup form of weight `δ / 3` and collar `min (1 / 2) (δ / 3)`, for `δ` the
radius of the base data.

## Main results

* `SymplecticGeometry.IsNormalizedBaseData.exists_blowup`: one blowup step, with its blowdown.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS (1999), §8.2.
-/

public section

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [DecidableEq M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

/-- **One blowup step of a Lefschetz pencil with normalized base data.** Let `M` be compact,
connected and Hausdorff, `σ` symplectic, `π` a Lefschetz pencil for `(σ, J)` with base locus `B`
and normalized base data, and `b₀ ∈ B`. Then there are a compact connected Hausdorff manifold
`X` modelled on `Fin 2 → ℂ`, a symplectic form `σ'` on it, compatible with an almost complex
structure `J'`, a Lefschetz pencil `π'` for `(σ', J')` with base locus `B'`, where
`B'.card + 1 = B.card`, which has normalized base data, and a map `β : X → M` such that:
* `β` is smooth and pseudoholomorphic from `J'` to `J`;
* there is a closed set `E ⊆ X` with `β '' E = {b₀}`, such that `β` restricts to a
  diffeomorphism from `Eᶜ` onto `{b₀}ᶜ`, and `π' x = π (β x)` at every `x ∉ E ∪ B'`;
* `β` maps `B'` bijectively onto `B \ {b₀}`, and the critical points of `π'` bijectively onto
  those of `π`;
* for each `t`, `β` restricts to a homeomorphism from the fibre closure of `π'` over `t` onto
  that of `π`;
* if `M`, re-modelled on `EuclideanSpace ℂ (Fin 2)` with the volume orientation of `σ`, is a
  sum of `M₀` with `N` copies of `ℙ²‾`, then `X`, with the volume orientation of `σ'`, is such a
  sum with `N + 1` copies. -/
theorem IsNormalizedBaseData.exists_blowup (hσ : σ.IsSymplectic) (hP : IsLefschetzPencil σ J B π)
    (hD : IsNormalizedBaseData σ J B π δ ψ g) {b₀ : M} (hb₀ : b₀ ∈ B) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin 2 → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (σ' : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) X)
      (J' : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) X) (B' : Finset X)
      (π' : B'.complOpens → ℙ ℂ (Fin 2 → ℂ)) (β : X → M) (hσ' : σ'.IsSymplectic),
      σ'.Compatible J' ∧ IsLefschetzPencil σ' J' B' π' ∧ B'.card + 1 = B.card ∧
      (∃ (δ' : ℝ) (ψ' : X → StdSpace (Fin 2) → X) (g' : X → GL (Fin 2) ℂ),
        IsNormalizedBaseData σ' J' B' π' δ' ψ' g') ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ β ∧ IsPseudoholomorphic J' J β ∧
      (∃ E : Set X, IsClosed E ∧ β '' E = {b₀} ∧
        (∃ (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens M),
          (U : Set X) = Eᶜ ∧ (V : Set M) = {b₀}ᶜ ∧
          ∃ e : U ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℂ), 𝓘(ℝ, Fin 2 → ℂ)⟯ V, ∀ x, (e x : M) = β x) ∧
        ∀ x : B'.complOpens, (x : X) ∉ E → ∃ y : B.complOpens, (y : M) = β x ∧ π' x = π y) ∧
      BijOn β B' (B.erase b₀ : Set M) ∧
      BijOn β (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π')
        (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π) ∧
      (∀ t, ∃ e : fiberClosure B' π' t ≃ₜ fiberClosure B π t, ∀ x, (e x : M) = β x) ∧
      ∀ {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
        {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type}
        [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
        {oM₀ : Manifold.Orientation I₀ M₀ (Fin 4)} {N : ℕ},
        IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hσ.isNondegenerate) N →
          IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hσ'.isNondegenerate)
            (N + 1) := by
  set hN := hD.isNormalizedAt hb₀
  set c := hN.blowupChart
  have hδ := hD.pos
  have hl : 0 < δ / 3 := by positivity
  have hε : 0 < min (1 / 2) (δ / 3) := lt_min (by norm_num) hl
  have hε₁ : min (1 / 2) (δ / 3) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlε : δ / 3 + min (1 / 2) (δ / 3) < δ := by linarith [min_le_right (1 / 2 : ℝ) (δ / 3)]
  have hψ := hD.isNormalizedBallEmbedding hb₀ hl hε hε₁ hlε
  have hh := BlowupModel.isBlowupProfile_blowupProfile hl hε
  have hJψ : ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (δ / 3 + min (1 / 2) (δ / 3)),
      IsPseudoholomorphicAt (stdComplexStructure (Fin 2)).constSmooth J (ψ b₀) z :=
    fun _ hz ↦ hD.isPseudoholomorphicAt hb₀ hlε hz
  have hπ := hD.pencil_eq_smul_mk_blowupChart hb₀
  have hπs := hP.isLefschetzFibration.contMDiff
  refine ⟨Blowup c, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, _, _, _, Blowup.blowdown c, hψ.isSymplectic_normalizedBlowupForm hh hσ,
    hψ.compatible_normalizedBlowupForm hh hJψ, hD.isLefschetzPencil_blowup hP hb₀ hl hε hε₁ hlε hh,
    Blowup.card_blowdownPreimage_add_one hb₀,
    ⟨_, _, _, hD.blowup hb₀ hψ hh hJψ (image_mono (closedBall_subset_ball hlε))⟩,
    Blowup.contMDiff_blowdown_real c, Blowup.isPseudoholomorphic_blowdown c J _,
    ⟨Blowup.exceptionalDivisor c, Blowup.isClosed_exceptionalDivisor c, ?_,
      ⟨Blowup.offDivisorOpens c, Blowup.puncturedOpens c, Blowup.coe_offDivisorOpens c, ?_,
        Blowup.blowdownRealDiffeomorph c, Blowup.coe_blowdownRealDiffeomorph_apply c⟩, ?_⟩,
    Blowup.bijOn_blowdown_blowdownPreimage B, Blowup.bijOn_blowdown_criticalSet_pencilMap hπ hb₀,
    fun t ↦ ⟨Blowup.fiberClosureHomeomorph c π (g b₀) t hb₀ hπs hπ,
      Blowup.coe_fiberClosureHomeomorph_apply hb₀ hπs hπ⟩,
    fun hM ↦ hψ.isReversedProjectiveSum_succ hh hJψ hM⟩
  · ext y
    simp [Blowup.exceptionalDivisor_def, Blowup.blowdown_ofDirection, eq_comm]
  · ext x
    simp [Blowup.mem_puncturedOpens]
  · intro x hx
    exact ⟨⟨_, (Blowup.blowdown_mem_complOpens_iff hx).2 (Finset.mem_complOpens.1 x.property)⟩,
      rfl, Blowup.pencilMap_of_notMem hx _⟩

end SymplecticGeometry

end

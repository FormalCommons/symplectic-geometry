/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.ConnectedSum.Orientation
public import SymplecticGeometry.Geometry.Manifold.ConnectedSum.Iterate
public import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.Remodel
public import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.AlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Manifold.ComplexOrientation
import SymplecticGeometry.Geometry.Manifold.Orientation.ComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# The volume orientation of the normalized blowup form

Let `hN : IsNormalizedAt σ J p₀ δ ψ₀` normalize a symplectic form `σ` and an almost complex
structure `J` at `p₀`, and let `hψ` be a normalized ball embedding for `hN`, pseudoholomorphic
from the standard structure to `J` on the closed ball of radius `l + ε`, so that for a blowup
profile `h` the form `hψ.normalizedBlowupForm h` on the blowup `Blowup hN.blowupChart` is
compatible with the almost complex blowup of `J`. This file shows that, for the volume
orientations of `σ` and of the blowup form, the blowup is the oriented connected sum of `M` with
the reversed projective space.

Each of the two forms tames its almost complex structure, so its volume orientation is the
complex orientation of that structure
(`TauCeti.SmoothTwoForm.Tames.volumeOrientation_eq_orientation`).
A map whose differential is injective and intertwines two almost complex structures preserves
their complex orientations (Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation`). This applies to
the blowup chart at `p₀`, which is pseudoholomorphic from `J` to the standard structure, and to
the blowdown off the exceptional divisor, which is pseudoholomorphic from the almost complex
blowup to `J` (`SymplecticGeometry.Blowup.isPseudoholomorphicAt_blowdown`) and a local
diffeomorphism there (`SymplecticGeometry.Blowup.isLocalDiffeomorphAt_blowdown_real`). These
are the two hypotheses of
`Blowup.nonempty_orientationPreserving_diffeomorph_connectedSum_of_isOrientationPreservingAt`,
once `M` and the blowup are re-modelled on `EuclideanSpace ℂ (Fin (n + 1))` and the volume
orientations carried along (`SymplecticGeometry.euclideanVolumeOrientation`).

## Main results

All of them are in the namespace `SymplecticGeometry`.

* `IsNormalizedAt.isOrientationPreservingAt_euclideanChart`: the re-modelled blowup chart
  preserves orientation at `p₀`, from the volume orientation of `σ` to the complex
  orientation of `EuclideanSpace ℂ (Fin (n + 1))`.
* `IsNormalizedBallEmbedding.isOrientationPreservingAt_blowdown`: off the exceptional divisor, the
  blowdown preserves orientation from the volume orientation of the blowup form to that of `σ`.
* `IsNormalizedBallEmbedding.nonempty_orientationPreserving_diffeomorph_connectedSum`:
  the re-modelled blowup, oriented by the blowup form, is orientation-preservingly diffeomorphic
  to the oriented connected sum of `M`, oriented by `σ`, and the reversed projective space.
* `IsNormalizedBallEmbedding.isReversedProjectiveSum_succ`: in complex dimension two, blowing up
  adds one copy of the reversed projective plane to an iterated sum `M₀ # N ℙ²‾`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.1
  (the symplectic blowup and its form).
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in Mathematics
  20, AMS (1999), §2.2 (blowing up a point of a four-manifold adds a copy of ℙ²‾).
-/

public section

open Module Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M}

namespace IsNormalizedAt

variable (hN : IsNormalizedAt σ J p₀ δ ψ₀)
include hN

/-- **The blowup chart preserves orientation at the centre.** Re-model `M` on
`EuclideanSpace ℂ (Fin (n + 1))` and carry the volume orientation of the nondegenerate form `σ`
to it (`euclideanVolumeOrientation`). Then the re-modelled blowup chart
`hN.blowupChart.euclideanChart` preserves orientation at `p₀`, from that orientation to the
complex orientation of `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isOrientationPreservingAt_euclideanChart :
    (euclideanVolumeOrientation hN.compatible.isNondegenerate).IsOrientationPreservingAt
      (complexManifoldOrientationOfFinrank (EuclideanSpace ℂ (Fin (n + 1)))
        (EuclideanSpace ℂ (Fin (n + 1))) (r := n) (by simp))
      hN.blowupChart.euclideanChart (remodelHomeomorph _ M p₀) := by
  have hk : finrank ℝ (Fin (n + 1) → ℂ) = 2 * n + 1 + 1 := by
    rw [Complex.finrank_real_pi, Fintype.card_fin]; ring
  set c := hN.blowupChart
  -- The centre, read through the re-modelled copy.
  set p := (remodelHomeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm M).symm
    (remodelHomeomorph _ M p₀)
  have hp : p ∈ c.source := by simpa [p] using c.mem_source
  -- The blowup chart is pseudoholomorphic at the centre, from `J` to the standard structure.
  have hhol := (hN.blowupChart_isHolomorphic.isPseudoholomorphicWithinAt hp
    ).isPseudoholomorphicAt_of_mem_nhds (c.open_source.mem_nhds hp)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) c p) :=
    ((c.toOpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas
      hN.blowupChart_mem_maximalAtlas hp).isInvertible_mfderiv (by simp)).injective
  have hc := J.isOrientationPreservingAt_orientation hk hk
    (f := c) (J₂ := SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
      (Fin (n + 1) → ℂ)) hhol.mfderiv_apply_commute hinj
  rw [SmoothAlmostComplexStructure.orientation_ofComplexManifold_eq (by simp),
    ← hN.compatible.tames.reindex_volumeOrientation_eq_orientation (n := n + 1) (by simp)
      (by ring)] at hc
  -- The identification of `Fin (n + 1) → ℂ` with the Hermitian space is complex linear.
  have hΨ := ((EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm.isLocalDiffeomorph
    (c p)).isOrientationPreservingAt_complexManifoldOrientationOfFinrank (r := n)
      (Module.finrank_fin_fun ℂ)
      finrank_euclideanSpace_fin ∞
  have he : ⇑c.euclideanChart =
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm ∘ c ∘
        (remodelHomeomorph _ M).symm := by
    funext x
    simp [BlowupChart.euclideanChart_def]
  rw [he]
  exact hΨ.comp (f := c ∘ (remodelHomeomorph _ M).symm) (hc.comp
    (isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation
    hN.compatible.isNondegenerate _))

end IsNormalizedAt

namespace IsNormalizedBallEmbedding

open BlowupModel

variable [T2Space M] {hN : IsNormalizedAt σ J p₀ δ ψ₀} {ψ : StdSpace (Fin (n + 1)) → M}
  {r l ε : ℝ} (hψ : IsNormalizedBallEmbedding hN ψ r l ε) {h : ℝ → ℝ}
  (hh : IsBlowupProfile l ε h)
  (hJψ : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin (n + 1))) (l + ε),
    IsPseudoholomorphicAt (stdComplexStructure (Fin (n + 1))).constSmooth J ψ z)
include hh hJψ

/-- **The blowdown preserves the volume orientations off the exceptional divisor.** Let `ψ` be a
normalized ball embedding, pseudoholomorphic from the standard structure to `J` on the closed
ball of radius `l + ε`, and `h` a blowup profile. At every point off the exceptional divisor, the
blowdown preserves orientation, from the volume orientation of the blowup form
`hψ.normalizedBlowupForm h` to that of `σ`. -/
theorem isOrientationPreservingAt_blowdown {q : Blowup hN.blowupChart}
    (hq : q ∉ Blowup.exceptionalDivisor hN.blowupChart) :
    ((hψ.isNondegenerate_normalizedBlowupForm hh hJψ).volumeOrientation (n := n + 1)
        (by simp)).IsOrientationPreservingAt
      (hN.compatible.isNondegenerate.volumeOrientation (n := n + 1) (by simp))
      (Blowup.blowdown hN.blowupChart) q := by
  rw [(hψ.compatible_normalizedBlowupForm hh hJψ).tames.volumeOrientation_eq_orientation,
    hN.compatible.tames.volumeOrientation_eq_orientation]
  exact SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation _ _ _
    (Blowup.isPseudoholomorphicAt_blowdown hN.blowupChart J hN.blowupChart_isHolomorphic
      q).mfderiv_apply_commute
    ((Blowup.isLocalDiffeomorphAt_blowdown_real hN.blowupChart hq).isInvertible_mfderiv
      (by simp)).injective

/-- Off the exceptional divisor, the blowdown, read between the copies of the blowup and of `M`
re-modelled on `EuclideanSpace ℂ (Fin (n + 1))`, preserves orientation from the volume orientation
of the blowup form to that of `σ`, both carried to the re-modelled copies
(`euclideanVolumeOrientation`). -/
theorem isOrientationPreservingAt_remodel_blowdown {q : Blowup hN.blowupChart}
    (hq : q ∉ Blowup.exceptionalDivisor hN.blowupChart) :
    (euclideanVolumeOrientation (hψ.isNondegenerate_normalizedBlowupForm hh hJψ)
      ).IsOrientationPreservingAt (euclideanVolumeOrientation hN.compatible.isNondegenerate)
      (remodelHomeomorph _ M ∘ Blowup.blowdown hN.blowupChart ∘
        (remodelHomeomorph _ (Blowup hN.blowupChart)).symm)
      (remodelHomeomorph _ (Blowup hN.blowupChart) q) := by
  set q' := (remodelHomeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm
    (Blowup hN.blowupChart)).symm (remodelHomeomorph _ _ q)
  have hq' : q' ∉ Blowup.exceptionalDivisor hN.blowupChart := by simpa [q'] using hq
  exact (isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation
    hN.compatible.isNondegenerate _).comp
    (f := Blowup.blowdown hN.blowupChart ∘ (remodelHomeomorph _ (Blowup hN.blowupChart)).symm)
    (((hψ.isOrientationPreservingAt_blowdown hh hJψ hq').reindex _).comp
      (isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation
        (hψ.isNondegenerate_normalizedBlowupForm hh hJψ) _))

/-- **The symplectic blowup as an oriented connected sum.** Let `M` be connected, `ψ` a
normalized ball embedding for the normalization `hN` of `(σ, J)` at `p₀`, pseudoholomorphic from
the standard structure to `J` on the closed ball of radius `l + ε`, and `h` a blowup profile.
Re-model `M` and the blowup on `EuclideanSpace ℂ (Fin (n + 1))`, oriented by the volume
orientations of `σ` and of the blowup form `hψ.normalizedBlowupForm h`
(`euclideanVolumeOrientation`). Then there is a diffeomorphism from the blowup onto Tau Ceti's
oriented connected sum of `M` and the projective space with the opposite of its complex
orientation, which preserves orientation at every point. -/
theorem nonempty_orientationPreserving_diffeomorph_connectedSum [ConnectedSpace M] :
    Nonempty {Φ : Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm
          (Blowup hN.blowupChart)
        ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))), 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))⟯
        OrientedConnectedSum (euclideanVolumeOrientation hN.compatible.isNondegenerate)
          (-EuclideanComplexProjectiveSpace.orientation n) //
      ∀ p, (euclideanVolumeOrientation
        (hψ.isNondegenerate_normalizedBlowupForm hh hJψ)).IsOrientationPreservingAt
        (OrientedConnectedSum.orientation _ _) Φ p} :=
  Blowup.nonempty_orientationPreserving_diffeomorph_connectedSum_of_isOrientationPreservingAt
    hN.blowupChart _ hN.isOrientationPreservingAt_euclideanChart _
    fun _ hq ↦ hψ.isOrientationPreservingAt_remodel_blowdown hh hJψ hq

end IsNormalizedBallEmbedding

namespace IsNormalizedBallEmbedding

open BlowupModel

/-- **Blowing up adds a copy of the reversed projective plane.** Let `M` be a compact connected
four-manifold, charted on `Fin 2 → ℂ`, `ψ` a normalized ball embedding for the
normalization `hN` of `(σ, J)` at `p₀`, pseudoholomorphic from the standard structure to `J` on
the closed ball of radius `l + ε`, and `h` a blowup profile. If `M`, re-modelled on
`EuclideanSpace ℂ (Fin 2)` and oriented by `σ`, is an iterated sum `M₀ # N ℙ²‾`, then the blowup,
re-modelled and oriented by the blowup form `hψ.normalizedBlowupForm h`, is a sum
`M₀ # (N + 1) ℙ²‾`. -/
theorem isReversedProjectiveSum_succ {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
    [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
    {p₀ : M} {δ : ℝ} {ψ₀ : StdSpace (Fin 2) → M} {hN : IsNormalizedAt σ J p₀ δ ψ₀}
    {ψ : StdSpace (Fin 2) → M} {r l ε : ℝ} (hψ : IsNormalizedBallEmbedding hN ψ r l ε)
    {h : ℝ → ℝ} (hh : IsBlowupProfile l ε h)
    (hJψ : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin 2)) (l + ε),
      IsPseudoholomorphicAt (stdComplexStructure (Fin 2)).constSmooth J ψ z)
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {oM₀ : Manifold.Orientation I₀ M₀ (Fin 4)} {N : ℕ}
    (hM : IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hN.compatible.isNondegenerate)
      N) :
    IsReversedProjectiveSum oM₀
      (euclideanVolumeOrientation (hψ.isNondegenerate_normalizedBlowupForm hh hJψ)) (N + 1) := by
  have : Nonempty M := ⟨p₀⟩
  obtain ⟨Φ, hΦ⟩ := hψ.nonempty_orientationPreserving_diffeomorph_connectedSum hh hJψ
  exact hM.succ Φ hΦ

end IsNormalizedBallEmbedding

end SymplecticGeometry

end

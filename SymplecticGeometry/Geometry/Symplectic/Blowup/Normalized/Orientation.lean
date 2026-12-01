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
public import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.AlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Manifold.ComplexOrientation
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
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
orientations carried along (`TauCeti.Manifold.Orientation.map`).

## Main definitions

Both in the namespace `SymplecticGeometry`.

* `euclideanRemodelDiffeomorph n X`: the identity of a real manifold `X` charted on
  `Fin (n + 1) → ℂ`, as a smooth real diffeomorphism onto its copy re-modelled on
  `EuclideanSpace ℂ (Fin (n + 1))`.
* `euclideanVolumeOrientation hτ`: the volume orientation of a nondegenerate two-form `τ` on `X`,
  carried to that copy.

## Main results

The first result is in the namespace `TauCeti.SmoothAlmostComplexStructure`, the others in
`SymplecticGeometry`.

* `orientation_ofComplexManifold_eq`: on a complex manifold, the complex orientation of its
  almost complex structure is `SymplecticGeometry.complexManifoldOrientationOfFinrank`.
* `IsNormalizedAt.isOrientationPreservingAt_euclideanChart`: the re-modelled blowup chart
  preserves orientation at `p₀`, from the volume orientation of `σ` to the complex orientation of
  `EuclideanSpace ℂ (Fin (n + 1))`.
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

namespace TauCeti.SmoothAlmostComplexStructure

open scoped ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a complex manifold of complex dimension `r + 1`, the complex orientation of its almost
complex structure, indexed by `Fin (2 * r + 1 + 1)`, is the canonical orientation
`SymplecticGeometry.complexManifoldOrientationOfFinrank`. -/
theorem orientation_ofComplexManifold_eq {r : ℕ} (hE : finrank ℂ E = r + 1)
    (hk : finrank ℝ E = 2 * r + 1 + 1) :
    (ofComplexManifold E M).orientation hk =
      SymplecticGeometry.complexManifoldOrientationOfFinrank E M hE := by
  refine Manifold.Orientation.ext fun x ↦ ?_
  have h₀ := congrArg (·.orientationAt x) (orientation_ofComplexManifold (E := E) (M := M))
  simp only [orientationAt_orientation,
    orientationAt_complexManifoldOrientation_eq_complexOrientation] at h₀
  -- The complex orientation of a structure for two indexings of the same dimension.
  have key : ∀ {k k' : ℕ} (hk : finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = k)
      (hk' : finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = k') (h : k' = k),
      ((ofComplexManifold E M).almostComplexStructureAt x).orientation hk =
        Orientation.reindex ℝ _ (finCongr h)
          (((ofComplexManifold E M).almostComplexStructureAt x).orientation hk') := by
    intro k k' hk hk' h
    subst h
    rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
  rw [orientationAt_orientation,
    SymplecticGeometry.orientationAt_complexManifoldOrientationOfFinrank,
    key hk (finrank_real_of_complex E) (by rw [hE]; ring), h₀]

end TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M}

variable (n) in
/-- The identity of a real manifold `X` charted on `Fin (n + 1) → ℂ`, as a smooth real
diffeomorphism onto its copy `Remodel _ X` re-modelled on `EuclideanSpace ℂ (Fin (n + 1))`. -/
noncomputable def euclideanRemodelDiffeomorph (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] :
    X ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))⟯
      Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X :=
  (remodelDiffeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X).restrictScalars'
    ℝ

theorem euclideanRemodelDiffeomorph_def (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] :
    euclideanRemodelDiffeomorph n X =
      (remodelDiffeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm
        X).restrictScalars' ℝ :=
  (rfl)

@[simp]
theorem coe_euclideanRemodelDiffeomorph (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] :
    ⇑(euclideanRemodelDiffeomorph n X) = remodelHomeomorph _ X := by
  rw [euclideanRemodelDiffeomorph_def, Diffeomorph.coe_restrictScalars', coe_remodelDiffeomorph]

@[simp]
theorem coe_euclideanRemodelDiffeomorph_symm (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] :
    ⇑(euclideanRemodelDiffeomorph n X).symm = (remodelHomeomorph _ X).symm := by
  rw [euclideanRemodelDiffeomorph_def, Diffeomorph.restrictScalars'_symm,
    Diffeomorph.coe_restrictScalars', coe_remodelDiffeomorph_symm]

/-- The volume orientation of a nondegenerate two-form `τ` on a real manifold `X` charted on
`Fin (n + 1) → ℂ`, reindexed to `Fin (2 * n + 1 + 1)` and carried to the copy of `X` re-modelled
on `EuclideanSpace ℂ (Fin (n + 1))` along `euclideanRemodelDiffeomorph n X`. -/
noncomputable def euclideanVolumeOrientation {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X]
    {τ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) X} (hτ : τ.IsNondegenerate) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))
      (Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X) (Fin (2 * n + 1 + 1)) :=
  ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring))).map
    (euclideanRemodelDiffeomorph n X) (by simp) (by simp [finrank_real_of_complex]; ring)

section EuclideanVolumeOrientation

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ X] {τ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) X}
  (hτ : τ.IsNondegenerate)

theorem euclideanVolumeOrientation_def :
    euclideanVolumeOrientation hτ =
      ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring))).map
        (euclideanRemodelDiffeomorph n X) (by simp) (by simp [finrank_real_of_complex]; ring) :=
  (rfl)

/-- If `τ` tames an almost complex structure `J`, the volume orientation of `τ`, reindexed to
`Fin (2 * n + 1 + 1)`, is the complex orientation of `J`. -/
theorem reindex_volumeOrientation_eq_orientation
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) X}
    (hJ : τ.Tames J) (hk : finrank ℝ (Fin (n + 1) → ℂ) = 2 * n + 1 + 1) :
    (hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring)) =
      J.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [hJ.orientationAt_reindex_volumeOrientation,
      SmoothAlmostComplexStructure.orientationAt_orientation]

/-- The identity of `X`, read from `X` to its re-modelled copy, preserves orientation at every
point, from the reindexed volume orientation of `τ` to `euclideanVolumeOrientation hτ`. -/
theorem isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation (x : X) :
    ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex
        (finCongr (by ring))).IsOrientationPreservingAt (euclideanVolumeOrientation hτ)
      (remodelHomeomorph _ X) x := by
  rw [← coe_euclideanRemodelDiffeomorph]
  exact Manifold.Orientation.isOrientationPreservingAt_map _ _ _ _ x

/-- The identity of `X`, read from its re-modelled copy to `X`, preserves orientation at every
point, from `euclideanVolumeOrientation hτ` to the reindexed volume orientation of `τ`. -/
theorem isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation
    (y : Remodel (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm X) :
    (euclideanVolumeOrientation hτ).IsOrientationPreservingAt
      ((hτ.volumeOrientation (n := n + 1) (by simp)).reindex (finCongr (by ring)))
      (remodelHomeomorph _ X).symm y := by
  rw [← coe_euclideanRemodelDiffeomorph_symm]
  exact Manifold.Orientation.isOrientationPreservingAt_map_symm _ _ _ _ y

end EuclideanVolumeOrientation

namespace IsNormalizedAt

variable (hN : IsNormalizedAt σ J p₀ δ ψ₀)
include hN

/-- **The blowup chart preserves orientation at the centre.** Re-model `M` on
`EuclideanSpace ℂ (Fin (n + 1))` and carry the volume orientation of the nondegenerate form `σ`
to it (`euclideanVolumeOrientation`). Then the re-modelled blowup chart
`hN.blowupChart.euclideanChart` preserves orientation at `p₀`, from that orientation to the
complex orientation of `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isOrientationPreservingAt_euclideanChart (hσ : σ.IsNondegenerate) :
    (euclideanVolumeOrientation hσ).IsOrientationPreservingAt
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
    ← reindex_volumeOrientation_eq_orientation hσ hN.compatible.tames hk] at hc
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
    (isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation hσ _))

end IsNormalizedAt

namespace IsNormalizedBallEmbedding

open BlowupModel

variable [T2Space M] {hN : IsNormalizedAt σ J p₀ δ ψ₀} {ψ : StdSpace (Fin (n + 1)) → M}
  {r l ε : ℝ} (hψ : IsNormalizedBallEmbedding hN ψ r l ε) {h : ℝ → ℝ}
  (hh : IsBlowupProfile l ε h)
  (hJψ : ∀ z ∈ Metric.closedBall (0 : StdSpace (Fin (n + 1))) (l + ε),
    IsPseudoholomorphicAt (stdComplexStructure (Fin (n + 1))).constSmooth J ψ z)
  (hσ : σ.IsNondegenerate) (hτ : (hψ.normalizedBlowupForm h).IsNondegenerate)
include hh hJψ

/-- **The blowdown preserves the volume orientations off the exceptional divisor.** Let `ψ` be a
normalized ball embedding, pseudoholomorphic from the standard structure to `J` on the closed
ball of radius `l + ε`, and `h` a blowup profile. At every point off the exceptional divisor, the
blowdown preserves orientation, from the volume orientation of the blowup form
`hψ.normalizedBlowupForm h` to that of `σ`. -/
theorem isOrientationPreservingAt_blowdown {q : Blowup hN.blowupChart}
    (hq : q ∉ Blowup.exceptionalDivisor hN.blowupChart) :
    (hτ.volumeOrientation (n := n + 1) (by simp)).IsOrientationPreservingAt
      (hσ.volumeOrientation (n := n + 1) (by simp)) (Blowup.blowdown hN.blowupChart) q := by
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
    (euclideanVolumeOrientation hτ).IsOrientationPreservingAt (euclideanVolumeOrientation hσ)
      (remodelHomeomorph _ M ∘ Blowup.blowdown hN.blowupChart ∘
        (remodelHomeomorph _ (Blowup hN.blowupChart)).symm)
      (remodelHomeomorph _ (Blowup hN.blowupChart) q) := by
  set q' := (remodelHomeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toDiffeomorph.symm
    (Blowup hN.blowupChart)).symm (remodelHomeomorph _ _ q)
  have hq' : q' ∉ Blowup.exceptionalDivisor hN.blowupChart := by simpa [q'] using hq
  exact (isOrientationPreservingAt_remodelHomeomorph_euclideanVolumeOrientation hσ _).comp
    (f := Blowup.blowdown hN.blowupChart ∘ (remodelHomeomorph _ (Blowup hN.blowupChart)).symm)
    (((hψ.isOrientationPreservingAt_blowdown hh hJψ hσ hτ hq').reindex _).comp
      (isOrientationPreservingAt_remodelHomeomorph_symm_euclideanVolumeOrientation hτ _))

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
        OrientedConnectedSum (euclideanVolumeOrientation hσ)
          (-EuclideanComplexProjectiveSpace.orientation n) //
      ∀ p, (euclideanVolumeOrientation hτ).IsOrientationPreservingAt
        (OrientedConnectedSum.orientation _ _) Φ p} :=
  Blowup.nonempty_orientationPreserving_diffeomorph_connectedSum_of_isOrientationPreservingAt
    hN.blowupChart _ (hN.isOrientationPreservingAt_euclideanChart hσ) _
    fun _ hq ↦ hψ.isOrientationPreservingAt_remodel_blowdown hh hJψ hσ hτ hq

end IsNormalizedBallEmbedding

namespace IsNormalizedBallEmbedding

open BlowupModel

/-- **Blowing up adds a copy of the reversed projective plane.** Let `M` be a compact connected
symplectic four-manifold, charted on `Fin 2 → ℂ`, `ψ` a normalized ball embedding for the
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
    (hσ : σ.IsNondegenerate) (hτ : (hψ.normalizedBlowupForm h).IsNondegenerate)
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {oM₀ : Manifold.Orientation I₀ M₀ (Fin 4)} {N : ℕ}
    (hM : IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hσ) N) :
    IsReversedProjectiveSum oM₀ (euclideanVolumeOrientation hτ) (N + 1) := by
  have : Nonempty M := ⟨p₀⟩
  obtain ⟨Φ, hΦ⟩ := hψ.nonempty_orientationPreserving_diffeomorph_connectedSum hh hJψ hσ hτ
  exact hM.succ Φ hΦ

end IsNormalizedBallEmbedding

end SymplecticGeometry

end

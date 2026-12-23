/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder

/-!
# Following the extra marks along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, let `w` be unfoldings of the charts at
the points `x.b α`, and let `α` be a datum. For `τ` near `0`, the pair of the map `v.u τ` and the
simplex coordinate of the flow lines `v.flowLine τ` follows the extra marks of `α`
(`Floer.ThickenedTrajectory.FollowsMarks`), and its followed marks tend to the extra marks as
`τ` tends to `0`. This is the part of the moving term of [Pardon2016], §10 and Appendix C, that
makes it defined near a thickened trajectory along a variation. Each extra mark is continued by a
path, smooth near `0`, that is for `τ` near `0` the only point of its neighbourhood
`x.markNbhd w α k` sent into the divisor
(`Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`).

* `Floer.ThickenedTrajectory.Variation.exists_continuousAt_followedMarks_eq`: positions of the
  extra marks, equal to the extra marks at `0` and continuous at `0`, that are the followed marks
  of the pair for `τ` near `0`.
* `Floer.ThickenedTrajectory.Variation.eventually_followsMarks`: the pair follows the marks for
  `τ` near `0`.

Both only supply these continuations to the lemmas on the construction of the followed marks
that stable maps and Floer trajectories share,
`SymplecticGeometry.CurveChart.Unfolding.exists_continuousAt_followedMarks_eq` and
`SymplecticGeometry.CurveChart.Unfolding.eventually_followsMarks`; that the followed marks then
lie in any given neighbourhood of the tuple of extra marks is
`SymplecticGeometry.CurveChart.Unfolding.eventually_followedMarks_mem`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology

namespace SymplecticGeometry

open CurveChart.Unfolding (followedMarks)

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ γx γy β h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ γx γy β h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **The pair of a variation follows the extra marks, near their positions.** There are
positions `ζ τ` of the extra marks of a datum `α`, equal to the extra marks at `τ = 0` and
continuous at `0`, such that for `τ` near `0` the pair of `v.u τ` and the simplex coordinate of
`v.flowLine τ` follows the extra marks of `α` and its followed marks are `ζ τ`. Each `ζ τ k` is
the continuation of the `k`-th mark
(`Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`), and these are the
followed marks by `CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`. -/
theorem exists_continuousAt_followedMarks_eq :
    ∃ ζ : ℝ → Fin α.val.2.r →
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ,
      ζ 0 = (x.marking α).point ∘ Sum.inr ∧ ContinuousAt ζ 0 ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∃ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
        followedMarks hf = ζ τ :=
  (w α).exists_continuousAt_followedMarks_eq _ _ fun k ↦
    let ⟨Q, hQ₀, hQ, _⟩ := v.exists_continuation_extraMark_mfderiv_eq_markCorrection w α k
    ⟨Q, hQ₀, hQ.self_of_nhds.1.continuousAt, hQ.mono fun _ ⟨_, hm, h⟩ ↦
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨hm, (h _ hm).2 rfl⟩, fun z hz ↦ (h z hz.1).1 hz.2⟩⟩

/-- **The pair of a variation follows the extra marks**: for `τ` near `0`, the pair of `v.u τ`
and the simplex coordinate of `v.flowLine τ` follows the extra marks of `α`
(`Variation.exists_continuation_extraMark_mfderiv_eq_markCorrection`,
`CurveChart.Unfolding.eventually_followsMarks`). -/
theorem eventually_followsMarks :
    ∀ᶠ τ in 𝓝 (0 : ℝ), x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) :=
  (w α).eventually_followsMarks _ _ fun k ↦
    let ⟨Q, hQ₀, hQ, _⟩ := v.exists_continuation_extraMark_mfderiv_eq_markCorrection w α k
    ⟨Q, hQ₀, hQ.self_of_nhds.1.continuousAt, hQ.mono fun _ ⟨_, hm, h⟩ ↦
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨hm, (h _ hm).2 rfl⟩, fun z hz ↦ (h z hz.1).1 hz.2⟩⟩

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

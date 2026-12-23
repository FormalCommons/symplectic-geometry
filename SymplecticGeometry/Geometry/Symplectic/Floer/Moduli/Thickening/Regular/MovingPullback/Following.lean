/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Sphere

/-!
# Following the extra marks along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, let `w` be unfoldings of the charts at
the points `x.b α`, and let `α` be a datum. For `τ` near `0`, the pair of the map `v.u τ` and the
simplex coordinate of the flow lines `v.flowLine τ` follows the extra marks of `α`
(`Floer.ThickenedTrajectory.FollowsMarks`), and its followed marks tend to the extra marks as
`τ` tends to `0`. This is the part of the moving term of [Pardon2016], §10 and Appendix C, that
makes it defined near a thickened trajectory along a variation.

* `Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_mem_markNbhd`: each extra
  mark is continued by a path, continuous at `0`, that is for `τ` near `0` the only point of its
  neighbourhood `x.markNbhd w α k` sent into the divisor. On a cylinder this is
  `Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`, at
  the coordinates of the mark given by
  `Floer.ThickenedTrajectory.exists_cylinderPoint_eq_extraMarkPoint`; on a sphere it is
  `Floer.ThickenedTrajectory.Variation.exists_continuation_extraMark_sphere_mem_markNbhd`.
* `Floer.ThickenedTrajectory.Variation.exists_continuousAt_followedMarks_eq`: positions of the
  extra marks, equal to the extra marks at `0` and continuous at `0`, that are the followed marks
  of the pair for `τ` near `0`.
* `Floer.ThickenedTrajectory.Variation.eventually_followsMarks` and
  `Floer.ThickenedTrajectory.Variation.eventually_followedMarks_mem`: the pair follows the marks
  for `τ` near `0`, and its followed marks then lie in any given neighbourhood of the tuple of
  extra marks.

The last three adapt the proofs of
`SymplecticGeometry.StableMap.ThickenedMap.exists_continuousAt_followedMarks_eq`,
`SymplecticGeometry.StableMap.ThickenedMap.eventually_followsMarks` and
`SymplecticGeometry.StableMap.ThickenedMap.eventually_followedMarks_mem` from a smooth family of
maps on the normalization of a stable map to a variation of a thickened trajectory, read on the
normalization of the segment of a datum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology

namespace SymplecticGeometry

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

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **Continuing an extra mark along a variation.** For the `k`-th extra mark of a datum `α`,
there is a path `Q` in the normalization of the segment of `α`, continuous at `0` and starting at
the mark, such that for `τ` near `0`, `Q τ` lies in the `k`-th neighbourhood `x.markNbhd w α k`
and is the only point of it that `v.u τ` and the simplex coordinate of `v.flowLine τ` send into the
divisor of `α`. The mark lies on a cylinder or on a sphere, and the path is the continuation of
the mark there (`Variation.exists_continuation_extraMark_cylinder_mem_markNbhd`,
`Variation.exists_continuation_extraMark_sphere_mem_markNbhd`). -/
theorem exists_continuation_extraMark_mem_markNbhd (k : Fin α.val.2.r) :
    ∃ Q : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ,
      Q 0 = (x.marking α).point (.inr k) ∧ ContinuousAt Q 0 ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), Q τ ∈ x.markNbhd w α k ∧ ∀ z ∈ x.markNbhd w α k,
        z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔ z = Q τ := by
  set m := (x.marking α).point (.inr k)
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) m).1 ∈
      range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨y₀, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hi.symm
    obtain ⟨η, hη₀, hev, -⟩ := v.exists_continuation_extraMark_cylinder_mem_markNbhd w hi.symm hy
    have hP : Continuous fun y : ℝ × ℝ ↦ (⟨m.1,
        ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
          Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :=
      continuous_sigmaMk.comp (OnePoint.continuous_coe.comp (Complex.continuous_cylinderExp.comp
        (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))))
    refine ⟨_, Sigma.ext rfl (heq_of_eq
        (hη₀ ▸ x.snd_marking_point_inr_eq_of_cylinderPoint_eq hi.symm hy).symm),
      hP.continuousAt.comp (x := (0 : ℝ)) hev.self_of_nhds.1.continuousAt, hev.mono fun _ h ↦ h.2⟩
  · obtain ⟨ζ, hζ₀, hev, -⟩ := v.exists_continuation_extraMark_sphere_mem_markNbhd w hv
    exact ⟨_, Sigma.ext rfl (heq_of_eq (hζ₀.trans (TrajectoryDomain.snd_segmentIncl _ _))),
      continuous_sigmaMk.continuousAt.comp (x := (0 : ℝ)) hev.self_of_nhds.1.continuousAt,
      hev.mono fun _ h ↦ h.2⟩

/-- **The pair of a variation follows the extra marks, near their positions.** There are
positions `ζ τ` of the extra marks of a datum `α`, equal to the extra marks at `τ = 0` and
continuous at `0`, such that for `τ` near `0` the pair of `v.u τ` and the simplex coordinate of
`v.flowLine τ` follows the extra marks of `α` and its followed marks are `ζ τ`. Each `ζ τ k` is
the continuation of the `k`-th mark
(`Variation.exists_continuation_extraMark_mem_markNbhd`). -/
theorem exists_continuousAt_followedMarks_eq :
    ∃ ζ : ℝ → Fin α.val.2.r →
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ,
      ζ 0 = (x.marking α).point ∘ Sum.inr ∧ ContinuousAt ζ 0 ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∃ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
        followedMarks hf = ζ τ := by
  choose Q hQ₀ hQc hQ using v.exists_continuation_extraMark_mem_markNbhd w α
  refine ⟨fun τ k ↦ Q k τ, funext hQ₀, continuousAt_pi.2 hQc, ?_⟩
  filter_upwards [eventually_all.2 hQ] with τ hτ
  have hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) :=
    (x.followsMarks_iff w α _ _).2 fun k ↦ ⟨Q k τ, ⟨(hτ k).1, ((hτ k).2 _ (hτ k).1).2 rfl⟩,
      fun z hz ↦ ((hτ k).2 z hz.1).1 hz.2⟩
  exact ⟨hf, funext fun k ↦ (eq_followedMarks hf (hτ k).1 (((hτ k).2 _ (hτ k).1).2 rfl)).symm⟩

/-- **The pair of a variation follows the extra marks**: for `τ` near `0`, the pair of `v.u τ`
and the simplex coordinate of `v.flowLine τ` follows the extra marks of `α`. -/
theorem eventually_followsMarks :
    ∀ᶠ τ in 𝓝 (0 : ℝ), x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) := by
  obtain ⟨ζ, -, -, hζ⟩ := v.exists_continuousAt_followedMarks_eq w α
  exact hζ.mono fun _ ⟨hf, _⟩ ↦ hf

/-- **The followed marks tend to the extra marks along a variation**: for each neighbourhood `N`
of the tuple of extra marks of `α`, for `τ` near `0`, the followed marks of the pair of `v.u τ`
and the simplex coordinate of `v.flowLine τ`, whenever it follows the marks, lie in `N`. -/
theorem eventually_followedMarks_mem
    {N : Set (Fin α.val.2.r →
      Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)}
    (hN : N ∈ 𝓝 ((x.marking α).point ∘ Sum.inr)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ hf : x.FollowsMarks w α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)),
        followedMarks hf ∈ N := by
  obtain ⟨ζ, hζ₀, hζc, hζ⟩ := v.exists_continuousAt_followedMarks_eq w α
  filter_upwards [hζ, hζc.preimage_mem_nhds (hζ₀ ▸ hN)] with τ ⟨hf, hτ⟩ hτN _
  exact (congrArg (· ∈ N) hτ).mpr hτN

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

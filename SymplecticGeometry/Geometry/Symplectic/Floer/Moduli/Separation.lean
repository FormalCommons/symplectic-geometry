/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.TwoMarkings

/-!
# The moduli space of Floer trajectories is Hausdorff

This file proves that `SymplecticGeometry.Floer.trajectoryModuli σ γx γy β` is a Hausdorff space,
for
a compact Hausdorff target `M` (`SymplecticGeometry.Floer.trajectoryModuli.t2Space`).

The space has a countable base (`trajectoryModuli.secondCountableTopology`), so two points whose
neighbourhood filters meet are both limits of one sequence (`Filter.exists_seq_tendsto`), and it
is enough to show that a sequence has at most one limit. Let `x ν` tend to `a` and to `b`. Both
are classes of marked trajectories with their marks forgotten (`exists_forgetMarks_eq`), with
`r` and `s` extra marks, and the sequence lifts twice, to marked classes that tend to each of
these (`tendsto_nhds_iff_exists_marks`). The two lifts have the same trajectories for large `ν`,
so along a subsequence they come from one sequence of classes with `k` extra marks, by keeping
the marks along `e : Fin r ↪ Fin k` and along `e' : Fin s ↪ Fin k`
(`markedModuli.exists_strictMono_restrictMarks_eq_and_eq`). Along a further subsequence the
marked domains of these classes tend to the point of a stable tree `C`, and `C` with the other
marks forgotten is isomorphic to the marked domains of the two limits
(`markedModuli.exists_strictMono_tendsto_markedDomain`,
`markedModuli.nonempty_iso_forget_markedDomain`). The two limits then have isomorphic
trajectories (`MarkedTrajectory.forgetMarks_mk_eq_forgetMarks_mk`), so `a = b`.

## Main results

* `SymplecticGeometry.Floer.trajectoryModuli.t2Space`: the moduli space of trajectories is
  Hausdorff.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  structure of its proof that the space is Hausdorff, by marking the two limits of one sequence,
  putting the two markings together and comparing the limits.
-/

public section

open CategoryTheory Filter TauCeti Topology

namespace SymplecticGeometry

namespace Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  [CompactSpace M] [T2Space M]

/-- **The moduli space of trajectories is Hausdorff**, for compact Hausdorff `M`. A sequence
with two limits lifts to two sequences of marked classes that tend to markings of the two limits;
along a subsequence these come from one sequence of marked classes, and the two limits have
isomorphic trajectories (`MarkedTrajectory.forgetMarks_mk_eq_forgetMarks_mk`).

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
the space of trajectories is Hausdorff. -/
instance trajectoryModuli.t2Space : T2Space (trajectoryModuli σ γx γy β) := by
  -- With a countable base, two points whose neighbourhoods all meet are limits of one sequence.
  refine t2_iff_nhds.2 fun {a b} _ ↦ ?_
  obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝 a ⊓ 𝓝 b)
  have hxa : Tendsto x atTop (𝓝 a) := hx.mono_right inf_le_left
  have hxb : Tendsto x atTop (𝓝 b) := hx.mono_right inf_le_right
  -- Mark the two limits and lift the sequence twice.
  obtain ⟨r, c₁, rfl⟩ := exists_forgetMarks_eq a
  obtain ⟨s, c₂, rfl⟩ := exists_forgetMarks_eq b
  obtain ⟨d₁, hd₁x, hd₁⟩ := tendsto_nhds_iff_exists_marks.1 hxa
  obtain ⟨d₂, hd₂x, hd₂⟩ := tendsto_nhds_iff_exists_marks.1 hxb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd₁x.and hd₂x)
  -- Shifted by `N`, the two lifts have the same trajectories for every `ν`; merge them along a
  -- subsequence.
  obtain ⟨φ, k, e, e', d, hd, hd', hφ, -, -, hdc⟩ :=
    markedModuli.exists_strictMono_restrictMarks_eq_and_eq (fun ν ↦ d₁ (ν + N))
      (fun ν ↦ d₂ (ν + N)) fun ν ↦ by rw [(hN _ le_add_self).1, (hN _ le_add_self).2]
  have hshift : Tendsto (fun ν ↦ φ ν + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have h₁ : Tendsto (fun ν ↦ markedModuli.restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁) :=
    (hd₁.comp hshift).congr fun ν ↦ (hdc ν).1.symm
  have h₂ : Tendsto (fun ν ↦ markedModuli.restrictMarks ⟨d ν, hd' ν⟩) atTop (𝓝 c₂) :=
    (hd₂.comp hshift).congr fun ν ↦ (hdc ν).2.symm
  -- The common limit curve of the merged classes, and representatives of all the classes.
  obtain ⟨ψ, C, hC, hψ, hdC, -, -⟩ := markedModuli.exists_strictMono_tendsto_markedDomain d hd hd'
    h₁ h₂
  obtain ⟨x₁, rfl⟩ := Groupoid.IsoClasses.mk_surjective c₁
  obtain ⟨x₂, rfl⟩ := Groupoid.IsoClasses.mk_surjective c₂
  choose ys hys using fun ν ↦ Groupoid.IsoClasses.mk_surjective (d (ψ ν))
  have hk : ∀ ν, Groupoid.IsoClasses.mk (ys ν) ∈ markedModuli.restrictMarksSet e :=
    fun ν ↦ hys ν ▸ hd (ψ ν)
  have hk' : ∀ ν, Groupoid.IsoClasses.mk (ys ν) ∈ markedModuli.restrictMarksSet e' :=
    fun ν ↦ hys ν ▸ hd' (ψ ν)
  have hψ₁ : Tendsto (fun ν ↦ markedModuli.restrictMarks ⟨Groupoid.IsoClasses.mk (ys ν), hk ν⟩)
      atTop (𝓝 (Groupoid.IsoClasses.mk x₁)) :=
    (h₁.comp hψ.tendsto_atTop).congr fun ν ↦ congrArg _ (Subtype.ext (hys ν).symm)
  have hψ₂ : Tendsto (fun ν ↦ markedModuli.restrictMarks ⟨Groupoid.IsoClasses.mk (ys ν), hk' ν⟩)
      atTop (𝓝 (Groupoid.IsoClasses.mk x₂)) :=
    (h₂.comp hψ.tendsto_atTop).congr fun ν ↦ congrArg _ (Subtype.ext (hys ν).symm)
  have hdC' : Tendsto (fun ν ↦ markedModuli.markedDomain (Groupoid.IsoClasses.mk (ys ν))) atTop
      (𝓝 (C.toModuli hC)) :=
    hdC.congr fun ν ↦ congrArg _ (hys ν).symm
  obtain ⟨f₁⟩ := markedModuli.nonempty_iso_forget_markedDomain hk hC hdC' hψ₁
  obtain ⟨f₂⟩ := markedModuli.nonempty_iso_forget_markedDomain hk' hC hdC' hψ₂
  simp only [markedModuli.restrictMarks_mk, markedModuli.markedDomain_mk] at hψ₁ hψ₂ hdC'
  exact MarkedTrajectory.forgetMarks_mk_eq_forgetMarks_mk _ _ hψ₁ hψ₂ hdC' f₁ f₂

end Floer

end SymplecticGeometry

end

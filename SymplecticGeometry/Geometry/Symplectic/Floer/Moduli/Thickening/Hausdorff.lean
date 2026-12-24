/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.GromovTopology
import SymplecticGeometry.Geometry.Manifold.IsManifold.SecondCountable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.MarkedLift
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.RestrictMarks
import SymplecticGeometry.Topology.Maps.Open

/-!
# Thickened spaces: forgetting the marks is open, a countable base, and lifts of sequences

For compact Hausdorff `M`, this file shows for a thickened space
`SymplecticGeometry.Floer.thickenedModuli σ p q β h 𝔰 A` what
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff` shows for the moduli space of
trajectories.

The classes of marked thickened trajectories with `r'` extra marks have a countable base
(`markedThickenedModuli.instSecondCountableTopology`): their topology is induced by the pair of
the labels `pos`, in a finite discrete set, and the graph, in the nonempty compact subsets of a
second countable space.

Forgetting the marks is open (`thickenedModuli.isOpenMap_forgetMarks`). Let `U` be open and let
a class `c'` with `s` extra marks have the same thickened trajectory as some `c ∈ U`. Both come
from one class `d` by keeping some of its extra marks
(`markedThickenedModuli.exists_restrictMarks_eq_and_eq`). Keeping the marks of `c` is continuous
on an open set around `d` (`markedThickenedModuli.isOpen_restrictMarksSet`,
`markedThickenedModuli.continuous_restrictMarks`), and keeping those of `c'` is open there
(`markedThickenedModuli.isOpenMap_restrictMarks`), so the image of `U` contains a neighbourhood of
the image of `c'`. Since every class of the thickened space comes from a marked class
(`thickenedModuli.exists_forgetMarks_eq`), forgetting the marks on the disjoint union over `r'`
of the spaces of marked classes is a continuous open surjection, which carries the countable base
over (`thickenedModuli.secondCountableTopology`).

A sequence of classes tends to `forgetMarks r' c` exactly when, for large `ν`, it comes from
marked classes that tend to `c` (`thickenedModuli.tendsto_nhds_iff_exists_marks`), by the lifting
of convergent sequences along continuous open maps, `IsOpenMap.tendsto_nhds_iff_exists_lift`.
Since the labels `pos` are locally constant
(`markedThickenedModuli.isLocallyConstant_graph_fst`), the lifts can be taken with eventually the
labels of `c` (`thickenedModuli.exists_marks_of_tendsto_nhds`).

The proofs follow those of `SymplecticGeometry.Floer.markedModuli.instSecondCountableTopology`,
`SymplecticGeometry.Floer.isOpenMap_forgetMarks`,
`SymplecticGeometry.Floer.trajectoryModuli.secondCountableTopology` and
`SymplecticGeometry.Floer.tendsto_nhds_iff_exists_marks`, with the operations on marks of
marked thickened trajectories in place of those of marked trajectories.

## Main results

* `SymplecticGeometry.Floer.markedThickenedModuli.instSecondCountableTopology`: the classes of
  marked thickened trajectories have a countable base.
* `SymplecticGeometry.Floer.thickenedModuli.isOpenMap_forgetMarks`: forgetting the marks is an
  open map.
* `SymplecticGeometry.Floer.thickenedModuli.secondCountableTopology`: the thickened space has a
  countable base.
* `SymplecticGeometry.Floer.thickenedModuli.tendsto_nhds_iff_exists_marks`: a sequence of classes
  tends to `forgetMarks r' c` exactly when it comes, for large `ν`, from marked classes that tend
  to `c`.
* `SymplecticGeometry.Floer.thickenedModuli.exists_marks_of_tendsto_nhds`: such lifts can be
  chosen with eventually the labels `pos` of `c`.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the idea
  of its proof of putting the added marks of two markings of one domain together, which gives
  here the openness of forgetting all the extra marks.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, the thickened Floer trajectories and
  the extra marks of their data.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set Filter
  Topology

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **The classes of marked thickened trajectories have a countable base**, for compact `M`. The
labels `pos` form a finite discrete space; the compact manifold `M`, the universal curve, the
circle, the simplex and the obstruction spaces are second countable, hence so is the space of
nonempty compact subsets of their product in the Vietoris topology; and the topology is induced
by `markedThickenedModuli.graph`. -/
instance markedThickenedModuli.instSecondCountableTopology {r' : ℕ} :
    SecondCountableTopology (markedThickenedModuli σ p q β h 𝔰 A r') :=
  haveI := I.secondCountableTopology_of_sigmaCompact M
  markedThickenedModuli.isInducing_graph.secondCountableTopology

namespace thickenedModuli

/-- **Forgetting the marks is an open map** from the classes of marked thickened trajectories with
`r'` extra marks to the thickened space, for compact Hausdorff `M`. If `c'` with `s` extra marks
has the same thickened trajectory as `c ∈ U`, both come from one class `d` by keeping some of its
marks (`markedThickenedModuli.exists_restrictMarks_eq_and_eq`); keeping the marks of `c` is
continuous near `d` and keeping those of `c'` is open
(`markedThickenedModuli.continuous_restrictMarks`, `markedThickenedModuli.isOpenMap_restrictMarks`),
so the image of `U` contains a neighbourhood of the image of `c'`.

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
the maps forgetting the marks are open, for the thickened spaces. -/
theorem isOpenMap_forgetMarks (r' : ℕ) :
    IsOpenMap (forgetMarks r' : markedThickenedModuli σ p q β h 𝔰 A r' →
      thickenedModuli σ p q β h 𝔰 A) := by
  intro U hU
  refine isOpen_thickenedModuli_iff.2 fun s ↦ isOpen_iff_mem_nhds.2 ?_
  rintro c' ⟨c, hcU, hcc'⟩
  obtain ⟨k, e, e', d, hd, hd', hdc, hdc', -⟩ :=
    markedThickenedModuli.exists_restrictMarks_eq_and_eq c c' hcc'
  -- The classes with `k` extra marks in `restrictMarksSet e` that give a class in `U` when their
  -- marks along `e` are kept form an open set, since `restrictMarksSet e` is open.
  have hT : IsOpen (Subtype.val '' (markedThickenedModuli.restrictMarks ⁻¹' U :
      Set (markedThickenedModuli.restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h)
        (𝔰 := 𝔰) (A := A) e))) :=
    markedThickenedModuli.isOpen_restrictMarksSet.isOpenMap_subtypeVal _
      (markedThickenedModuli.continuous_restrictMarks.isOpen_preimage U hU)
  have hdT : (⟨d, hd'⟩ : markedThickenedModuli.restrictMarksSet e') ∈ Subtype.val ⁻¹'
      (Subtype.val '' (markedThickenedModuli.restrictMarks ⁻¹' U :
        Set (markedThickenedModuli.restrictMarksSet (σ := σ) (p := p) (q := q) (β := β) (h := h)
          (𝔰 := 𝔰) (A := A) e))) :=
    ⟨⟨d, hd⟩, by rwa [mem_preimage, hdc], rfl⟩
  have h := markedThickenedModuli.isOpenMap_restrictMarks.image_mem_nhds
    ((hT.preimage continuous_subtypeVal).mem_nhds hdT)
  rw [hdc'] at h
  refine mem_of_superset h ?_
  rintro _ ⟨d', ⟨d'', hd''U, hd''⟩, rfl⟩
  refine ⟨_, hd''U, ?_⟩
  rw [forgetMarks_restrictMarks, forgetMarks_restrictMarks, hd'']

/-- **The thickened space has a countable base**, for compact Hausdorff `M`. Forgetting the marks,
on the disjoint union over `r'` of the spaces of classes of marked thickened trajectories, is
continuous (`thickenedModuli.continuous_forgetMarks`), open (`isOpenMap_forgetMarks`) and onto
(`exists_forgetMarks_eq`), and this disjoint union has a countable base
(`markedThickenedModuli.instSecondCountableTopology`).

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
the topology has a countable base, for the thickened spaces. -/
instance secondCountableTopology : SecondCountableTopology (thickenedModuli σ p q β h 𝔰 A) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (π := fun c : Σ r', markedThickenedModuli σ p q β h 𝔰 A r' ↦ forgetMarks c.1 c.2)
    ⟨fun c ↦ by obtain ⟨r', d, h⟩ := exists_forgetMarks_eq c; exact ⟨⟨r', d⟩, h⟩,
      continuous_sigma fun r' ↦ continuous_forgetMarks r',
      isOpenMap_sigma.2 fun r' ↦ isOpenMap_forgetMarks r'⟩

/-- **The sequential criterion for convergence in a thickened space**, for compact Hausdorff `M`.
Let `c` be a class of marked thickened trajectories with `r'` extra marks. A sequence `x ν` of
classes of thickened trajectories tends to `forgetMarks r' c` exactly when there are classes
`d ν` of marked thickened trajectories with `r'` extra marks, with `forgetMarks r' (d ν) = x ν`
for large `ν`, that tend to `c`. The labels `pos` of such `d ν` are eventually those of `c`
(`exists_marks_of_tendsto_nhds`).

Milestone: *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`), the clause that
characterizes the convergent sequences, for the thickened spaces. -/
theorem tendsto_nhds_iff_exists_marks {r' : ℕ} {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {x : ℕ → thickenedModuli σ p q β h 𝔰 A} :
    Tendsto x atTop (𝓝 (forgetMarks r' c)) ↔ ∃ d : ℕ → markedThickenedModuli σ p q β h 𝔰 A r',
      (∀ᶠ ν in atTop, forgetMarks r' (d ν) = x ν) ∧ Tendsto d atTop (𝓝 c) :=
  (isOpenMap_forgetMarks r').tendsto_nhds_iff_exists_lift (continuous_forgetMarks r').continuousAt

/-- **Lifts of a convergent sequence keep the labels of the limit**, for compact Hausdorff `M`. If
a sequence `x ν` of classes of thickened trajectories tends to `forgetMarks r' c`, there are
classes `d ν` of marked thickened trajectories with `r'` extra marks that tend to `c`, with
`forgetMarks r' (d ν) = x ν` and with the labels `pos` of `c`, the first component of
`markedThickenedModuli.graph`, for large `ν`: these labels are locally constant
(`markedThickenedModuli.isLocallyConstant_graph_fst`). -/
theorem exists_marks_of_tendsto_nhds {r' : ℕ} {c : markedThickenedModuli σ p q β h 𝔰 A r'}
    {x : ℕ → thickenedModuli σ p q β h 𝔰 A} (hx : Tendsto x atTop (𝓝 (forgetMarks r' c))) :
    ∃ d : ℕ → markedThickenedModuli σ p q β h 𝔰 A r',
      (∀ᶠ ν in atTop, forgetMarks r' (d ν) = x ν ∧
        (markedThickenedModuli.graph (d ν)).1 = (markedThickenedModuli.graph c).1) ∧
      Tendsto d atTop (𝓝 c) := by
  obtain ⟨d, hdx, hd⟩ := tendsto_nhds_iff_exists_marks.1 hx
  have hpos := hd.eventually (markedThickenedModuli.isLocallyConstant_graph_fst.eventually_eq c)
  exact ⟨d, hdx.and hpos, hd⟩

end thickenedModuli

end SymplecticGeometry.Floer

end

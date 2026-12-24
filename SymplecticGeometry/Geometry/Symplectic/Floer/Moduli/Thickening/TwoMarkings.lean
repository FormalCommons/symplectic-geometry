/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.RestrictMarks
import Mathlib.Topology.Sequences
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness

/-!
# Two markings of one sequence of marked thickened trajectories

Two classes of marked thickened trajectories with the same image in `thickenedModuli`, one with
`r'` and one with `s` extra marks, both come from one class with `k` extra marks by keeping some
of its marks, along embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover
`Fin k` (`SymplecticGeometry.Floer.markedThickenedModuli.exists_restrictMarks_eq_and_eq`). For two
sequences `c ν` and `c' ν` of such classes, the covering condition bounds `k` by `r' + s`, so only
finitely many triples `(k, e, e')` occur, and one of them occurs for infinitely many `ν`. Along
those `ν`, the merged classes have one `k`, `e` and `e'`
(`markedThickenedModuli.exists_strictMono_restrictMarks_eq_and_eq`).

If moreover the classes kept along `e` and along `e'` converge for the Gromov topology, to `c₁`
and `c₂`, then the points of the marked domains of the merged classes have a convergent
subsequence in the compact metrizable space of stable curves, whose limit is the point of a
stable tree `C`. Forgetting marks is continuous there and agrees with keeping marks on classes
(`markedThickenedModuli.markedDomain_restrictMarks`), and the space is Hausdorff, so `C` with the
marks outside the range of `markLabelEmbedding e` forgotten has the point of the marked domain of
`c₁` (`markedThickenedModuli.toModuli_forget_eq_markedDomain`), and is isomorphic to the marked
domain of each of its representatives (`markedThickenedModuli.nonempty_iso_forget_markedDomain`);
likewise for `e'` and `c₂` (`markedThickenedModuli.exists_strictMono_tendsto_markedDomain`).

These statements and proofs are those of
`Floer.markedModuli.exists_strictMono_restrictMarks_eq_and_eq`,
`Floer.markedModuli.forget_eq_markedDomain`, `Floer.markedModuli.toModuli_forget_eq_markedDomain`,
`Floer.markedModuli.nonempty_iso_forget_markedDomain` and
`Floer.markedModuli.exists_strictMono_tendsto_markedDomain` in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.TwoMarkings`, for classes of marked
thickened trajectories in place of classes of marked trajectories.

## Main results

* `SymplecticGeometry.Floer.markedThickenedModuli.exists_strictMono_restrictMarks_eq_and_eq`: two
  sequences of classes with the same images in `thickenedModuli` merge, along a subsequence, into
  one sequence of classes with fixed embeddings of the kept marks.
* `SymplecticGeometry.Floer.markedThickenedModuli.forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedThickenedModuli.toModuli_forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedThickenedModuli.nonempty_iso_forget_markedDomain`: a limit of
  the marked domains, with the marks outside the range of `markLabelEmbedding e` forgotten, is
  the marked domain of the limit of the classes with the marks along `e` kept.
* `SymplecticGeometry.Floer.markedThickenedModuli.exists_strictMono_tendsto_markedDomain`: the
  common limit curve of two marked limits, along a subsequence.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  idea of its proof of putting the added marks of two markings of one domain together, here for
  a sequence of domains, after passing to a subsequence along which the embeddings are fixed.
-/

public section

open AlgebraicTopology CategoryTheory Filter HomotopyGroup TauCeti Topology

namespace SymplecticGeometry.Floer

open StableCurve SemiSSet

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

namespace markedThickenedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' s : ℕ}

/-- **Two markings of one sequence of thickened trajectories merge along a subsequence.** Let
`c ν` and `c' ν` be classes of marked thickened trajectories with `r'` and `s` extra marks and
the same image in `thickenedModuli` for every `ν`. There are a strictly monotone `φ : ℕ → ℕ`, a
number `k ≤ r' + s`, embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover
`Fin k`, and classes `d ν` with `k` extra marks, such that keeping the marks of `d ν` along `e`
gives `c (φ ν)` and keeping them along `e'` gives `c' (φ ν)`, for every `ν`. -/
theorem exists_strictMono_restrictMarks_eq_and_eq (c : ℕ → markedThickenedModuli σ p q β h 𝔰 A r')
    (c' : ℕ → markedThickenedModuli σ p q β h 𝔰 A s)
    (hcc' : ∀ ν, thickenedModuli.forgetMarks r' (c ν) = thickenedModuli.forgetMarks s (c' ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r' ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : ℕ → markedThickenedModuli σ p q β h 𝔰 A k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
      (hd' : ∀ ν, d ν ∈ restrictMarksSet e'),
      StrictMono φ ∧ k ≤ r' + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, restrictMarks ⟨d ν, hd ν⟩ = c (φ ν) ∧ restrictMarks ⟨d ν, hd' ν⟩ = c' (φ ν) := by
  -- The triples: a number `k ≤ r' + s` and two embeddings into `Fin k`.
  let T := Σ k : Fin (r' + s + 1), (Fin r' ↪ Fin k) × (Fin s ↪ Fin k)
  -- The triple `t` merges `c ν` and `c' ν`.
  let P : ℕ → T → Prop := fun ν t ↦ ∃ (d : markedThickenedModuli σ p q β h 𝔰 A t.1)
    (hd : d ∈ restrictMarksSet t.2.1) (hd' : d ∈ restrictMarksSet t.2.2),
    restrictMarks ⟨d, hd⟩ = c ν ∧ restrictMarks ⟨d, hd'⟩ = c' ν
  have hP : ∀ ν, ∃ t : T, P ν t ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', d, hd, hd', hdc, hdc', he⟩ := exists_restrictMarks_eq_and_eq _ _ (hcc' ν)
    have hk : k ≤ r' + s := by
      have hsurj : Function.Surjective (Sum.elim e e') := fun u ↦ by
        rcases he u with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr j, hj⟩]
      simpa using Fintype.card_le_of_surjective _ hsurj
    exact ⟨⟨⟨k, by omega⟩, e, e'⟩, ⟨d, hd, hd', hdc, hdc'⟩, he⟩
  choose F hF hFcov using hP
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  have hPt : ∀ ν, P (φ ν) t := fun ν ↦ hφt ν ▸ hF (φ ν)
  choose d hd hd' hdc hdc' using hPt
  refine ⟨φ, t.1, t.2.1, t.2.2, d, hd, hd', hφ, Nat.lt_succ_iff.1 t.1.isLt,
    hφt 0 ▸ hFcov (φ 0), fun ν ↦ ⟨hdc ν, hdc' ν⟩⟩

variable {m k : ℕ} {e : Fin m ↪ Fin k}

/-- **The forgotten limit of the marked domains.** Let `d i` be classes of marked thickened
trajectories with `k` extra marks in `restrictMarksSet e`, whose marked domains tend to a point
`w` of the space of stable curves, and such that keeping their marks along `e` gives classes that
tend to `c` for the Gromov topology. Then forgetting the marks of `w` outside the range of
`markLabelEmbedding e` gives the point of the marked domain of `c`. -/
theorem forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {w : Moduli (Fin 2 ⊕ Fin k)} (hdw : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 w))
    {c : markedThickenedModuli σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    StableCurve.forget (markLabelEmbedding e) c.three_le_card w = markedDomain c := by
  refine tendsto_nhds_unique ?_ ((continuous_markedDomain.tendsto c).comp hdc)
  refine (((continuous_forget _ c.three_le_card).tendsto _).comp hdw).congr fun i ↦ ?_
  exact (markedDomain_restrictMarks ⟨d i, hd i⟩).symm

/-- **The forgotten limit of the marked domains, for a tree.** Under the hypotheses of
`forget_eq_markedDomain`, with the limit `w` the point of a stable tree `C`: the tree `C`, with
the marks outside the range of `markLabelEmbedding e` forgotten and the unstable components
contracted, has the point of the marked domain of `c`. -/
theorem toModuli_forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {c : markedThickenedModuli σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c.three_le_card) =
      markedDomain c := by
  rw [← C.toModuli_forget _ hC c.three_le_card, forget_eq_markedDomain hd hdC hdc]

/-- **The forgotten limit is isomorphic to the marked domain of the limit.** Under the
hypotheses of `toModuli_forget_eq_markedDomain`, for the class `mk x` of a marked thickened
trajectory `x`, the tree `C` with the marks outside the range of `markLabelEmbedding e` forgotten
is isomorphic to the marked domain of `x`. -/
theorem nonempty_iso_forget_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 (mk x))) :
    Nonempty ((C.forget (markLabelEmbedding e)).Iso x.toMarkedPreTrajectory.markedDomain) := by
  rw [TreeCurve.nonempty_iso_iff_toModuli_eq
    (C.isStable_forget _ x.toMarkedPreTrajectory.three_le_card) x.isStable_markedDomain,
    toModuli_forget_eq_markedDomain hd hC hdC hdc, markedDomain_mk]

/-- **The common limit curve of two marked limits.** Let `d ν` be classes of marked thickened
trajectories with `k` extra marks in `restrictMarksSet e` and `restrictMarksSet e'`, for
`e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k`, such that keeping their marks along `e` gives
classes that tend to `c₁` and keeping them along `e'` gives classes that tend to `c₂`. Then along
a strictly monotone `ψ` the marked domains of the `d (ψ ν)` tend to the point of a stable tree
`C`, and `C` with the marks outside the range of `markLabelEmbedding e` (resp.
`markLabelEmbedding e'`) forgotten has the point of the marked domain of `c₁` (resp. `c₂`). -/
theorem exists_strictMono_tendsto_markedDomain {e : Fin r' ↪ Fin k} {e' : Fin s ↪ Fin k}
    (d : ℕ → markedThickenedModuli σ p q β h 𝔰 A k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
    (hd' : ∀ ν, d ν ∈ restrictMarksSet e') {c₁ : markedThickenedModuli σ p q β h 𝔰 A r'}
    {c₂ : markedThickenedModuli σ p q β h 𝔰 A s}
    (h₁ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd' ν⟩) atTop (𝓝 c₂)) :
    ∃ (ψ : ℕ → ℕ) (C : TreeCurve (Fin 2 ⊕ Fin k)) (hC : C.IsStable), StrictMono ψ ∧
      Tendsto (fun ν ↦ markedDomain (d (ψ ν))) atTop (𝓝 (C.toModuli hC)) ∧
      (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c₁.three_le_card) =
        markedDomain c₁ ∧
      (C.forget (markLabelEmbedding e')).toModuli (C.isStable_forget _ c₂.three_le_card) =
        markedDomain c₂ := by
  -- The space of stable curves is compact and metrizable, so the marked domains have a
  -- convergent subsequence, and its limit is the point of a stable tree.
  obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq fun ν ↦ markedDomain (d ν)
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  exact ⟨ψ, C, hC, hψ, hw,
    toModuli_forget_eq_markedDomain (fun ν ↦ hd (ψ ν)) hC hw (h₁.comp hψ.tendsto_atTop),
    toModuli_forget_eq_markedDomain (fun ν ↦ hd' (ψ ν)) hC hw (h₂.comp hψ.tendsto_atTop)⟩

end markedThickenedModuli

end SymplecticGeometry.Floer

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Hausdorff
import Mathlib.Topology.Sequences
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GraphLimit
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness

/-!
# Two markings of one sequence of Floer trajectories

Two classes of marked trajectories with the same trajectory, one with `r` and one with `s` extra
marks, are both obtained from a single class with `k` extra marks by keeping some of its marks,
along embeddings `e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`
(`SymplecticGeometry.Floer.markedModuli.exists_restrictMarks_eq_and_eq`). This file does the same
for two sequences `c ν` and `c' ν` of such classes with the same trajectories: along a subsequence,
the merged classes can be chosen with one `k`, `e` and `e'` for every `ν`. The covering condition
bounds `k` by `r + s`, so there are finitely many such patterns, and one of them occurs for
infinitely many `ν`.

If moreover the classes obtained from the merged ones by keeping the marks along `e` and along
`e'` converge for the Gromov topology, to `c₁` and `c₂`, then along a further subsequence the
points of the marked domains of the merged classes converge in the space of stable curves, which
is compact and metrizable, to the point of a stable tree `C`. Forgetting marks is continuous on
that space and agrees with keeping marks on the classes (`markedModuli.markedDomain_restrictMarks`),
and the space is Hausdorff. So `C`, with the marks outside the range of `markLabelEmbedding e`
forgotten and the unstable components contracted, has the point of the marked domain of `c₁`,
and is isomorphic to the marked domain of each representative of `c₁`; likewise for `e'` and
`c₂`. The contractions `C.contraction (markLabelEmbedding e)` and
`C.contraction (markLabelEmbedding e')`, followed by these isomorphisms, map `C` onto the two
limits.

The limits of `w` read through these maps follow from those for one convergent sequence
(`MarkedTrajectory.tendsto_map_of_tendsto_toCurve`,
`MarkedTrajectory.mem_range_punctureLoop_of_mapClusterPt`). Keeping marks does not change the
trajectory, so `w` of a marked trajectory is `w` of the one with fewer marks. On the universal
curve, forgetting marks is continuous, sends `toCurve` to `toCurve` of the marked trajectory with
fewer marks (`MarkedTrajectory.forget_toCurve`), and on the fibre over `C` is the contraction
read through `fiberHomeomorph` (`StableCurve.TreeCurve.forget_fiberHomeomorph`); an isomorphism
of trees does not move the points of the fibre
(`StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph`). So if points `zs ν` of the
domains of the merged trajectories have images on the universal curve that tend to the point of
`z` in the fibre over `C`, their images for the trajectories with fewer marks tend to the point of
the image of `z` in the domain of the limit. Off the punctures `w (zs ν)` then tends to `w` there,
and at a puncture its cluster points lie on the loop over it.

## Main results

* `SymplecticGeometry.Floer.markedModuli.exists_strictMono_restrictMarks_eq_and_eq`: two
  sequences of classes of marked trajectories with the same trajectories merge, along a
  subsequence, into one sequence of classes with a fixed pattern of kept marks.
* `SymplecticGeometry.Floer.markedModuli.forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedModuli.toModuli_forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedModuli.nonempty_iso_forget_markedDomain`: a limit of the marked
  domains, with the marks outside the range of `markLabelEmbedding e` forgotten, is the marked
  domain of the limit of the classes with only the marks along `e` kept.
* `SymplecticGeometry.Floer.markedModuli.exists_strictMono_tendsto_markedDomain`: the common limit
  curve of two marked limits, along a subsequence.
* `SymplecticGeometry.Floer.MarkedTrajectory.tendsto_toCurve_restrictMarks`: points of the
  universal curve that tend to a point of the fibre over `C` give, with fewer marks, points that
  tend to its image under the contraction and the isomorphism.
* `SymplecticGeometry.Floer.MarkedTrajectory.tendsto_map_of_tendsto_toCurve_contraction`,
  `SymplecticGeometry.Floer.MarkedTrajectory.mem_range_punctureLoop_of_mapClusterPt_contraction`:
  the limit rules for `w` through the contraction, off the punctures and at a puncture.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  idea of its proof of putting the added marks of two markings of one domain together, here for
  a sequence of domains, after passing to a subsequence along which the pattern is fixed.
-/

public section

open Filter TauCeti Topology

namespace SymplecticGeometry

open StableCurve

namespace Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r s : ℕ}

/-- **Two markings of one sequence of trajectories merge along a subsequence.** Let `c ν` and
`c' ν` be classes of marked trajectories with `r` and `s` extra marks and the same trajectory for
every `ν`. There are a strictly monotone `φ : ℕ → ℕ`, a number `k ≤ r + s`, embeddings
`e : Fin r ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover `Fin k`, and classes `d ν` with
`k` extra marks, such that keeping the marks of `d ν` along `e` gives `c (φ ν)` and keeping them
along `e'` gives `c' (φ ν)`, for every `ν`. -/
theorem exists_strictMono_restrictMarks_eq_and_eq (c : ℕ → markedModuli σ p q r)
    (c' : ℕ → markedModuli σ p q s) (h : ∀ ν, forgetMarks r (c ν) = forgetMarks s (c' ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : ℕ → markedModuli σ p q k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
      (hd' : ∀ ν, d ν ∈ restrictMarksSet e'),
      StrictMono φ ∧ k ≤ r + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, restrictMarks ⟨d ν, hd ν⟩ = c (φ ν) ∧ restrictMarks ⟨d ν, hd' ν⟩ = c' (φ ν) := by
  -- The patterns: a number `k ≤ r + s` and two embeddings into `Fin k`.
  let T := Σ k : Fin (r + s + 1), (Fin r ↪ Fin k) × (Fin s ↪ Fin k)
  -- The pattern `t` merges `c ν` and `c' ν`.
  let P : ℕ → T → Prop := fun ν t ↦ ∃ (d : markedModuli σ p q t.1)
    (hd : d ∈ restrictMarksSet t.2.1) (hd' : d ∈ restrictMarksSet t.2.2),
    restrictMarks ⟨d, hd⟩ = c ν ∧ restrictMarks ⟨d, hd'⟩ = c' ν
  have hP : ∀ ν, ∃ t : T, P ν t ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', d, hd, hd', hdc, hdc', he⟩ := exists_restrictMarks_eq_and_eq _ _ (h ν)
    have hk : k ≤ r + s := by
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

variable [CompactSpace M] [T2Space M]

/-- **The forgotten limit of the marked domains.** Let `d i` be classes with `k` extra marks
whose kept marks along `e` are stable, whose marked domains tend to a point `w` of the space of
stable curves, and such that keeping their marks along `e` gives classes that tend to `c` for the
Gromov topology. Then forgetting the marks of `w` outside the range of `markLabelEmbedding e`
gives the point of the marked domain of `c`. -/
theorem forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ p q k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {w : Moduli (Fin 2 ⊕ Fin k)} (hdw : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 w))
    {c : markedModuli σ p q m} (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    StableCurve.forget (markLabelEmbedding e) c.three_le_card w = markedDomain c := by
  refine tendsto_nhds_unique ?_ ((continuous_markedDomain.tendsto c).comp hc)
  refine (((continuous_forget _ c.three_le_card).tendsto _).comp hdw).congr fun i ↦ ?_
  exact (markedDomain_restrictMarks c.three_le_card ⟨d i, hd i⟩).symm

/-- **The forgotten limit of the marked domains, for a tree.** Under the hypotheses of
`forget_eq_markedDomain`, with the limit `w` the point of a stable tree `C`: the tree `C`, with
the marks outside the range of `markLabelEmbedding e` forgotten and the unstable components
contracted, has the point of the marked domain of `c`. -/
theorem toModuli_forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ p q k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {c : markedModuli σ p q m} (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c.three_le_card) =
      markedDomain c := by
  rw [← C.toModuli_forget _ hC c.three_le_card, forget_eq_markedDomain hd hdC hc]

/-- **The forgotten limit is isomorphic to the marked domain of the limit.** Under the
hypotheses of `toModuli_forget_eq_markedDomain`, for the class `mk x` of a marked trajectory `x`,
the tree `C` with the marks outside the range of `markLabelEmbedding e` forgotten is isomorphic to
the marked domain of `x`. Composed with the contraction `C.contraction (markLabelEmbedding e)`,
such an isomorphism maps the glued curve of `C` onto that of the marked domain of `x`. -/
theorem nonempty_iso_forget_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedModuli σ p q k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {x : MarkedTrajectory σ p q m}
    (hc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 (mk x))) :
    Nonempty ((C.forget (markLabelEmbedding e)).Iso x.markedDomain) := by
  rw [TreeCurve.nonempty_iso_iff_toModuli_eq (C.isStable_forget _ (mk x).three_le_card)
    x.isStable_markedDomain,
    toModuli_forget_eq_markedDomain hd hC hdC hc, markedDomain_mk]

/-- **The common limit curve of two marked limits.** Let `d ν` be classes with `k` extra marks
whose kept marks along `e : Fin r ↪ Fin k` and along `e' : Fin s ↪ Fin k` are stable, such that
keeping their marks along `e` gives classes that tend to `c₁` and keeping them along `e'` gives
classes that tend to `c₂`. Then along a strictly monotone `ψ` the marked domains of the
`d (ψ ν)` tend to the point of a stable tree `C`, and `C` with the marks outside the range of
`markLabelEmbedding e` (resp. `markLabelEmbedding e'`) forgotten has the point of the marked
domain of `c₁` (resp. `c₂`). -/
theorem exists_strictMono_tendsto_markedDomain {e : Fin r ↪ Fin k} {e' : Fin s ↪ Fin k}
    (d : ℕ → markedModuli σ p q k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
    (hd' : ∀ ν, d ν ∈ restrictMarksSet e') {c₁ : markedModuli σ p q r}
    {c₂ : markedModuli σ p q s} (h₁ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁))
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

end markedModuli

namespace MarkedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {m k : ℕ} {e : Fin m ↪ Fin k}
  {ι : Type*} {l : Filter ι} {ys : ι → MarkedTrajectory σ p q k}
  (hys : ∀ i, ((ys i).markedDomain.reindex (markLabelEmbedding e)).IsStable)
  {C : TreeCurve (Fin 2 ⊕ Fin k)} {hC : C.IsStable} {x : MarkedTrajectory σ p q m}
  (f : (C.forget (markLabelEmbedding e)).Iso x.markedDomain) {z : NodalGluing.GluedCurve C.data}

/-- **Points of the universal curve through the contraction.** Let `ys i` be marked trajectories
with `k` extra marks whose kept marks along `e` are stable, let `C` be a stable tree, and let `f`
be an isomorphism from `C` with the marks outside the range of `markLabelEmbedding e` forgotten
to the marked domain of `x`. If the points `zs i` of the domains of `ys i` have images on the
universal curve that tend to the point of `z` in the fibre over `C`, then their images for the
marked trajectories with only the marks along `e` kept tend to `x.toCurve` at the image of `z`
under the contraction `C.contraction (markLabelEmbedding e)` followed by `f`. -/
theorem tendsto_toCurve_restrictMarks {zs : ∀ i, NodalGluing.GluedCurve (ys i).domain.data}
    (hz : Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z))) :
    Tendsto (fun i ↦ ((ys i).restrictMarks e (hys i)).toCurve (zs i)) l
      (𝓝 (x.toCurve (f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z)))) := by
  have h' : 3 ≤ Fintype.card (Option (Fin 2 ⊕ Fin m)) := by
    rw [Fintype.card_option]
    exact x.three_le_card.trans (Nat.le_succ _)
  have h := ((continuous_forget (markLabelEmbedding e).optionMap h').tendsto _).comp hz
  rw [TreeCurve.forget_fiberHomeomorph _ hC x.three_le_card h'] at h
  rw [toCurve_def, TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph f
    (C.isStable_forget _ x.three_le_card)]
  exact h.congr fun i ↦ forget_toCurve (hys i) h' (zs i)

variable [CompactSpace M] [T2Space M]

/-- **The limit rule off the punctures, through the contraction.** Let `ys i` be marked
trajectories with `k` extra marks whose kept marks along `e` are stable, and such that the classes
of the marked trajectories with only these marks kept tend to the class of `x`. Let `f` be an
isomorphism from a stable tree `C`, with the marks outside the range of `markLabelEmbedding e`
forgotten, to the marked domain of `x`, and let the points `zs i` of the punctured domains of
`ys i` have images on the universal curve that tend to the point of `z` in the fibre over `C`. If
`C.contraction (markLabelEmbedding e)` followed by `f` sends `z` to a point `z'` of the punctured
domain of `x`, then `w` of `ys i` at `zs i` tends to `w` of `x` at `z'`. -/
theorem tendsto_map_of_tendsto_toCurve_contraction
    (hx : Tendsto (fun i ↦ markedModuli.mk ((ys i).restrictMarks e (hys i))) l
      (𝓝 (markedModuli.mk x)))
    {zs : ∀ i, (ys i).domain.punctured}
    (hz : Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z)))
    {z' : x.domain.punctured}
    (hz' : (z' : NodalGluing.GluedCurve x.domain.data) =
      f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z)) :
    Tendsto (fun i ↦ (ys i).map (zs i)) l (𝓝 (x.map z')) :=
  tendsto_map_of_tendsto_toCurve hx
    (.of_forall fun i ↦ (mem_graph_iff _).2 (.inl ⟨zs i, rfl, rfl⟩))
    (hz' ▸ tendsto_toCurve_restrictMarks hys f hz)

/-- **The limit rule at a puncture, through the contraction.** Under the hypotheses of
`tendsto_map_of_tendsto_toCurve_contraction`, if `C.contraction (markLabelEmbedding e)` followed
by `f` sends `z` to the puncture `j` of `x`, then every cluster point of `w` of `ys i` at `zs i`
lies on the loop `Trajectory.punctureLoop j` of `x`. -/
theorem mem_range_punctureLoop_of_mapClusterPt_contraction
    (hx : Tendsto (fun i ↦ markedModuli.mk ((ys i).restrictMarks e (hys i))) l
      (𝓝 (markedModuli.mk x)))
    {zs : ∀ i, (ys i).domain.punctured}
    (hz : Tendsto (fun i ↦ (ys i).toCurve (zs i)) l (𝓝 (TreeCurve.fiberHomeomorph hC z)))
    {j : Fin (x.domain.length + 2)}
    (hj : x.domain.puncture j =
      f.toIso.gluedCurveHomeomorph (C.contraction (markLabelEmbedding e) z))
    {y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)}
    (hy : MapClusterPt y₀ l fun i ↦ (ys i).map (zs i)) :
    y₀ ∈ Set.range (x.punctureLoop j) :=
  mem_range_punctureLoop_of_mapClusterPt hx
    (.of_forall fun i ↦ (mem_graph_iff _).2 (.inl ⟨zs i, rfl, rfl⟩))
    (hj ▸ tendsto_toCurve_restrictMarks hys f hz) hy

end MarkedTrajectory

end Floer

end SymplecticGeometry

end

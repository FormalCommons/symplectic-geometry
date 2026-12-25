/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMaximum
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMinimum
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension

/-!
# The gluing through several boxes: the chains of the ends of a broken trajectory

The chart of the induction over the boxes of `SymplecticGeometry.BoxChainData`
(`SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`) parametrizes chains near
a broken trajectory by a corner cube. This file cuts it down to the chains whose ends are those
of the trajectory: at an end with a box, the box parameter of that box vanishes, so that the
chain is broken at the end; at the last box, the unstable reading of the last exit point lies in
a given compact set, which is `{0}` at an end with a box.

## Main definitions

* `SymplecticGeometry.BoxChainData.brokenEndChains`: the chains of the closure of a set `G`
  with box parameters in `[0, a]`, the first box parameter `0` if the first box sits at the
  start, the last box parameter `0` if the last box sits at the end, and the unstable reading
  of the last exit point in a set `K`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`: a map from a cube to the chains of
  the ends `BoxChainData.brokenEndChains` that is a chart with zeros put at the ends of its box
  parameters, whose chains start in the unstable set of `xs` and end in the stable set of `ye`
  where they are not broken, with the bounds on the cube that the chart of the induction needs.
  `SymplecticGeometry.BoxChainData.IsPadEndsChart.mem_cube` places the points of the cube at
  which the chart `P` takes its values.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup`: the hypotheses on the boxes, the
  trajectory and its ends under which
  `SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` builds the chart of the
  chains of the ends; the theorems built on it take them in this form.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingChart.brokenEndChains_eq_image`: for a chart `P` of
  `G` with exit graphs (`SymplecticGeometry.BoxChainData.IsGluingChart`), this set is the image
  under `P` of the face of the cube given by the same conditions on the parameters, when `a` is
  at most the size of the cube and `e ^ (-T₀)`, and `K` lies in the closed ball of radius `r n`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.`
  `exists_isCompact_forall_snd_last_mem_stableSet_and_eq_zero`: the set `K` of last free
  coordinates, `{0}` at an end with a box and a slice transverse to the flow at a minimum, small
  enough that the chains leave the last box in the stable set of the minimum and that two of
  them whose last exit points lie on one orbit have the same last exit point.
* `SymplecticGeometry.BoxChainData.stableSetOnFactor_and_unstableSetOnFactor`: every box reads
  the stable and the unstable set of its critical point on their factors in its box, from the
  readings of these sets in its chart on balls that contain the box, and, for the stable set of
  box `0` and, at an end with a box, the unstable set of the last box, from the factors directly.
* `SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains`: for a trajectory broken
  at `k` critical points, with a box at each of its critical points but a start that is a
  maximum and an end that is a minimum, a homeomorphism from `[0, a] ^ k × S × K` onto the
  chains of its ends, which is the chart `P` of the induction
  (`SymplecticGeometry.BoxChainData.IsGluingTower`, which it returns) with a `0` put in the box
  parameters at each end with a box; at the corner `0` and the parameter of the stable
  vector `y₀` of the base set, it takes the chain broken along the trajectory. At a maximum,
  the base set is a compact neighbourhood of a stable vector in a slice through it, from
  `SymplecticGeometry.BoxChainData.exists_isCompact_forall_read_mem_unstableSet`, and the chains
  start in the unstable set of the maximum
  (`SymplecticGeometry.BoxChainData.IsGluingTower.fst_mem_unstableSet`); at a minimum, `K` is a
  compact slice through an exit vector on the last orbit, from
  `SymplecticGeometry.BoxChainData.IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet`,
  and the chains leave the last box in the stable set of the minimum. When the slices at both
  ends are complements of the lines of the field, the partner of a value of the homeomorphism is
  unique for any moves of its points along their orbits. The homeomorphism is
  `SymplecticGeometry.BoxChainData.IsParamChart.exists_homeomorph_padEnds` on the chart of
  `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)

/-- **The chains of the ends of a broken trajectory.** For a set `G` of chains through the first
`n + 1` boxes, booleans `bs` and `be` saying whether the first and the last box sit at the start
and at the end of the trajectory, `a : ℝ` and a set `K` of unstable vectors of box `n`, the
chains of the closure of `G` with box parameters in `[0, a]`, first box parameter `0` if `bs`,
last box parameter `0` if `be`, and last exit point with unstable reading in `K` in box `n`. -/
def brokenEndChains {n : ℕ} (G : Set (Chains M (n + 1))) (bs be : Bool) (a : ℝ)
    (K : Set (D.B n).unstable) : Set (Chains M (n + 1)) :=
  {c | c ∈ closure G ∧ c.2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧ (bs = true → c.2.1 0 = 0) ∧
    (be = true → c.2.1 (Fin.last n) = 0) ∧ (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈ K}

/-- Membership in `BoxChainData.brokenEndChains`, by definition. -/
@[simp]
theorem mem_brokenEndChains_iff {n : ℕ} {G : Set (Chains M (n + 1))} {bs be : Bool} {a : ℝ}
    {K : Set (D.B n).unstable} {c : Chains M (n + 1)} :
    c ∈ D.brokenEndChains G bs be a K ↔ c ∈ closure G ∧ c.2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧
      (bs = true → c.2.1 0 = 0) ∧ (be = true → c.2.1 (Fin.last n) = 0) ∧
      (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈ K :=
  Iff.rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- **A chart of the chains of the ends.** For a chart `P` through `n + 1` boxes with parameters
in a set `S`, a set `K` of exit vectors of the last box, booleans `bs`, `be` with
`n + 1 = bs.toNat + k + be.toNat`, and points `xs`, `ye`, a map `e` from the cube
`[0, a] ^ k × (S × K)` to the chains of the ends `D.brokenEndChains G bs be a K` has this property
when:
* `a ≤ a₀`;
* `K` lies in the closed ball of radius `D.r n`;
* every chain of `D.brokenEndChains G bs be a K` starts in the unstable set of `xs` if `bs` is
  false, and leaves the last box in the stable set of `ye` if `be` is false;
* `e` is the chart `P` with zeros put at the ends of its box parameters
  (`BoxChainData.IsPadEndsChart`).

`BoxChainData.exists_homeomorph_brokenEndChains` returns a homeomorphism with this property, for
`D` the data with the new fields `ρ₀`, `r` and `T` and `a₀` the size `b` of the cube of the
induction. -/
structure IsBrokenEndChainsChart {n : ℕ} {Y : Type*} {S : Set Y} {G : Set (Chains M (n + 1))}
    (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)) {bs be : Bool} {k : ℕ}
    (hk : n + 1 = bs.toNat + k + be.toNat) (a₀ : ℝ) {a : ℝ} {K : Set (D.B n).unstable}
    (xs ye : M)
    (e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      D.brokenEndChains G bs be a K) : Prop where
  le_size : a ≤ a₀
  subset_closedBall : K ⊆ closedBall 0 (D.r n)
  ends : ∀ c ∈ D.brokenEndChains G bs be a K,
    (bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs) ∧
    (be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
  isPadEndsChart : D.IsPadEndsChart Γ P hk e

variable {D} in
/-- **The points of the cube behind a chart of the chains of the ends.** Let `e` be a map from
`[0, a] ^ k × (S × K)` to the chains of the ends `D.brokenEndChains G bs be a K` that is a chart
`P` with zeros put at the ends of its box parameters (`BoxChainData.IsPadEndsChart`). For
`a ≤ a₀` and `K` in the closed ball of radius `R`, the point
`(Fin.padEnds _ q.1, q.2)` at which `P` takes the value `e q` lies in the cube
`[0, a₀] ^ (n + 1) × S × closedBall 0 R`. -/
theorem IsPadEndsChart.mem_cube {n : ℕ} {Y : Type*} {S : Set Y} {G : Set (Chains M (n + 1))}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a a₀ : ℝ} (ha : a ≤ a₀) {K : Set (D.B n).unstable}
    {R : ℝ} (hK : K ⊆ closedBall 0 R)
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → D.brokenEndChains G bs be a K}
    (he : D.IsPadEndsChart Γ P hk e) (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) :
    (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) ∈
      (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 R) := by
  obtain ⟨-, hpar, -, -⟩ := isPadEndsChart_def.1 he q
  have hτ' : ∀ i, Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i ∈ Icc 0 a := fun i ↦
    hpar ▸ ((mem_brokenEndChains_iff _).1 (e q).property).2.1 i (mem_univ i)
  exact ⟨fun i _ ↦ ⟨(hτ' i).1, (hτ' i).2.trans ha⟩, q.property.2.1, hK q.property.2.2⟩

variable {D} in
/-- **The chains of the ends are the image of a face of the cube.** Let `P` be a chart of the
set `G` of chains through the first `n + 1` boxes, by the cube
`[0, a] ^ (n + 1) × S × closedBall 0 (r n)`, with exit graphs of bound `T₀`
(`BoxChainData.IsGluingChart`). For `a' ≤ a` with `a' ≤ e ^ (-T₀)` and `K ⊆ closedBall 0 (r n)`,
the set `BoxChainData.brokenEndChains` of `G` is the image under `P` of the points `(τ, y, v)`
of the cube with `τ ∈ [0, a'] ^ (n + 1)`, `τ 0 = 0` if `bs`, `τ n = 0` if `be`, and `v ∈ K`. -/
theorem IsGluingChart.brokenEndChains_eq_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {a : ℝ} {S : Set Y} {G : Set (Chains M (n + 1))}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {A : Set X}
    {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
    {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
    {T₀ : ℝ} (hg : D.IsGluingChart Γ n a S G P A m μ γ h T₀) (bs be : Bool) {a' : ℝ}
    (ha : a' ≤ a) (haT : a' ≤ Real.exp (-T₀)) {K : Set (D.B n).unstable}
    (hK : K ⊆ closedBall 0 (D.r n)) :
    D.brokenEndChains G bs be a' K =
      P '' {q | q.1 ∈ univ.pi (fun _ ↦ Icc 0 a') ∧ (bs = true → q.1 0 = 0) ∧
        (be = true → q.1 (Fin.last n) = 0) ∧ q.2.1 ∈ S ∧ q.2.2 ∈ K} := by
  have hI : Icc (0 : ℝ) a' ⊆ Icc 0 a := Icc_subset_Icc_right ha
  -- On the cube, the last exit point of `P (τ, y, v)` has unstable reading `v`.
  have hread : ∀ τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B n).unstable) (D.r n),
        (D.B n).readUnstable ((P (τ, y, v)).2.2 (Fin.last n)).2 = v := fun τ hτ y hy v hv ↦
    hg.hasChainExitGraphs.readUnstable_snd_last_of_le_exp hg.mapsTo_addL
      (fun i _ ↦ hI (hτ i (mem_univ i))) (((hτ _ (mem_univ _)).2).trans haT) hy hv
  ext c
  constructor
  · rintro ⟨hc, hτ, hbs, hbe, hcK⟩
    rw [← hg.isParamChart.image_eq_closure] at hc
    obtain ⟨⟨τ, y, v⟩, ⟨hτa, hy, hv⟩, rfl⟩ := hc
    have hτc := hg.isParamChart.snd_fst_apply τ hτa y hy v hv
    rw [hτc] at hτ hbs hbe
    rw [hread τ hτ y hy v hv] at hcK
    exact ⟨(τ, y, v), ⟨hτ, hbs, hbe, hy, hcK⟩, rfl⟩
  · rintro ⟨⟨τ, y, v⟩, ⟨hτ, hbs, hbe, hy, hv⟩, rfl⟩
    have hq : (τ, y, v) ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r n)) :=
      ⟨fun i _ ↦ hI (hτ i (mem_univ i)), hy, hK hv⟩
    have hτc := hg.isParamChart.snd_fst_apply τ hq.1 y hy v (hK hv)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hg.isParamChart.apply_mem_closure hq
    · rwa [hτc]
    · rwa [hτc]
    · rwa [hτc]
    · rwa [hread τ hτ y hy v (hK hv)]

variable {D} in
/-- **The last free coordinates at the end of a broken trajectory, with the last exit fixed on its
orbit.** Let `P` be a chart of the induction through the first `n + 1` boxes over a base set
`S₀` (`BoxChainData.IsGluingTower`), with radii `r'` and transition times `T'`, whose last
box sits at a critical point `c (n + 1)`. Let the boolean `be` say whether the last box sits at
the end `ye` of the trajectory; if it does not, let `ye ≠ c (n + 1)` be a nondegenerate critical
point of index `0`, a minimum, and let the point `x n` lie in the unstable set of `c (n + 1)`,
with forward orbit tending to `ye`, inside a ball of radius `ρ > 0` on which box `n` reads that
unstable set in `ker P`.

Then there are a compact set `K` of unstable vectors of box `n` in the closed ball of radius
`r' n` and `δ ∈ (0, e ^ (-T₀)]` such that:
* `K = {0}` if `be`; otherwise `K` is the slice `ι (v - z₀) ∈ H` cut to a closed ball about
  `z₀` of positive radius (`ι` the identification `unstableEquivKer`), for a nonzero exit
  vector `z₀` with `‖z₀‖ < r' n` and `‖ι z₀‖ < ρ`, whose point lies on the orbit of `x n`, and
  a complement `H` in `ker P` of the line of the velocity of
  `ι (readUnstable (φ t (read (0, z₀))) - z₀)` at `t = 0`;
* if `be` is false, for box parameters in `[0, a]` with last one below `δ`, `y ∈ S'` and
  `v ∈ K`, the last exit point of `P (τ, y, v)` lies in the stable set of `ye`;
* if `be` is false, for two points `q`, `q'` of the cube of the chart with last box parameters
  below `δ` and last free coordinates in `K`, if the last exit point of `P q'` is that of `P q`
  moved by the negative gradient flow `φ` for a time `s`, then `s = 0`; the time `s` is not
  assumed small.

The last exit points of these chains lie near the point read from `(0, z₀)`, which is not
critical, and their unstable coordinates, which are their last free coordinates, lie on the
slice; `NegGradientBoxChart.exists_mem_nhds_forall_eq_zero_of_unstableEquivKer_mem` then makes
`s` vanish. -/
theorem IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet_and_eq_zero
    {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀' r' T' : ℕ → ℝ}
    {Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
    {n : ℕ} {a : ℝ} {Y : Type u} [TopologicalSpace Y] {S' : Set Y}
    {G : Set (Chains M (n + 1))} {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)}
    {X : Type u} [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X}
    {μ : Chains M (n + 1) → X} {γ : X → (D.B n).unstable → (D.B n).stable}
    {h : X → ℝ → (D.B n).unstable → (D.B n).stable} {T₀ : ℝ}
    (ht : D.IsGluingTower x S₀ w ρ₀' r' T' Γ' n a S' G P A m μ γ h T₀)
    (hcn : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (n + 1)) = 0) (hr : 0 < r' n) (be : Bool) {ye : M}
    {ρ : ℝ}
    (hye : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      x n ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ 0 < ρ ∧
      (∀ w ∈ closedBall (0 : E) ρ,
        (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
          (D.B n).P w = 0) ∧ D.c (n + 1) ≠ ye) :
    ∃ (K : Set (D.B n).unstable) (δ : ℝ), 0 < δ ∧ δ ≤ Real.exp (-T₀) ∧
    IsCompact K ∧ K ⊆ closedBall 0 (r' n) ∧ (be = true → K = {0}) ∧
    (be = false → ∃ (z₀ : (D.B n).unstable) (t ε : ℝ)
      (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (D.B n).read (0, z₀) = negGradientFlow g hf t (x n) ∧ ‖z₀‖ < r' n ∧
      ‖((D.B n).unstableEquivKer z₀ : E)‖ < ρ ∧ z₀ ≠ 0 ∧ 0 < ε ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, z₀))) - z₀)) 0) H ∧
      K = {v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ ε) ∧
    (be = false → ∀ τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a), τ (Fin.last n) < δ →
      ∀ y ∈ S', ∀ v ∈ K,
        ((P (τ, y, v)).2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) ∧
    (be = false →
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S' ×ˢ closedBall (0 : (D.B n).unstable) (r' n)),
      ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S' ×ˢ closedBall (0 : (D.B n).unstable) (r' n)),
        q.1 (Fin.last n) < δ → q'.1 (Fin.last n) < δ → q.2.2 ∈ K → q'.2.2 ∈ K → ∀ s : ℝ,
        ((P q').2.2 (Fin.last n)).2 = negGradientFlow g hf s ((P q).2.2 (Fin.last n)).2 →
        s = 0) := by
  cases be with
  | true =>
    exact ⟨{0}, min 1 (Real.exp (-T₀)), lt_min one_pos (Real.exp_pos _), min_le_right _ _,
      isCompact_singleton, singleton_subset_iff.2 (mem_closedBall_self hr.le), fun _ ↦ rfl,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  | false =>
    obtain ⟨hyend, hyei, hxn, hxn', hρn, hUn, hcye⟩ := hye rfl
    have hgc := ht.isGluingChart
    have hE := hgc.hasChainExitGraphs
    obtain ⟨z₀, t, hz₀, hzρ, hz₀x, hz₀t⟩ :=
      (D.B n).exists_unstableEquivKer_tendsto_negGradientFlow hρn hUn hxn hxn' hr
    rw [← NegGradientBoxChart.read_zero_left] at hz₀t hz₀x
    have hzU : (D.B n).read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) := by
      rw [hz₀x]
      exact (Flow.apply_mem_unstableSet_iff _ t).2 hxn
    -- `z₀ ≠ 0`: otherwise the critical point `c (n + 1)`, at rest, would tend to `ye ≠ c (n + 1)`.
    have hz₀0 : z₀ ≠ 0 := by
      rintro rfl
      rw [Prod.mk_zero_zero, NegGradientBoxChart.read_zero] at hz₀t
      exact hcye (eq_of_mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.2 hcn) (Flow.mem_stableSet.2 hz₀t))
    have hz : (D.B n).addL (0, z₀) ∈ (D.B n).q.target :=
      hgc.mapsTo_addL ⟨mem_closedBall_self ((norm_nonneg z₀).trans hz₀.le),
        mem_closedBall_zero_iff.2 hz₀.le⟩
    obtain ⟨H, hH⟩ := Submodule.exists_isCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
      ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, z₀))) - z₀)) 0)
    -- Near the point read from `(0, z₀)`, two points of one orbit on the slice are equal; the
    -- last exit points of the chains with last free coordinate near `z₀` lie there.
    obtain ⟨W, hW, hWeq⟩ :=
      (D.B n).exists_mem_nhds_forall_eq_zero_of_unstableEquivKer_mem hUn hz hzρ hz₀0 hzU hH
    obtain ⟨η, hη, δ₁, hδ₁, hlast⟩ := hE.exists_forall_snd_last_mem hgc.mapsTo_addL hz₀ hW
    -- The slice `ι (v - z₀) ∈ H`, cut to a ball about `z₀` of radius at most `η`.
    set H₁ : Submodule ℝ (D.B n).unstable :=
      H.comap ((D.B n).unstableEquivKer : (D.B n).unstable →L[ℝ] _).toLinearMap
    obtain ⟨εK, hεK, δK, hδK, -, -, hKr, hKs⟩ :=
      ht.exists_isCompact_forall_snd_last_mem_stableSet hyend hyei hz₀
        (Flow.mem_stableSet.2 hz₀t) H₁
    have hKK : {v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ (min εK η) ⊆
        {v | v - z₀ ∈ H₁} ∩ closedBall z₀ εK :=
      inter_subset_inter subset_rfl (closedBall_subset_closedBall (min_le_left _ _))
    have hδ : min δK (min δ₁ (Real.exp (-T₀))) ≤ Real.exp (-T₀) :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨{v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ (min εK η),
      min δK (min δ₁ (Real.exp (-T₀))), lt_min hδK (lt_min hδ₁ (Real.exp_pos _)), hδ,
      (isCompact_closedBall z₀ _).inter_left (H₁.isClosed_setOf_sub_mem z₀), hKK.trans hKr,
      fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨z₀, t, min εK η, H, hz₀x, hz₀, hzρ, hz₀0, lt_min hεK hη, hH,
        rfl⟩,
      fun _ τ hτ hτδ y hy v hv ↦ hKs τ hτ (hτδ.trans_le (min_le_left _ _)) y hy v (hKK hv),
      fun _ q hq q' hq' hqδ hq'δ hqK hq'K s hs ↦ ?_⟩
    -- The last exit points lie in `W`, with unstable coordinates their last free coordinates.
    have hmemW (p : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable)
        (hp : p ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S' ×ˢ closedBall (0 : (D.B n).unstable) (r' n)))
        (hpδ : p.1 (Fin.last n) < min δK (min δ₁ (Real.exp (-T₀))))
        (hpK : p.2.2 ∈ {v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ (min εK η)) :
        ((P p).2.2 (Fin.last n)).2 ∈ W ∧ (D.B n).unstableEquivKer
          ((D.B n).readUnstable ((P p).2.2 (Fin.last n)).2 - z₀) ∈ H := by
      refine ⟨hlast p.1 hp.1 (hpδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) p.2.1
        hp.2.1 p.2.2 ((mem_closedBall_iff_norm.1 hpK.2).trans (min_le_right _ _)), ?_⟩
      rw [hE.readUnstable_snd_last_of_le_exp hgc.mapsTo_addL hp.1 (hpδ.le.trans hδ) hp.2.1
        hp.2.2]
      exact hpK.1
    obtain ⟨hqW, hqH⟩ := hmemW q hq hqδ hqK
    obtain ⟨hq'W, hq'H⟩ := hmemW q' hq' hq'δ hq'K
    rw [hs] at hq'W hq'H
    exact hWeq _ hqW s hq'W hqH hq'H

/-- **The base set of the chains of the ends.** This is the base set of
`BoxChainData.exists_homeomorph_brokenEndChains`: `{y₀}` if the first box sits at the start, and
at a maximum `xs`, a compact neighbourhood `S₀` of `y₀` in the slice `y₀ + H₀`, with a radius
`ρs > 0` such that every point read in box `0` from `(y, w)`, with `y ∈ S₀` and `‖w‖ ≤ ρs`, lies
in the unstable set of `xs` and in a neighbourhood `W₀` of the point read from `(y₀, 0)` in which
two points of one orbit with stable coordinates on the slice are equal. -/
private theorem exists_baseSet_brokenEndChains (bs : Bool) {y₀ : (D.B 0).stable} (hy₀ : y₀ ≠ 0)
    (hy₀r : ‖y₀‖ < D.r 0) {xs : M}
    (hxs : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target ∧
      (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs)
    (H₀ : Submodule ℝ (D.B 0).stable)
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀) :
    ∃ W₀ : Set M, (bs = false → ∀ p ∈ W₀, ∀ s,
      negGradientFlow g hf s p ∈ W₀ → (D.B 0).readStable p - y₀ ∈ H₀ →
        (D.B 0).readStable (negGradientFlow g hf s p) - y₀ ∈ H₀ → s = 0) ∧
    ∃ S₀ : Set (D.B 0).stable, IsCompact S₀ ∧ y₀ ∈ S₀ ∧ (bs = true → S₀ = {y₀}) ∧
      (bs = false → S₀ ⊆ {y | y - y₀ ∈ H₀} ∧ S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) ∧
      (0 : (D.B 0).stable) ∉ S₀ ∧ S₀ ⊆ closedBall 0 (D.r 0) ∧ ∃ ρs > 0, bs = false →
        ∀ y ∈ S₀, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρs →
          (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet xs ∩ W₀ := by
  cases bs with
  | true =>
    exact ⟨univ, fun h ↦ absurd h (by decide), {y₀}, isCompact_singleton, rfl, fun _ ↦ rfl,
      fun h ↦ absurd h (by decide), by simpa [eq_comm] using hy₀, by simpa using hy₀r.le, 1,
      one_pos, fun h ↦ absurd h (by decide)⟩
  | false =>
    obtain ⟨hxsnd, hxsi, hy₀t, hy₀u⟩ := hxs rfl
    obtain ⟨W₀, hW₀, hW₀eq⟩ := (D.B 0).exists_mem_nhds_forall_eq_zero_of_readStable_mem hy₀t
      (hH₀ rfl).1 (hH₀ rfl).2
    obtain ⟨S₀, hS₀c, hS₀H, hS₀n, hS₀0, hS₀r, ρs, hρs, hU₀⟩ :=
      D.exists_isCompact_forall_read_mem_unstableSet hxsnd hxsi hy₀ hy₀r hy₀t hy₀u H₀ hW₀
    exact ⟨W₀, fun _ ↦ hW₀eq, S₀, hS₀c, mem_of_mem_nhdsWithin (by simp) hS₀n,
      fun h ↦ absurd h (by decide), fun _ ↦ ⟨hS₀H, hS₀n⟩, hS₀0, hS₀r, ρs, hρs, fun _ ↦ hU₀⟩

/-- **The boxes read the invariant sets on their factors.** Let the chart of box `j < n` send the
points `w` of the closed ball of radius `ρ j` with `q.symm w` in the unstable set of its critical
point into `ker P`, and that of box `j + 1` send the points of the ball of radius `ρ' j` in the
stable set into `range P`, and let `addL` map the box of radius `r j`, resp. `r (j + 1)`, into
these balls. Let box `0` read the stable set on its stable factor in its box of radius `r 0`. If
`be` is false, let box `n` send the points of the ball of radius `ρ n` in the unstable set into
`ker P` and map its box of radius `r n` into that ball, and if `be` is true, let it read the
unstable set on its unstable factor in its box of radius `r n`. Then every box `j ≤ n` reads the
stable and the unstable set of its critical point on their factors in its box of radius `r j`. -/
theorem stableSetOnFactor_and_unstableSetOnFactor {n : ℕ} (be : Bool) {ρ ρ' : ℕ → ℝ}
    (hU : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ j),
      (D.B j).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)) →
        (D.B j).P w = 0)
    (hS' : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ' j),
      (D.B (j + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (j + 1 + 1)) →
        w ∈ range (D.B (j + 1)).P)
    (hrρ : ∀ j < n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (closedBall 0 (ρ j)))
    (hrρ' : ∀ j < n, MapsTo (D.B (j + 1)).addL
      (closedBall (0 : (D.B (j + 1)).stable) (D.r (j + 1)) ×ˢ
        closedBall (0 : (D.B (j + 1)).unstable) (D.r (j + 1)))
      (closedBall 0 (ρ' j)))
    (hrρn : be = false → MapsTo (D.B n).addL
      (closedBall (0 : (D.B n).stable) (D.r n) ×ˢ closedBall (0 : (D.B n).unstable) (D.r n))
      (closedBall 0 (ρ n)))
    (hUn : be = false → ∀ w ∈ closedBall (0 : E) (ρ n),
      (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
        (D.B n).P w = 0)
    (hSt₀ : (D.B 0).StableSetOnFactor (D.r 0))
    (hUnn : be = true → (D.B n).UnstableSetOnFactor (D.r n)) :
    ∀ j ≤ n, (D.B j).StableSetOnFactor (D.r j) ∧ (D.B j).UnstableSetOnFactor (D.r j) := by
  intro j hj
  refine ⟨?_, ?_⟩
  · rcases j with _ | j
    · exact hSt₀
    · exact (D.B (j + 1)).stableSetOnFactor_of_mapsTo (hrρ' j (by omega)) (hS' j (by omega))
  · rcases hj.lt_or_eq with hj | rfl
    · exact (D.B j).unstableSetOnFactor_of_mapsTo (hrρ j hj) (hU j hj)
    · cases be
      · exact (D.B j).unstableSetOnFactor_of_mapsTo (hrρn rfl) (hUn rfl)
      · exact hUnn rfl

variable (Γ) in
/-- **The setting of the chains of the ends.** The data `D` of `n + 1` boxes along a trajectory
broken at the critical points `D.c (j + 1)`, with radii `ρ`, `ρ'`, the points `x j` on the orbits
between the boxes, discs `Γ`, a stable vector `y₀` of box `0`, a subspace `H₀` of the stable space
of box `0`, a start `xs` and an end `ye`, satisfy the hypotheses of
`BoxChainData.exists_homeomorph_brokenEndChains`, where the booleans `bs` and `be` say whether the
first box sits at the start and the last box at the end of the trajectory:
* the hypotheses of `BoxChainData.exists_isParamChart_of_brokenChain` for the data `D`, except
  those on the base set `S`, with the constants of the estimates of the flow in box `0` put under
  an existential;
* box `0` reads the stable set of its critical point on its stable factor in its box of radius
  `D.r 0`, and if `be` is true, box `n` reads the unstable set of its critical point on its
  unstable factor in its box of radius `D.r n`. The box of radius `D.r j` of box `j < n` lies, in
  its chart, in the ball of radius `ρ j` on which box `j` reads that unstable set as `ker P`, and
  so does that of box `n` if `be` is false; the box of radius `D.r (j + 1)` of box `j + 1` lies in
  the ball of radius `ρ' j` on which it reads the stable set as `range P`;
* `y₀ ≠ 0` and `‖y₀‖ < D.r 0`. If `bs` is false, `xs` is a nondegenerate critical point of index
  `finrank ℝ E`, the chart of box `0` reads `(y₀, 0)`, the point read from `(y₀, 0)` lies in the
  unstable set of `xs`, the velocity `d` at time `0` of the stable coordinate along its orbit is
  nonzero, and `H₀` is a complement of `ℝ ∙ d`;
* if `be` is false, `ye ≠ D.c (n + 1)` is a nondegenerate critical point of index `0`, and the
  point `x n` lies in the unstable set of `D.c (n + 1)`, with forward orbit tending to `ye`,
  inside a ball of radius `ρ n > 0` on which box `n` reads that unstable set in `ker P`. -/
structure IsBrokenEndChainsSetup (bs be : Bool) (n : ℕ) (ρ ρ' : ℕ → ℝ) (x : ℕ → M)
    (y₀ : (D.B 0).stable) (xs : M) (H₀ : Submodule ℝ (D.B 0).stable) (ye : M) : Prop where
  mfderiv_eq_zero : ∀ j ≤ n, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (j + 1)) = 0
  nondegenerate : ∀ j < n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1 + 1))
  index_pos : ∀ j < n, 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1))
  index_lt : ∀ j < n, manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)) < Module.finrank ℝ E
  ρ_pos : ∀ j < n, 0 < ρ j
  ρ'_pos : ∀ j < n, 0 < ρ' j
  closedBall_ρ_subset : ∀ j < n, closedBall (0 : E) (ρ j) ⊆ (D.B j).q.target
  mem_unstableSet_iff : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ j),
    ((D.B j).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)) ↔
      (D.B j).P w = 0)
  closedBall_ρ'_subset : ∀ j < n, closedBall (0 : E) (ρ' j) ⊆ (D.B (j + 1)).q.target
  mem_stableSet_iff : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ' j),
    ((D.B (j + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (j + 1 + 1)) ↔
      w ∈ range (D.B (j + 1)).P)
  c_ne : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1)
  readsFlow : D.ReadsFlow
  r_pos : ∀ j < n, 0 < D.r (j + 1)
  mapsTo_target : ∀ j ≤ n, MapsTo (D.B j).addL
    (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
    (D.B j).q.target
  read_mem_stableSet : ∀ j ≤ n, ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
    (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))
  read_mem_unstableSet : ∀ j ≤ n, ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
    (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))
  mapsTo_ρ : ∀ j < n, MapsTo (D.B j).addL
    (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
    (closedBall 0 (ρ j))
  mapsTo_ρ' : ∀ j < n, MapsTo (D.B (j + 1)).addL
    (closedBall (0 : (D.B (j + 1)).stable) (D.r (j + 1)) ×ˢ
      closedBall (0 : (D.B (j + 1)).unstable) (D.r (j + 1)))
    (closedBall 0 (ρ' j))
  mapsTo_ρ_last : be = false → MapsTo (D.B n).addL
    (closedBall (0 : (D.B n).stable) (D.r n) ×ˢ closedBall (0 : (D.B n).unstable) (D.r n))
    (closedBall 0 (ρ n))
  stableSetOnFactor_zero : (D.B 0).StableSetOnFactor (D.r 0)
  unstableSetOnFactor_last : be = true → (D.B n).UnstableSetOnFactor (D.r n)
  isBoxFlow_zero : IsBoxFlow (D.Φ 0) (D.r 0)
  estimates_zero : ∃ (σ κ θ ε : ℝ≥0) (L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable),
    FlowBoxEstimates (D.Φ 0) (D.r 0) σ ∧ SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L ∧ κ < 1 ∧
      1 < θ ∧ θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹ ∧
      κ * σ + ε ≤ θ * σ
  ρ₀_pos : 0 < D.ρ₀ 0
  ρ₀_le : D.ρ₀ 0 ≤ D.r 0
  isBoxFlow_succ : ∀ j < n, ∀ᶠ δ in 𝓝[>] 0, IsBoxFlow (D.Φ (j + 1)) δ
  estimates_succ : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
    (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
    κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
    θ + ε * (1 + S₁) ≤
      ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
    κ * S₁ + ε ≤ θ * S₁ ∧
    ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧
      SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L
  x_mem_unstableSet : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1))
  tendsto_x : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1)))
  Γ_zero : Γ 0 = D.baseDisc
  y₀_ne_zero : y₀ ≠ 0
  norm_y₀_lt : ‖y₀‖ < D.r 0
  maximum_start : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
    manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
    (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target ∧
    (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs
  slice_start : bs = false →
    deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
    IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀
  minimum_end : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
    manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
    x n ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) ∧
    Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ 0 < ρ n ∧
    (∀ w ∈ closedBall (0 : E) (ρ n),
      (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
        (D.B n).P w = 0) ∧ D.c (n + 1) ≠ ye

/-- **The chains through `k` breaks near a broken trajectory, with their ends.** Let the data `D` of
`n + 1` boxes satisfy `BoxChainData.IsBrokenEndChainsSetup` for the booleans `bs` and `be`,
which say whether the first box sits at the start and the last box at the end of the trajectory,
with `n + 1 = bs.toNat + k + be.toNat`, so that the trajectory breaks at the `k` critical points
of the other boxes.

Then there are an entrance radius `ρ₁ ∈ (0, ρ₀ 0]` of box `0`, new entrance radii `ρ₀'`, radii
`r'`, transition times `T'` and discs `Γ'`, a compact set `S₀` of stable vectors of box `0`
containing `y₀`, and a chart `P` of a set `G` of chains with parameters in a compact set `S`,
such that:
* `P` is the chart of the induction over the boxes for the data of `D` with entrance radius
  `ρ₁` at box `0`, over the base set `S₀`, along the points `x j`, with exit points `w j`, cube
  size `b`, and the fields `ρ₀'`, `r'`, `T'` (`BoxChainData.IsGluingTower`);
* the disc `Γ' 0` of box `0` is `BoxChainData.baseDisc` of that data;
* `S₀` lies in the closed ball of radius `D.r 0`; `S₀ = {y₀}` if `bs` is true, and `S₀` is a
  neighbourhood of `y₀` in the slice `y₀ + H₀` if `bs` is false;
* for `y ∈ S₀`, the parameter `ι y` lies in `S`, and for `‖v‖ ≤ r' n` the chain `P (0, ι y, v)`
  is broken along the trajectory, as in `BoxChainData.exists_isParamChart_of_brokenChain`;
* every box `j ≤ n` reads the stable and the unstable set of its critical point on their factors
  in its box of radius `r' j` (`NegGradientBoxChart.StableSetOnFactor`,
  `NegGradientBoxChart.UnstableSetOnFactor`);
* `0 < a ≤ b`, and `K` is a compact subset of the closed ball of radius `r' n`, equal to `{0}`
  if `be` is true, and if `be` is false equal to the intersection of the slice
  `ι (v - z₀) ∈ H` with a closed ball about `z₀` of positive radius, for a nonzero exit vector
  `z₀` of box `n` with `‖z₀‖ < r' n` and `‖ι z₀‖ < ρ n`, whose point lies on the orbit through
  `x n`, `ι` the identification `unstableEquivKer` of the unstable space with `ker P`, and `H` a
  complement in `ker P` of the line of the velocity of `ι (readUnstable (φ t (read (0, z₀))) - z₀)`
  at `t = 0`, `φ` the negative gradient flow. The base set and `K` are small enough for the
  uniqueness below.

For the data `D'` of `D` with the fields `ρ₀'`, `r'`, `T'`, every chain of
`D'.brokenEndChains G bs be a K` starts in the unstable set of `xs` if `bs` is false and leaves
the last box in the stable set of `ye` if `be` is false, and there is a homeomorphism `e` from
`[0, a] ^ k × (S × K)` onto that set, with `e (τ, s, v) = P (τ', s, v)` for the box parameters
`τ'` given by `τ` with a `0` put first if `bs` and last if `be` (`Fin.padEnds`). These are the
box parameters of `e (τ, s, v)`. At each break where such a parameter is positive, the piece of
`e (τ, s, v)` is a piece of the box of box time `-Real.log` of it, along the disc of `Γ'`, and
the parameter vanishes exactly when that piece is broken at the critical point of its box
(`BoxChainData.IsPadEndsChart`). The theorem returns these properties of `e`, with `a ≤ b`,
`K ⊆ closedBall 0 (r' n)` and the ends of the chains above, as
`BoxChainData.IsBrokenEndChainsChart` for the cube size `b`. In particular the broken chain
`P (0, ι y₀, v₀)`, with `v₀ = 0` if `be` and `v₀ = z₀` otherwise, is the value of `e` at
`(0, ι y₀, v₀)`.

The partner of a value of `e` is unique: `q' = q` whenever `e q'` is `e q` with its first point
moved by `φ (t 0)` and its pieces moved along their orbits by the times `t`
(`BoxChainData.Chains.flowMove`), where `t 0 = 0` if `bs` and `t (n + 1) = 0` if `be`, with no
condition on the times `t j` for `j > n + 1`, which the move does not read. No time is bounded:
at a maximum, all the chains enter box `0` near the point read from `(y₀, 0)`, which is not
critical, with stable coordinates on the slice `y₀ + H₀`, so
`NegGradientBoxChart.exists_mem_nhds_forall_eq_zero_of_readStable_mem` gives
`t 0 = 0`; at a minimum,
`BoxChainData.IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet_and_eq_zero` gives
`t (n + 1) = 0`. Then `BoxChainData.IsGluingTower.eq_of_apply_eq_flowMove`, read through
`Fin.padEnds`, gives `q' = q` for any times at the inner boxes. -/
theorem exists_homeomorph_brokenEndChains (hMS : IsMorseSmaleGradient g f) (bs be : Bool)
    {n k : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat)
    {ρ ρ' : ℕ → ℝ} {x : ℕ → M} {y₀ : (D.B 0).stable} {xs : M}
    {H₀ : Submodule ℝ (D.B 0).stable} {ye : M}
    (hD : D.IsBrokenEndChainsSetup Γ bs be n ρ ρ' x y₀ xs H₀ ye) :
    ∃ (ρ₁ : ℝ) (ρ₀' r' T' : ℕ → ℝ)
      (Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable)
      (w : ℕ → M) (S₀ : Set (D.B 0).stable) (Y : Type u) (_ : TopologicalSpace Y) (S : Set Y)
      (ι : (D.B 0).stable → Y) (b : ℝ) (G : Set (Chains M (n + 1)))
      (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1))
      (X : Type u) (_ : TopologicalSpace X) (A : Set X) (m : (Fin (n + 1) → ℝ) × Y → X)
      (μ : Chains M (n + 1) → X) (γ : X → (D.B n).unstable → (D.B n).stable)
      (h : X → ℝ → (D.B n).unstable → (D.B n).stable) (T₀ a : ℝ) (K : Set (D.B n).unstable),
      0 < ρ₁ ∧ ρ₁ ≤ D.ρ₀ 0 ∧
      ({ D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ } : BoxChainData g hf).IsGluingTower x S₀ w ρ₀'
        r' T' Γ' n b S G P A m μ γ h T₀ ∧
      Γ' 0 = ({ D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ } : BoxChainData g hf).baseDisc ∧
      IsCompact S₀ ∧ y₀ ∈ S₀ ∧ S₀ ⊆ closedBall 0 (D.r 0) ∧ (bs = true → S₀ = {y₀}) ∧
      (bs = false → S₀ ⊆ {y | y - y₀ ∈ H₀} ∧ S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) ∧
      (∀ y ∈ S₀, ι y ∈ S ∧ ∀ v ∈ closedBall (0 : (D.B n).unstable) (r' n),
        (P (0, ι y, v)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)) ∧
        ((P (0, ι y, v)).2.2 0).1 = (D.B 0).read (y, 0) ∧
        (∀ j : Fin n, ((P (0, ι y, v)).2.2 j.castSucc).2 = w j) ∧
        ((P (0, ι y, v)).2.2 (Fin.last n)).2 = (D.B n).read (0, v)) ∧
      (∀ j ≤ n, (D.B j).StableSetOnFactor (r' j) ∧ (D.B j).UnstableSetOnFactor (r' j)) ∧
      0 < a ∧ IsCompact S ∧ IsCompact K ∧ (be = true → K = {0}) ∧
      (be = false → ∃ (z₀ : (D.B n).unstable) (t ε : ℝ)
        (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
        (D.B n).read (0, z₀) = negGradientFlow g hf t (x n) ∧ ‖z₀‖ < r' n ∧
        ‖((D.B n).unstableEquivKer z₀ : E)‖ < ρ n ∧ z₀ ≠ 0 ∧ 0 < ε ∧
        IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
          ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, z₀))) - z₀)) 0) H ∧
        K = {v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ ε) ∧
      ∃ e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) ≃ₜ
          ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).brokenEndChains G bs
            be a K,
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsBrokenEndChainsChart Γ' P
          hk b xs ye e ∧
        ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
            (e q' : Chains M (n + 1)) =
              (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
                ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q := by
  obtain ⟨hc, hnd, hind, hind', hρ, hρ', hρq, hU, hρq', hS', hcc, hΦ, hr, hread, hSs, hUu, hrρ,
    hrρ', hrρn, hSt₀, hUnn, hΦ₀, ⟨σ, κ, θ, ε, L, hΦs, hΦ₁, hκ, hθ, hθσ, hσ⟩, hρ₀, hρ₀r, hflow, hest,
    hx, hx', hΓ, hy₀, hy₀r, hxs, hH₀, hye⟩ := hD
  -- The base set: `{y₀}` at a start with a box, a slice through `y₀` at a maximum, read near
  -- the axis into a neighbourhood `W₀` in which two points of one orbit on the slice are equal.
  obtain ⟨W₀, hW₀eq, S₀, hS₀c, hy₀S₀, hS₀t, hS₀f, hS₀0, hS₀r, ρs, hρs, hS₀U⟩ :=
    D.exists_baseSet_brokenEndChains bs hy₀ hy₀r hxs H₀ hH₀
  -- The data with the entrance radius of box `0` at most `ρs`.
  set D₁ : BoxChainData g hf := { D with ρ₀ := Function.update D.ρ₀ 0 (min (D.ρ₀ 0) ρs) }
  have hρ₁ : D₁.ρ₀ 0 = min (D.ρ₀ 0) ρs := Function.update_self 0 (min (D.ρ₀ 0) ρs) D.ρ₀
  have hΓ₁ : Γ 0 = D₁.baseDisc :=
    hΓ.trans (D.baseDisc_eq_of_T_eq (ρ₀ := D₁.ρ₀) (r := D.r) rfl).symm
  obtain ⟨ρ₀', r', T', -, hpos, -, -, Γ', hΓ', w, Y, _, S', ι, a, G, P, X, _, A, m, μ, γ,
      h, T₀, ht, hbr⟩ :=
    D₁.exists_isParamChart_of_brokenChain hMS n hc hnd hind hind' hρ hρ' hρq hU hρq' hS' hcc
      (hΦ.of_le fun _ ↦ le_rfl)
      hr hread hSs hUu hΦ₀ hΦs hΦ₁ hκ hθ hθσ hσ (hρ₁ ▸ lt_min hρ₀ hρs)
      (hρ₁ ▸ (min_le_left _ _).trans hρ₀r) hflow hest hx hx' hS₀c hS₀0 hS₀r
      hΓ₁
  have hg := ht.isGluingChart
  -- The last free coordinates: `{0}` at an end with a box, a slice at a minimum, small enough
  -- that the last exit points of two chains on one orbit are equal.
  obtain ⟨K, δ, hδ, -, hKc, hKr, hK0, hKz, hKs, hKeq⟩ :=
    ht.exists_isCompact_forall_snd_last_mem_stableSet_and_eq_zero (hc n le_rfl)
      (hpos n le_rfl) be hye
  -- The cube of the end chains.
  set a' := min a (min (δ / 2) (Real.exp (-T₀)))
  have ha' : 0 < a' :=
    lt_min hg.isParamChart.pos (lt_min (half_pos hδ) (Real.exp_pos _))
  have ha'a : a' ≤ a := min_le_left _ _
  have ha'δ : a' < δ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ha'T : a' ≤ Real.exp (-T₀) := (min_le_right _ _).trans (min_le_right _ _)
  have himg := hg.brokenEndChains_eq_image bs be ha'a ha'T hKr
  obtain ⟨e, he⟩ := hg.isParamChart.exists_homeomorph_padEnds bs be hk ha'.le ha'a
    hg.isParamChart.isCompact subset_rfl hKc hKr
  set e' := e.trans (Homeomorph.setCongr himg.symm)
  have he' : ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsPadEndsChart Γ' P hk
      e' :=
    he.congr fun _ ↦ rfl
  -- The point of the cube of `P` at which `e'` takes each of its values.
  have hcube (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ (S' ×ˢ K) : Set _)) :
      (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) ∈
        (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S' ×ˢ closedBall (0 : (D.B n).unstable) (r' n)) ∧
      Fin.padEnds (Nat.le.intro hk.symm) q.val.1 (Fin.last n) < δ ∧ q.val.2.2 ∈ K := by
    have hτ' := (IsPadEndsChart.mem_cube (D := { D with ρ₀ := ρ₀', r := r', T := T' }) le_rfl
      hKr he' q).1
    exact ⟨IsPadEndsChart.mem_cube (D := { D with ρ₀ := ρ₀', r := r', T := T' }) ha'a hKr he' q,
      (hτ' _ (mem_univ _)).2.trans_lt ha'δ, q.property.2.2⟩
  refine ⟨min (D.ρ₀ 0) ρs, ρ₀', r', T', Γ', w, S₀, Y, inferInstance, S', ι, a, G, P, X,
    inferInstance, A, m, μ, γ, h, T₀, a', K, lt_min hρ₀ hρs, min_le_left _ _, ht, hΓ'.trans hΓ₁,
    hS₀c, hy₀S₀, hS₀r,
    hS₀t, hS₀f, hbr, ?_, ha', hg.isParamChart.isCompact, hKc, hK0, hKz, e',
    ⟨ha'a, hKr, fun c hc ↦ ?_, he'⟩, fun q q' t ht0 htn hPq ↦ ?_⟩
  · intro j hj
    have h := D.stableSetOnFactor_and_unstableSetOnFactor be
      (fun j hj w hw ↦ (hU j hj w hw).1) (fun j hj w hw ↦ (hS' j hj w hw).1) hrρ hrρ' hrρn
      (fun h ↦ by obtain ⟨-, -, -, -, -, hUn, -⟩ := hye h; exact hUn) hSt₀ hUnn j hj
    exact ⟨h.1.mono (ht.r_le j), h.2.mono (ht.r_le j)⟩
  · rw [himg] at hc
    obtain ⟨⟨τ, y, v⟩, ⟨hτ, -, -, hy, hv⟩, rfl⟩ := hc
    have hτa : τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a) :=
      fun i _ ↦ Icc_subset_Icc_right ha'a (hτ i (mem_univ i))
    refine ⟨fun hbs ↦ ?_, fun hbe ↦
      hKs hbe τ hτa ((hτ _ (mem_univ _)).2.trans_lt ha'δ) y hy v hv⟩
    exact ht.fst_mem_unstableSet hρs.le (hρ₁.trans_le (min_le_right _ _))
      (fun y hy w hw ↦ (hS₀U hbs y hy w hw).1) (hΓ'.trans hΓ₁)
      _ ⟨hτa, hy, hKr hv⟩
  · -- Pass to the points of the cube of `P` at which `e'` takes these values.
    have hv (p : ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ (S' ×ˢ K) : Set _)) :=
      (isPadEndsChart_def.1 he' p).1
    rw [hv q', hv q] at hPq
    obtain ⟨hq, hqδ, hqK⟩ := hcube q
    obtain ⟨hq', hq'δ, hq'K⟩ := hcube q'
    -- At a maximum, the entrance points into box `0` lie in `W₀`, on one orbit and on the slice,
    -- so `t 0 = 0`.
    have ht0' : t 0 = 0 := by
      by_cases hbs : bs = true
      · exact ht0 hbs
      simp only [Bool.not_eq_true] at hbs
      have hW := ht.snd_snd_zero_fst_mem (Z := W₀) hρs.le (hρ₁.trans_le (min_le_right _ _))
        (fun y hy w hw ↦ (hS₀U hbs y hy w hw).2) (hΓ'.trans hΓ₁)
      have h0 : ((P (Fin.padEnds (Nat.le.intro hk.symm) q'.val.1, q'.val.2)).2.2 0).1 =
          negGradientFlow g hf (t 0) ((P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1,
            q.val.2)).2.2 0).1 := by
        simp only [hPq, Chains.flowMove_snd_snd, Fin.val_zero]
      refine hW₀eq hbs _ (hW _ hq) _ (h0 ▸ hW _ hq') ((hS₀f hbs).1 (ht.readStable_mem_of_mem _ hq))
        ?_
      rw [← h0]
      exact (hS₀f hbs).1 (ht.readStable_mem_of_mem _ hq')
    -- At a minimum, the last exit points lie on one orbit, so `t (n + 1) = 0`.
    have htn' : t (n + 1) = 0 := by
      by_cases hbe : be = true
      · exact htn hbe
      simp only [Bool.not_eq_true] at hbe
      refine hKeq hbe _ hq _ hq' hqδ hq'δ hqK hq'K _ ?_
      simp only [hPq, Chains.flowMove_snd_snd, Fin.val_last]
    rw [Chains.mk_flowMove_snd_of_apply_zero _ ht0'] at hPq
    have h := ht.eq_of_apply_eq_flowMove hq hq' ht0' htn' hPq
    exact Subtype.ext (Prod.ext (Fin.padEnds_injective _ (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2)

end BoxChainData

end SymplecticGeometry

end

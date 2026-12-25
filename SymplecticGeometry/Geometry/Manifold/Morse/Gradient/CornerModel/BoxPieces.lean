/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic

/-!
# The pieces of a box with a box parameter

In the chains of `CornerModel/Basic.lean`, box `j` is crossed in box time `t j` along the fixed
entrance disc `γ j`. For the step from `k` to `k + 1` boxes, one parametrizes box `j` instead by
`τ j ≥ 0`, the box time being `-Real.log (τ j)` for `τ j > 0`, and lets the face `τ j = 0` carry a
broken pair of box `j`: the point `(γ' 0, 0)` of the entrance disc on the stable factor and a
point `(0, y)` of the box on the unstable factor, as in the gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`. This file defines
these pieces of one box, along any entrance disc `γ'` and with exits in any set, and proves what
is known of them box by box; `CornerModel/ParamChains.lean` builds the chains made of them.

## Main definitions

* `SymplecticGeometry.BoxChainData.boxPieces`: the pieces of a box with a parameter `τ > 0`, and
  its broken pairs for `τ ≤ 0`.

## Main results

* `SymplecticGeometry.BoxChainData.mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`: a piece
  with parameter `≤ 0` is broken at the critical point of its box;
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces`: a piece
  with a positive parameter is not, when the flow is read in the box, the box is read
  injectively and its entrance disc misses the critical point; and so
  `SymplecticGeometry.BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`:
  a parameter in `[0, 1]` vanishes exactly when the piece is broken.
* `SymplecticGeometry.BoxChainData.fst_eq_of_mem_boxPieces_of_snd_eq`,
  `SymplecticGeometry.BoxChainData.eq_of_mem_boxPieces_of_snd_eq`: a piece is determined by its
  exit point.
* `SymplecticGeometry.BoxChainData.mem_boxPieces_of_read_eq`: a piece along a disc into the box is
  a piece along any other disc of the box through its entrance point.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces`: the pieces of one box that
  end on its exit disc, chosen continuously in its parameter and along a continuous family of
  entrance discs, read on `M`, and
  `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ`: the pieces of one box
  with free exit, chosen continuously in its parameter, the entrance disc and the exit point,
  with a continuous entrance coordinate, and all of them for a positive parameter, with exit
  graphs that are flat near parameter `0` and jointly continuous, as `CornerStep.lean` takes
  them.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The pieces of box `j` with parameter `τ` along the entrance disc `γ'` with exits in `X`: for
`τ > 0`, the pieces of box time `-Real.log τ` (`BoxChainData.segmentPieces`); for `τ ≤ 0`, the
broken pairs of box `j`, read from `(γ' 0, 0)` on the stable factor and from a point `(0, y)` of
`X` on the unstable factor, `‖y‖ ≤ r j`. -/
noncomputable def boxPieces (j : ℕ) (γ' : (D.B j).unstable → (D.B j).stable)
    (X : Set ((D.B j).stable × (D.B j).unstable)) (τ : ℝ) : Set (M × M) :=
  if 0 < τ then D.segmentPieces j γ' X (-Real.log τ)
  else {q | ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j), (0, y) ∈ X ∧
    q = ((D.B j).read (γ' 0, 0), (D.B j).read (0, y))}

theorem boxPieces_of_pos {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {τ : ℝ} (hτ : 0 < τ) :
    D.boxPieces j γ' X τ = D.segmentPieces j γ' X (-Real.log τ) :=
  ite_eq_left hτ

theorem boxPieces_of_nonpos {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {τ : ℝ} (hτ : τ ≤ 0) :
    D.boxPieces j γ' X τ = {q | ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j), (0, y) ∈ X ∧
      q = ((D.B j).read (γ' 0, 0), (D.B j).read (0, y))} :=
  ite_eq_right hτ.not_gt

/-- The pieces of box `k` with a parameter do not depend on the entrance radius, the radius and
the transition time of another box `j ≠ k`. -/
theorem boxPieces_updateBox_of_ne {j k : ℕ} (hkj : k ≠ j) (ρ r T : ℝ)
    (γ' : (D.B k).unstable → (D.B k).stable) (X : Set ((D.B k).stable × (D.B k).unstable))
    (τ : ℝ) :
    (D.updateBox j ρ r T).boxPieces k γ' X τ = D.boxPieces k γ' X τ := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [boxPieces_of_pos _ hτ, D.boxPieces_of_pos hτ, segmentPieces_def, segmentPieces_def,
      ρ₀_updateBox_of_ne _ hkj, r_updateBox_of_ne _ hkj]
  · rw [boxPieces_of_nonpos _ hτ, D.boxPieces_of_nonpos hτ, r_updateBox_of_ne _ hkj]

/-- The pieces of box `j` with a parameter do not read its transition time: for the data whose
box `j` keeps its entrance radius and its radius, they are those of `D`. -/
theorem boxPieces_updateBox_self (j : ℕ) (T : ℝ) (γ' : (D.B j).unstable → (D.B j).stable)
    (X : Set ((D.B j).stable × (D.B j).unstable)) (τ : ℝ) :
    (D.updateBox j (D.ρ₀ j) (D.r j) T).boxPieces j γ' X τ = D.boxPieces j γ' X τ := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [boxPieces_of_pos _ hτ, D.boxPieces_of_pos hτ, segmentPieces_updateBox_self]
  · rw [boxPieces_of_nonpos _ hτ, D.boxPieces_of_nonpos hτ, r_updateBox_self]

/-- The pieces of box `j` with a parameter read the entrance radius and the radius only at box
`j`: data that agree there give the same pieces. -/
theorem boxPieces_congr {j : ℕ} {ρ₀ r T ρ₀' r' T' : ℕ → ℝ} (hρ₀ : ρ₀ j = ρ₀' j) (hr : r j = r' j)
    (γ' : (D.B j).unstable → (D.B j).stable) (X : Set ((D.B j).stable × (D.B j).unstable))
    (τ : ℝ) :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).boxPieces j γ' X τ =
      ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).boxPieces j γ' X τ := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [boxPieces_of_pos _ hτ, boxPieces_of_pos _ hτ, segmentPieces_def, segmentPieces_def]
    dsimp only
    rw [hρ₀, hr]
  · rw [boxPieces_of_nonpos _ hτ, boxPieces_of_nonpos _ hτ]
    dsimp only
    rw [hr]

/-- The pieces of a box with a parameter are monotone in the set of exits. -/
theorem boxPieces_mono {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X Y : Set ((D.B j).stable × (D.B j).unstable)} (hXY : X ⊆ Y) (τ : ℝ) :
    D.boxPieces j γ' X τ ⊆ D.boxPieces j γ' Y τ := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [D.boxPieces_of_pos hτ, D.boxPieces_of_pos hτ]
    exact D.segmentPieces_mono hXY _
  · rw [D.boxPieces_of_nonpos hτ, D.boxPieces_of_nonpos hτ]
    exact fun _ ⟨y, hy, hX, hq⟩ ↦ ⟨y, hy, hXY hX, hq⟩

/-- For `τ ≤ 0`, the pieces of box `j` that end on the exit disc are the one broken pair read
from `(γ' 0, 0)` and `(0, η j 0)`, if the exit disc is defined at `0` and `η j 0` lies in the
ball of radius `r j`. -/
theorem boxPieces_exitGraph_of_nonpos {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable} {τ : ℝ}
    (hτ : τ ≤ 0) (hρ₀' : 0 ≤ D.ρ₀' j) (hη : ‖D.η j 0‖ ≤ D.r j) :
    D.boxPieces j γ' (D.exitGraph j) τ =
      {((D.B j).read (γ' 0, 0), (D.B j).read (0, D.η j 0))} := by
  rw [D.boxPieces_of_nonpos hτ]
  ext q
  simp only [mem_exitGraph, mem_ofPred_eq, mem_singleton_iff, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨y, -, ⟨-, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, hη, ⟨by simpa using hρ₀', rfl⟩, rfl⟩

/-- **A piece of a box at a vanishing parameter, in the stable and unstable sets.** Suppose that
the points that box `j` reads in its box of radius `r j` on the stable factor lie in the stable
set of `c (j + 1)`, and those on the unstable factor in its unstable set, and that the entrance
disc `γ'` sends `0` into the ball of radius `r j`. Then for a piece `q` of box `j` along `γ'`,
with any exit set, whose parameter `s` is `≤ 0`, the entrance point of `q` lies in the stable set
of `c (j + 1)` and its exit point in the unstable set. -/
theorem mem_stableSet_and_mem_unstableSet_of_mem_boxPieces {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s : ℝ} {q : M × M} (hq : q ∈ D.boxPieces j γ' X s) (hs : s ≤ 0)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hγ' : ‖γ' 0‖ ≤ D.r j) :
    q.1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      q.2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  rw [D.boxPieces_of_nonpos hs] at hq
  obtain ⟨y, hy, -, rfl⟩ := hq
  exact ⟨hS _ hγ', hU _ (mem_closedBall_zero_iff.1 hy)⟩

/-- **Off the face, a piece of a box is not broken.** Suppose that each `Φ j` reads the negative
gradient flow forward in box `j` (`BoxChainData.ReadsFlow`), that box `j` reads its box of radius
`r j` injectively, and that the entrance disc `γ'` maps the ball of radius `ρ₀ j ≤ r j` into the
box and misses the critical point: `γ' 0 ≠ 0`. Then for a piece `q` of box `j` along `γ'` with any
exit set and parameter `s ∈ (0, 1]`, if the entrance point of `q` lies in the stable set of
`c (j + 1)`, its exit point does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s : ℝ} {q : M × M} (hq : q ∈ D.boxPieces j γ' X s) (hs : s ∈ Ioc 0 1)
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀r : D.ρ₀ j ≤ D.r j) (hγ' : MapsTo γ' (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hγ'0 : γ' 0 ≠ 0) (hq₁ : q.1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))) :
    q.2 ∉ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  intro hu
  rw [D.boxPieces_of_pos hs.1] at hq
  have hlog : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs.1.le hs.2)
  -- The exit point is the image of the entrance point under the flow, so the entrance point lies
  -- in the unstable set too, and is the critical point, which box `j` reads as `0`.
  rw [D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq,
    Flow.apply_mem_unstableSet_iff] at hu
  have hc := eq_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf ⟨hu, hq₁⟩
  obtain ⟨w, hw, -, -, hxq⟩ := D.mem_segmentPieces.1 hq
  rw [hxq] at hc
  replace hc := hc.trans (D.B j).read_zero.symm
  have hr : 0 ≤ D.r j := (nonempty_closedBall.1 ⟨w, hw⟩).trans hρ₀r
  have h0 := hread ⟨hγ' hw, closedBall_subset_closedBall hρ₀r hw⟩
    ⟨mem_closedBall_self hr, mem_closedBall_self hr⟩ hc
  have hw0 : w = 0 := congrArg Prod.snd h0
  exact hγ'0 (hw0 ▸ congrArg Prod.fst h0)

/-- **The face of a box, exactly.** Suppose that each `Φ j` reads the negative gradient flow
forward in box `j` (`BoxChainData.ReadsFlow`), that the points that box `j` reads in its box of
radius `r j` on the stable factor lie in the stable set of `c (j + 1)` and those on the unstable
factor in its unstable set, that box `j` reads this box injectively, and that the entrance disc
`γ'` maps the closed ball of radius `0 ≤ ρ₀ j ≤ r j` into the box and misses the critical point:
`γ' 0 ≠ 0`. Then for a piece `q` of box `j` along `γ'` with any exit set and parameter
`s ∈ [0, 1]`, `s = 0` exactly when `q` is broken at `c (j + 1)`: its entrance point lies in the
stable set and its exit point in the unstable set of `c (j + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces (hΦ : D.ReadsFlow)
    {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {s : ℝ} {q : M × M}
    (hq : q ∈ D.boxPieces j γ' X s) (hs : s ∈ Icc 0 1)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀ : 0 ≤ D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hγ' : MapsTo γ' (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j))) (hγ'0 : γ' 0 ≠ 0) :
    s = 0 ↔ q.1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      q.2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  rcases hs.1.eq_or_lt with h0 | hpos
  · -- A vanishing parameter: the piece is a broken pair.
    exact iff_of_true h0.symm (D.mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hq h0.ge hS hU
      (mem_closedBall_zero_iff.1 (hγ' (mem_closedBall_self hρ₀))))
  · -- A positive parameter: the piece is an orbit segment that does not break.
    exact iff_of_false hpos.ne' fun ⟨hs₁, hu⟩ ↦
      D.notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces hΦ hq ⟨hpos, hs.2⟩ hread hρ₀r hγ'
        hγ'0 hs₁ hu

/-- **A piece of a box with a positive parameter is determined by its exit point**, whatever its
entrance disc and its set of exits. If each `Φ j` reads the negative gradient flow forward in box
`j` (`BoxChainData.ReadsFlow`) and `0 < τ ≤ 1`, two pieces of box `j` with parameter `τ`, along
the entrance discs `γ'` and `γ''` and with exits in `X` and `Y`, that have the same exit point
have the same entrance point: both exit points are the images of the entrance points under the
flow for the box time `-log τ ≥ 0`, which is injective. -/
theorem fst_eq_of_mem_boxPieces_of_snd_eq (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' γ'' : (D.B j).unstable → (D.B j).stable} {X Y : Set ((D.B j).stable × (D.B j).unstable)}
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ : τ ≤ 1) {q q' : M × M} (hq : q ∈ D.boxPieces j γ' X τ)
    (hq' : q' ∈ D.boxPieces j γ'' Y τ) (h₂ : q.2 = q'.2) : q.1 = q'.1 := by
  have hlog : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ₀.le hτ)
  rw [D.boxPieces_of_pos hτ₀] at hq hq'
  rw [D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq,
    D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq'] at h₂
  exact ((negGradientFlow g hf).toHomeomorph _).injective
    (by simpa only [Flow.toHomeomorph_apply] using h₂)

/-- **A piece of a box with a parameter is determined by its exit point.** If each `Φ j` reads
the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`), two pieces of box `j`
with the same parameter `τ ≤ 1` along the same entrance disc and with the same exit point are
equal: for `τ > 0` both exit points are the images of the entrance points under the flow for
the box time `-log τ`, which is injective, and for `τ ≤ 0` both entrance points are read from
`(γ' 0, 0)`. -/
theorem eq_of_mem_boxPieces_of_snd_eq (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {τ : ℝ} (hτ : τ ≤ 1) {q q' : M × M} (hq : q ∈ D.boxPieces j γ' X τ)
    (hq' : q' ∈ D.boxPieces j γ' X τ) (h₂ : q.2 = q'.2) : q = q' := by
  refine Prod.ext ?_ h₂
  rcases lt_or_ge 0 τ with hτ0 | hτ0
  · exact D.fst_eq_of_mem_boxPieces_of_snd_eq hΦ hτ0 hτ hq hq' h₂
  · rw [D.boxPieces_of_nonpos hτ0] at hq hq'
    obtain ⟨_, -, -, rfl⟩ := hq
    obtain ⟨_, -, -, rfl⟩ := hq'
    rfl

/-- **A piece of a box on another disc through its entrance point.** Let box `j` read the points
of its closed box of radius `r j`, and let `ρ₀ j ≤ r j`. Let `q` be a piece of box `j` with
parameter `τ` along a disc `γ₁` that maps the closed ball of radius `ρ₀ j` into the closed ball of
radius `r j`, and let its entrance point `q.1` be read from a point `(γ₂ w, w)` of a second disc
`γ₂`, with `‖w‖ ≤ ρ₀ j` and `‖γ₂ w‖ ≤ r j`. Then `q` is also a piece of box `j` with parameter
`τ` along `γ₂`. -/
theorem mem_boxPieces_of_read_eq {j : ℕ} {γ₁ γ₂ : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {τ : ℝ} {q : M × M}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hρr : D.ρ₀ j ≤ D.r j) (hγ₁ : MapsTo γ₁ (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hq : q ∈ D.boxPieces j γ₁ X τ) {w : (D.B j).unstable}
    (hw : w ∈ closedBall 0 (D.ρ₀ j)) (hγ₂ : γ₂ w ∈ closedBall 0 (D.r j))
    (he : (D.B j).read (γ₂ w, w) = q.1) :
    q ∈ D.boxPieces j γ₂ X τ := by
  -- The points of the closed ball of radius `ρ₀ j` on a disc into the box lie in the box.
  have hbox {γ : (D.B j).unstable → (D.B j).stable} {w : (D.B j).unstable}
      (hw : w ∈ closedBall 0 (D.ρ₀ j)) (hγ : γ w ∈ closedBall 0 (D.r j)) :
      (γ w, w) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j) :=
    ⟨hγ, closedBall_subset_closedBall hρr hw⟩
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [D.boxPieces_of_pos hτ, D.mem_segmentPieces] at hq ⊢
    obtain ⟨w₁, hw₁, hseg, hX, rfl⟩ := hq
    have heq : (γ₂ w, w) = (γ₁ w₁, w₁) :=
      (D.B j).injOn_read hread (hbox hw hγ₂) (hbox hw₁ (hγ₁ hw₁)) he
    exact ⟨w, hw, heq ▸ hseg, heq ▸ hX, by rw [heq]⟩
  · rw [D.boxPieces_of_nonpos hτ] at hq ⊢
    obtain ⟨y, hy, hX, rfl⟩ := hq
    have h0 : (0 : (D.B j).unstable) ∈ closedBall 0 (D.ρ₀ j) :=
      mem_closedBall_self ((norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw))
    have hw0 : w = 0 := (D.B j).eq_zero_of_read_eq_read_mk_zero hread hγ₂
      (closedBall_subset_closedBall hρr hw) (hγ₁ h0) he
    subst hw0
    exact ⟨y, hy, hX, Prod.ext he.symm rfl⟩

/-- **The pieces of one box, continuously in the box parameter and along a family of entrance
discs.** Let `γ' p`, for `p` in a set `A` of a topological space, be entrance discs of box `j`,
Lipschitz with constant `S` on the ball of radius `D.ρ₀ j` and mapping it into the ball of radius
`D.r j`, continuous in `p` at each point, and let the exit disc `D.η j` be Lipschitz with
constant `S'`, `S * S' < 1`, on the ball of radius `D.ρ₀' j` and map it into the ball of radius
`D.r j`. Suppose that `D.Φ j` satisfies the hypotheses of
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph` on the box of radius
`D.r j`, and that the chart of box `j` reads this whole box (`(D.B j).addL` maps it into the
target of `(D.B j).q`). Then there are `T ≥ 0` and a map `F`, continuous on
`[0, e ^ (-T)] × A`, whose value at `(τ, p)` is a piece of box `j` with parameter `τ` along `γ' p`
that ends on the exit disc (`BoxChainData.boxPieces` for `BoxChainData.exitGraph`): a glued pair
of box time `-Real.log τ` read on `M` for `τ > 0`, and the broken pair of box `j` for `τ = 0`.

This is the one-box gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`, for the constant family
of exit discs `D.η j`, read on `M` through the box chart. -/
theorem exists_continuousOn_mem_boxPieces {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hΦ : IsBoxSemiflow (D.Φ j) (D.r j))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j))))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ j) (D.r j) S)
    {k ε : ℝ≥0} {L : (D.B j).unstable ≃L[ℝ] (D.B j).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ j 1) (D.r j) k ε L)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(L.symm : (D.B j).unstable →L[ℝ] (D.B j).unstable)‖₊⁻¹)
    (hS : k * S + ε ≤ m * S) (hρ₀ : 0 < D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j) {S' : ℝ≥0}
    (hSS' : S * S' < 1) (hρ₀' : 0 < D.ρ₀' j) {X : Type*} [TopologicalSpace X] {A : Set X}
    {γ' : X → (D.B j).unstable → (D.B j).stable}
    (hγ : ∀ p ∈ A, LipschitzOnWith S (γ' p) (closedBall 0 (D.ρ₀ j)))
    (hγr : ∀ p ∈ A, MapsTo (γ' p) (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hγc : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j), ContinuousOn (fun p ↦ γ' p w) A)
    (hη : LipschitzOnWith S' (D.η j) (closedBall 0 (D.ρ₀' j)))
    (hηr : MapsTo (D.η j) (closedBall 0 (D.ρ₀' j)) (closedBall 0 (D.r j))) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ F : ℝ × X → M × M,
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A) ∧
      ∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ A, F (τ, p) ∈ D.boxPieces j (γ' p) (D.exitGraph j) τ := by
  set box := closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)
  obtain ⟨T, hT, F, hFc, hFs, hF0⟩ := exists_continuousOn_flow_mem_box_and_flow_mem_graph hΦ hΦc
    hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hSS' hρ₀' (h := fun _ ↦ D.η j) hγ hγr (fun _ _ ↦ hη)
    (fun _ _ ↦ hηr) hγc (fun _ _ ↦ continuousOn_const)
  have hT1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT)
  set I := Icc 0 (Real.exp (-T)) ×ˢ A
  -- Both points of `F (τ, p)` lie in the box: for `τ > 0` they are the ends of an orbit segment
  -- in the box, and for `τ = 0` they are the points of the discs over `0`.
  have hbox : ∀ q ∈ I, (F q).1 ∈ box ∧ (F q).2 ∈ box := by
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [hF0 p hp]
      exact ⟨⟨hγr p hp (mem_closedBall_self hρ₀.le), mem_closedBall_self (hρ₀.le.trans hρ₀r)⟩,
        ⟨mem_closedBall_self (hρ₀.le.trans hρ₀r), hηr (mem_closedBall_self hρ₀'.le)⟩⟩
    · obtain ⟨w, hw, hseg, z, -, heq, hF⟩ := hFs τ ⟨hτ0, hτ.2⟩ p hp
      have hlog : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ0.le (hτ.2.trans hT1))
      rw [hF]
      refine ⟨⟨hγr p hp hw, closedBall_subset_closedBall hρ₀r hw⟩, ?_⟩
      rw [← heq]
      exact hseg _ ⟨hlog, le_rfl⟩
  have hrc : ContinuousOn (D.B j).read box := (D.B j).continuousOn_read hread
  refine ⟨T, hT, fun q ↦ ((D.B j).read (F q).1, (D.B j).read (F q).2),
    (hrc.comp (continuous_fst.comp_continuousOn hFc) fun q hq ↦ (hbox q hq).1).prodMk
      (hrc.comp (continuous_snd.comp_continuousOn hFc) fun q hq ↦ (hbox q hq).2),
    fun τ hτ p hp ↦ ?_⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · dsimp only
    rw [D.boxPieces_exitGraph_of_nonpos le_rfl hρ₀'.le
      (mem_closedBall_zero_iff.1 (hηr (mem_closedBall_self hρ₀'.le))),
      hF0 p hp, mem_singleton_iff]
  · obtain ⟨w, hw, hseg, z, hz, heq, hF⟩ := hFs τ ⟨hτ0, hτ.2⟩ p hp
    rw [D.boxPieces_of_pos hτ0]
    exact D.mem_segmentPieces_exitGraph.2 ⟨F (τ, p), mem_boxGluingPairs.2
      ⟨_, rfl, w, hw, hseg, z, hz, heq, hF⟩, rfl⟩

/-- **The pieces of one box with free exit, continuously in the box parameter, the entrance disc
and the exit point.** Let `γ' p`, for `p` in a set `A` of a topological space, be entrance discs
of box `j` as in `BoxChainData.exists_continuousOn_mem_boxPieces`, and let `D.Φ j` and the chart
of box `j` satisfy the hypotheses there; no exit disc is needed. Then there are `T ≥ 0` and maps
`F`, `h` and `w`, continuous on `[0, e ^ (-T)] × A × closedBall 0 (D.r j)`, such that
`F (τ, p, v)` is a piece of box `j` with parameter `τ` along `γ' p` with free exit
(`BoxChainData.boxPieces` for `univ`), whose entrance point is read from
`(γ' p (w (τ, p, v)), w (τ, p, v))` with `w (τ, p, v)` in the ball of radius `D.ρ₀ j`, and whose
exit point is read from `(h p τ v, v)`, with `h p 0 = 0` and `w (0, p, v) = 0`: for `τ = 0` it is
the broken pair read from `(γ' p 0, 0)` and `(0, v)`. For `0 < τ ≤ e ^ (-T)`, every piece of box `j`
with parameter `τ` along `γ' p` with free exit is `F (τ, p, v)` for some `v`. Moreover the maps
`h p τ` are exit graphs of box `j` over `A` (`SymplecticGeometry.IsBoxExitGraphs`): for
`0 < τ ≤ e ^ (-T)` the graph of `h p τ` over the ball of radius `D.r j` of the unstable factor is
the set of exits `boxExits (D.Φ j) (D.r j) (D.ρ₀ j) (-log τ) (γ' p)`, `h` is continuous on
`([0, e ^ (-T)] × A) × closedBall 0 (D.r j)`, and for every `δ' > 0` and all `τ ≥ 0` near `0`,
every `h p τ`, `p ∈ A`, is `δ'`-Lipschitz with sup norm at most `δ'` on that ball.

The fields `eventuallyFlatOn` and `continuousOn` of these exit graphs are the hypotheses `hsmall`
and `hjoint` of
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` for `Q = A`,
`Φ = D.Φ j`, `δ = D.r j`, `ρ₀ = D.ρ₀ j`, `γ = γ'` and `T₀ = T`; its hypothesis `hexit` follows
from the graph of `h` by `BoxChainData.exists_negGradientFlow_eq_read_of_image_eq_boxExits` when
each `Φ j` reads the flow in its box.

This is `SymplecticGeometry.exists_continuousOn_pairs_and_graph_eq_exits` for the flow of box `j`,
read on `M` through the box chart. -/
theorem exists_continuousOn_mem_boxPieces_univ {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hΦ : IsBoxSemiflow (D.Φ j) (D.r j))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j))))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ j) (D.r j) S)
    {k ε : ℝ≥0} {L : (D.B j).unstable ≃L[ℝ] (D.B j).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ j 1) (D.r j) k ε L)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(L.symm : (D.B j).unstable →L[ℝ] (D.B j).unstable)‖₊⁻¹)
    (hS : k * S + ε ≤ m * S) (hρ₀ : 0 < D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j)
    {X : Type*} [TopologicalSpace X] {A : Set X} {γ' : X → (D.B j).unstable → (D.B j).stable}
    (hγ : ∀ p ∈ A, LipschitzOnWith S (γ' p) (closedBall 0 (D.ρ₀ j)))
    (hγr : ∀ p ∈ A, MapsTo (γ' p) (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hγc : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j), ContinuousOn (fun p ↦ γ' p w) A) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ (F : ℝ × X × (D.B j).unstable → M × M)
      (h : X → ℝ → (D.B j).unstable → (D.B j).stable)
      (w : ℝ × X × (D.B j).unstable → (D.B j).unstable),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A ×ˢ closedBall 0 (D.r j)) ∧
      ContinuousOn w (Icc 0 (Real.exp (-T)) ×ˢ A ×ˢ closedBall 0 (D.r j)) ∧
      (∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j),
        F (τ, p, v) ∈ D.boxPieces j (γ' p) univ τ ∧
          (F (τ, p, v)).1 = (D.B j).read (γ' p (w (τ, p, v)), w (τ, p, v)) ∧
          w (τ, p, v) ∈ closedBall 0 (D.ρ₀ j) ∧
          (F (τ, p, v)).2 = (D.B j).read (h p τ v, v)) ∧
      (∀ p ∈ A, ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j), w (0, p, v) = 0) ∧
      (∀ p, h p 0 = 0) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ q ∈ D.boxPieces j (γ' p) univ τ,
        ∃ v ∈ closedBall (0 : (D.B j).unstable) (D.r j), q = F (τ, p, v)) ∧
      IsBoxExitGraphs (D.Φ j) (D.r j) (D.ρ₀ j) T γ' A h := by
  obtain ⟨T, hT, F, h, hFc, hpair, hF0, hh0, hFpos, hsurj, hexit⟩ :=
    exists_continuousOn_pairs_and_graph_eq_exits hΦ hΦc hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hγ hγr hγc
  have hrc := (D.B j).continuousOn_read hread
  -- The entrance coordinate is the unstable component of the first point in box coordinates.
  have hw : ∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j),
      (F (τ, p, v)).1 = (γ' p (F (τ, p, v)).1.2, (F (τ, p, v)).1.2) ∧
        (F (τ, p, v)).1.2 ∈ closedBall 0 (D.ρ₀ j) := by
    intro τ hτ p hp v hv
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simp only [hF0 p hp v hv, mem_closedBall_self hρ₀.le, and_self]
    · obtain ⟨w, hw, -, hFq⟩ := hFpos τ ⟨hτ0, hτ.2⟩ p hp v hv
      simp only [hFq, hw, and_self]
  refine ⟨T, hT, fun q ↦ ((D.B j).read (F q).1, (D.B j).read (F q).2), h, fun q ↦ (F q).1.2,
    (hrc.comp (continuous_fst.comp_continuousOn hFc) fun q hq ↦ (hpair q hq).1).prodMk
      (hrc.comp (continuous_snd.comp_continuousOn hFc) fun q hq ↦ (hpair q hq).2.1),
    (continuous_snd.comp continuous_fst).comp_continuousOn hFc,
    fun τ hτ p hp v hv ↦ ⟨?_, congrArg (D.B j).read (hw τ hτ p hp v hv).1,
      (hw τ hτ p hp v hv).2, congrArg (D.B j).read (hpair (τ, p, v) ⟨hτ, hp, hv⟩).2.2⟩,
    fun p hp v hv ↦ by simp only [hF0 p hp v hv], hh0,
    fun τ hτ p hp q hq ↦ ?_, hexit⟩
  · rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [D.boxPieces_of_nonpos le_rfl]
      exact ⟨v, hv, mem_univ _, by simp only [hF0 p hp v hv]⟩
    · obtain ⟨w, hw, hseg, hFq⟩ := hFpos τ ⟨hτ0, hτ.2⟩ p hp v hv
      rw [D.boxPieces_of_pos hτ0, D.mem_segmentPieces]
      exact ⟨w, hw, hseg, mem_univ _, by simp only [hFq]⟩
  · rw [D.boxPieces_of_pos hτ.1, D.mem_segmentPieces] at hq
    obtain ⟨w, hw, hseg, -, rfl⟩ := hq
    obtain ⟨v, hv, hFq⟩ := hsurj τ hτ p hp w hw hseg
    exact ⟨v, hv, by simp only [hFq]⟩

end BoxChainData

end SymplecticGeometry

end

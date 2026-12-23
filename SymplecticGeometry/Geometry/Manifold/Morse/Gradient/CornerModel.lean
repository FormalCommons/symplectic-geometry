/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Dynamics.Flow.Stable
import SymplecticGeometry.Analysis.SpecialFunctions.Log.ContinuousOn

/-!
# Glued chains through several boxes

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of a `C²`
function `f` on a compact boundaryless manifold, and `c₀, c₁, …` critical points of `f`, with a
box chart `B j` (`SymplecticGeometry.NegGradientBoxChart`) at `c (j + 1)` for each `j`, a map
`Φ j` reading the flow in that box, and entrance and exit discs `γ j`, `η j` of the box. This
file defines the chains that one glues through the first `k` boxes: a point `x₀` and, for each
`j < k`, a piece of box `j`, an orbit segment of `Φ j` in the box of box time `t j` from the
entrance disc, read on `M` through the chart, whose entrance point is the image under `φ (T j)`
of the exit point of box `j - 1`, or of `x₀` for `j = 0`. The transition times `T j` are fixed.
The exit point of each piece is free in its box; only the last piece of a chain that is closed
off ends on the exit disc of its box, and is then a one-box glued pair
(`SymplecticGeometry.boxGluingPairs`). The glued chains with transit times in `I` on the level
`a` are the closed chains whose point `x₀` lies on `{f = a}` and in the unstable set of `c₀`, and
whose last point lies in the stable set of `c (k + 1)`.

The chains are defined by one recursion on `k`, over a family of sets of pieces for each box
(`SymplecticGeometry.BoxChainData.pieceChains`), so that a chain through `k + 1` boxes is a chain
through the first `k` boxes followed by one piece at the last box: this is the step of the
induction on `k` that glues through several boxes. Along a chain with box times `≥ 0`, when each
`Φ j` reads the flow `φ` forward in its box (`SymplecticGeometry.BoxChainData.ReadsFlow`), every
point is on the orbit of `x₀`, and the chain is determined by `x₀` and its box times; so
injectivity of the gluing comes from the chain, as `φ` is a flow.

For the step from `k` to `k + 1` boxes the file also defines chains with box parameters
`τ j ≥ 0` in place of box times: box `j` is crossed in box time `-Real.log (τ j)` when
`τ j > 0`, and carries a broken pair, from the stable factor to the unstable factor, when
`τ j = 0`, as in the gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`. Their entrance discs
may change with the chain through the earlier boxes and with `τ j`, as the discs of
`SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow` do.

The shape of the chains follows Tau Ceti's model of the gluing through two boxes,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti.Analysis.Calculus.Morse.Gluing.Corner`), where the exits of the first box, in a family
of exit directions rather than on a fixed disc, are carried into the second box by a transition
map and glued there again, and only the second box has a fixed exit disc. A fixed exit disc at
every box would determine a chain by its discs and box times, and the chains near a broken one
could not fill a neighbourhood of it in the corner model once `k ≥ 2`.

## Main definitions

* `SymplecticGeometry.BoxChainData`: the critical points, box charts, readings of the flow,
  radii, discs and transition times along which one glues.
* `SymplecticGeometry.BoxChainData.chainEnd`: the last point of a chain.
* `SymplecticGeometry.BoxChainData.Chains`: the type `M × (Fin n → ℝ) × (Fin n → M × M)` of
  chains through `n` boxes with their box parameters.
* `SymplecticGeometry.BoxChainData.ReadsFlow`: each `Φ j` reads the flow forward in box `j`,
  through the point `SymplecticGeometry.NegGradientBoxChart.read` that the box chart reads.
* `SymplecticGeometry.BoxChainData.exitGraph`: the exit disc of a box, in box coordinates.
* `SymplecticGeometry.BoxChainData.segmentPieces`: the pairs of points that a box reads as the
  ends of an orbit segment of a given box time from the entrance disc, with exits in a given
  set.
* `SymplecticGeometry.BoxChainData.pieceChains`: the chains through `k` boxes along a family of
  sets of pieces, with parameters in `I`, without conditions at their two ends, and
  `SymplecticGeometry.BoxChainData.closedChains`: those whose last piece lies in a second family.
* `SymplecticGeometry.BoxChainData.linkedChains`: the chains whose pieces are orbit segments of
  box times in `I`, with free exits.
* `SymplecticGeometry.BoxChainData.gluedChains`: those whose last piece ends on the exit disc,
  that start on a level in the unstable set of `c₀` and end in the stable set of `c (k + 1)`.
* `SymplecticGeometry.BoxChainData.boxPieces`: the pieces of a box with a parameter `τ > 0`, and
  its broken pairs for `τ ≤ 0`.
* `SymplecticGeometry.BoxChainData.paramChains`: the chains through `k` boxes with box
  parameters in `I`, along a family of entrance discs, and
  `SymplecticGeometry.BoxChainData.closedParamChains`: those whose last piece ends on the exit
  disc.

## Main results

* `SymplecticGeometry.BoxChainData.mem_pieceChains_iff`: membership in the chains, box by box.
* `SymplecticGeometry.BoxChainData.mem_pieceChains_snoc`,
  `SymplecticGeometry.BoxChainData.mem_closedChains_snoc`,
  `SymplecticGeometry.BoxChainData.mem_gluedChains_snoc`: the step from `k` to `k + 1` boxes.
* `SymplecticGeometry.BoxChainData.mem_gluedChains_zero`: for `k = 0` the glued chains are the
  points of the level `a` on orbits from `c₀` to `c₁`.
* `SymplecticGeometry.BoxChainData.chainEnd_eq_negGradientFlow`: the last point of a chain is
  on the orbit of its first point, after the sum of its transition and box times, and
  `SymplecticGeometry.BoxChainData.exists_eq_negGradientFlow_of_mem_linkedChains`: so is each of
  its points.
* `SymplecticGeometry.BoxChainData.eq_of_mem_pieceChains`: a chain is determined by its first
  point, its parameters and some of its exit points when each piece is determined by its
  entrance point and these, and so
  `SymplecticGeometry.BoxChainData.eq_of_mem_linkedChains`: a chain is determined by its first
  point and its box times.
* `SymplecticGeometry.BoxChainData.chainEnd_init_eq_of_mem_pieceChains_succ`: two chains whose
  last pieces enter box `k` at the same point have the same end after their first `k` pieces.
* `SymplecticGeometry.BoxChainData.mem_paramChains_const_iff`: with positive parameters and fixed
  discs, the chains with box parameters are those of `linkedChains`.
* `SymplecticGeometry.BoxChainData.mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`,
  `SymplecticGeometry.BoxChainData.mem_stableSet_and_mem_unstableSet_of_mem_paramChains`,
  `SymplecticGeometry.BoxChainData.apply_last_eq_of_mem_closedParamChains`,
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_closedParamChains`:
  a box with parameter `0` is broken at its critical point, and the last box of a closed chain
  with a positive parameter is not;
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces`,
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_paramChains`: nor
  is any box with a positive parameter, when the flow is read in the boxes, each box is read
  injectively and its entrance disc misses the critical point;
  `SymplecticGeometry.BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`,
  `BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains`,
  `BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last`:
  so a parameter in `[0, 1]` vanishes exactly when its box is broken.
* `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains`: a chain with box parameters is
  determined by its first point, its parameters and its exit points at the boxes with
  parameter `0`.
  `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains_of_chainEnd_eq`: backwards, by its
  parameters, its last point and its entrance points at the boxes with parameter `0`.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces`: the pieces of one box that
  end on its exit disc, chosen continuously in its parameter and along a continuous family of
  entrance discs, read on `M`, and
  `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ`: the pieces of one box
  with free exit, chosen continuously in its parameter, the entrance disc and the exit point,
  with a continuous entrance coordinate,
  and all of them for a positive parameter, with exit graphs that are flat near parameter `0`
  and jointly continuous, as `CornerStep.lean` takes them;
  `SymplecticGeometry.BoxChainData.exists_negGradientFlow_eq_read_of_mem_segmentPieces`: along a
  piece, the flow on `M` stays in the chart and is read from the orbit in the box, when each
  `Φ j` reads the flow in its box, and
  `SymplecticGeometry.BoxChainData.exists_negGradientFlow_eq_read_of_image_eq_boxExits`: each
  point of an exit graph is the end of such a segment, as `CornerStep.lean` takes them.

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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- The data along which one glues orbits of the negative gradient flow through several boxes:
critical points `c j`, a box chart `B j` at `c (j + 1)` with a map `Φ j` on
`(B j).stable × (B j).unstable` (meant to read the flow in the box), the box radius `r j` and the
radii `ρ₀ j`, `ρ₀' j` of the entrance disc `γ j` and of the exit disc `η j`, and the time `T j`
of the transition into box `j`. -/
structure BoxChainData (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) where
  /-- The critical points; box `j` sits at `c (j + 1)`. -/
  c : ℕ → M
  /-- The box chart of box `j`. -/
  B : ∀ j, NegGradientBoxChart g hf (c (j + 1))
  /-- The flow read in box `j`. -/
  Φ : ∀ j, ℝ → (B j).stable × (B j).unstable → (B j).stable × (B j).unstable
  /-- The radius of box `j`. -/
  r : ℕ → ℝ
  /-- The radius of the entrance disc of box `j`. -/
  ρ₀ : ℕ → ℝ
  /-- The radius of the exit disc of box `j`. -/
  ρ₀' : ℕ → ℝ
  /-- The entrance disc of box `j`, a graph over the unstable factor. -/
  γ : ∀ j, (B j).unstable → (B j).stable
  /-- The exit disc of box `j`, a graph over the stable factor. -/
  η : ∀ j, (B j).stable → (B j).unstable
  /-- The time of the transition into box `j`: from the first point for `j = 0`, from the exit of
  box `j - 1` otherwise. -/
  T : ℕ → ℝ

namespace BoxChainData

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)

/-- The data `D` with the entrance radius `ρ₀ j`, the radius `r j` and the transition time `T j`
of box `j` replaced by `ρ`, `r` and `T`, and every other field kept. It is reducible and exposed,
as statements about it apply its fields to data whose types mention `D.B j`, which must be the
types over `(D.updateBox j ρ r T).B j`. -/
@[expose, reducible] def updateBox (j : ℕ) (ρ r T : ℝ) : BoxChainData g hf :=
  { D with
    ρ₀ := Function.update D.ρ₀ j ρ
    r := Function.update D.r j r
    T := Function.update D.T j T }

@[simp]
theorem ρ₀_updateBox (j : ℕ) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).ρ₀ = Function.update D.ρ₀ j ρ :=
  rfl

@[simp]
theorem r_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).r = Function.update D.r j r :=
  rfl

@[simp]
theorem T_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).T = Function.update D.T j T :=
  rfl

theorem ρ₀_updateBox_self (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).ρ₀ j = ρ :=
  Function.update_self _ _ _

theorem ρ₀_updateBox_of_ne {i j : ℕ} (hij : i ≠ j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).ρ₀ i = D.ρ₀ i :=
  Function.update_of_ne hij _ _

theorem r_updateBox_self (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).r j = r :=
  Function.update_self _ _ _

theorem r_updateBox_of_ne {i j : ℕ} (hij : i ≠ j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).r i = D.r i :=
  Function.update_of_ne hij _ _

theorem T_updateBox_self (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).T j = T :=
  Function.update_self _ _ _

theorem T_updateBox_of_ne {i j : ℕ} (hij : i ≠ j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).T i = D.T i :=
  Function.update_of_ne hij _ _

@[simp]
theorem c_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).c = D.c :=
  rfl

@[simp]
theorem B_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).B = D.B :=
  rfl

@[simp]
theorem Φ_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).Φ = D.Φ :=
  rfl

@[simp]
theorem ρ₀'_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).ρ₀' = D.ρ₀' :=
  rfl

@[simp]
theorem γ_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).γ = D.γ :=
  rfl

@[simp]
theorem η_updateBox (j : ℕ) (ρ r T : ℝ) : (D.updateBox j ρ r T).η = D.η :=
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The last point of a chain `(x₀, p)` through `k` boxes: `x₀` if `k = 0`, and the exit point of
the last box otherwise. -/
def chainEnd (x₀ : M) : {k : ℕ} → (Fin k → M × M) → M
  | 0, _ => x₀
  | k + 1, p => (p (Fin.last k)).2

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
@[simp]
theorem chainEnd_zero (x₀ : M) (p : Fin 0 → M × M) : chainEnd x₀ p = x₀ := (rfl)

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
@[simp]
theorem chainEnd_succ (x₀ : M) {k : ℕ} (p : Fin (k + 1) → M × M) :
    chainEnd x₀ p = (p (Fin.last k)).2 := (rfl)

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
theorem chainEnd_snoc (x₀ : M) {k : ℕ} (p : Fin k → M × M) (q : M × M) :
    chainEnd x₀ (Fin.snoc p q : Fin (k + 1) → M × M) = q.2 := by
  rw [chainEnd_succ, Fin.snoc_last]

variable (M) in
/-- A chain through `n` boxes together with its box parameters: its first point `x₀`, the box
parameters `τ j`, and the entrance and exit points of its pieces. The chains of
`BoxChainData.paramChains` are sets of these. -/
abbrev Chains (n : ℕ) : Type _ := M × (Fin n → ℝ) × (Fin n → M × M)

/-- The exit disc of box `j` in box coordinates: the graph of `η j` over the ball of radius
`ρ₀' j` of the stable factor. -/
noncomputable def exitGraph (j : ℕ) : Set ((D.B j).stable × (D.B j).unstable) :=
  (closedBall 0 (D.ρ₀' j)).graphOn (D.η j)

theorem mem_exitGraph {j : ℕ} {y : (D.B j).stable × (D.B j).unstable} :
    y ∈ D.exitGraph j ↔ y.1 ∈ closedBall 0 (D.ρ₀' j) ∧ y.2 = D.η j y.1 :=
  mem_graphOn.trans (and_congr_right fun _ ↦ eq_comm)

/-- The pieces of box `j` of box time `t` along the entrance disc `γ'` with exits in `X`: the
orbit segments `SymplecticGeometry.boxSegmentPairs` of `Φ j` through the closed box of radius
`r j`, from `(γ' w, w)` with `w` in the ball of radius `ρ₀ j`, of transit time `t` and with exit
in `X`, read on `M` through the box chart (`BoxChainData.mem_segmentPieces`). For `X = univ` the
exit point is free in the box; for `X = D.exitGraph j` it lies on the exit disc `η j`, and these
pieces are the one-box glued pairs `SymplecticGeometry.boxGluingPairs` read on `M`
(`BoxChainData.mem_segmentPieces_exitGraph`). -/
def segmentPieces (j : ℕ) (γ' : (D.B j).unstable → (D.B j).stable)
    (X : Set ((D.B j).stable × (D.B j).unstable)) (t : ℝ) : Set (M × M) :=
  {q | ∃ y ∈ boxSegmentPairs (D.Φ j) (D.r j) (D.ρ₀ j) {t} γ' X,
    q = ((D.B j).read y.1, (D.B j).read y.2)}

theorem segmentPieces_def (j : ℕ) (γ' : (D.B j).unstable → (D.B j).stable)
    (X : Set ((D.B j).stable × (D.B j).unstable)) (t : ℝ) :
    D.segmentPieces j γ' X t = {q | ∃ y ∈ boxSegmentPairs (D.Φ j) (D.r j) (D.ρ₀ j) {t} γ' X,
      q = ((D.B j).read y.1, (D.B j).read y.2)} :=
  (rfl)

theorem mem_segmentPieces {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {t : ℝ} {q : M × M} :
    q ∈ D.segmentPieces j γ' X t ↔ ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (∀ u ∈ Icc 0 t, D.Φ j u (γ' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) ∧
        D.Φ j t (γ' w, w) ∈ X ∧
          q = ((D.B j).read (γ' w, w), (D.B j).read (D.Φ j t (γ' w, w))) := by
  simp only [segmentPieces_def, mem_ofPred_eq, mem_boxSegmentPairs]
  constructor
  · rintro ⟨_, ⟨_, rfl, w, hw, hseg, hX, rfl⟩, rfl⟩
    exact ⟨w, hw, hseg, hX, rfl⟩
  · rintro ⟨w, hw, hseg, hX, rfl⟩
    exact ⟨_, ⟨t, rfl, w, hw, hseg, hX, rfl⟩, rfl⟩

/-- The pieces of a box are monotone in the set of exits. -/
theorem segmentPieces_mono {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable}
    {X Y : Set ((D.B j).stable × (D.B j).unstable)} (hXY : X ⊆ Y) (t : ℝ) :
    D.segmentPieces j γ' X t ⊆ D.segmentPieces j γ' Y t := by
  intro q hq
  rw [segmentPieces_def, mem_ofPred_eq] at hq ⊢
  obtain ⟨y, hy, rfl⟩ := hq
  exact ⟨y, boxSegmentPairs_mono subset_rfl γ' hXY hy, rfl⟩

/-- The pieces of box `j` that end on the exit disc are the one-box glued pairs of box `j`
(`SymplecticGeometry.boxGluingPairs`), read on `M`. -/
theorem mem_segmentPieces_exitGraph {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable} {t : ℝ}
    {q : M × M} :
    q ∈ D.segmentPieces j γ' (D.exitGraph j) t ↔
      ∃ y ∈ boxGluingPairs (D.Φ j) (D.r j) (D.ρ₀ j) (D.ρ₀' j) {t} γ' (D.η j),
        q = ((D.B j).read y.1, (D.B j).read y.2) := by
  rw [segmentPieces_def, exitGraph, ← boxGluingPairs_def, mem_ofPred_eq]

/-- The chains through the first `k` boxes along the piece sets `P` with parameters in `I`:
triples `(x₀, τ, p)` of a point `x₀`, parameters `τ j ∈ I` and, for each box `j < k`, a pair
`p j ∈ P j x₀ τ' p' (τ j)` of an entrance and an exit point, where `(x₀, τ', p')` is the chain
through the first `j` boxes, whose entrance point is the image under
`negGradientFlow g hf (T j)` of the last point of that chain. No condition is put on `x₀` and on
the last point. The chains of `BoxChainData.linkedChains` and of `BoxChainData.paramChains` are
the instances of this recursion. -/
def pieceChains (P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M))
    (I : Set ℝ) : (k : ℕ) → Set (Chains M k)
  | 0 => univ
  | k + 1 => {x | (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ pieceChains P I k ∧
      x.2.1 (Fin.last k) ∈ I ∧
      x.2.2 (Fin.last k) ∈ P k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) ∧
      (x.2.2 (Fin.last k)).1 = negGradientFlow g hf (D.T k) (chainEnd x.1 (Fin.init x.2.2))}

variable {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
@[simp]
theorem mem_pieceChains_zero {I : Set ℝ} (x : Chains M 0) :
    x ∈ D.pieceChains P I 0 :=
  mem_univ x

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chains through `k + 1` boxes, unfolded once. -/
theorem mem_pieceChains_succ {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} :
    x ∈ D.pieceChains P I (k + 1) ↔ (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ D.pieceChains P I k ∧
      x.2.1 (Fin.last k) ∈ I ∧
      x.2.2 (Fin.last k) ∈ P k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) ∧
      (x.2.2 (Fin.last k)).1 = negGradientFlow g hf (D.T k) (chainEnd x.1 (Fin.init x.2.2)) :=
  Iff.rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The step from `k` to `k + 1` boxes.** A chain through `k + 1` boxes is a chain
`(x₀, τ, p)` through the first `k` boxes followed by a piece `q ∈ P k x₀ τ p s` of box `k`, with
parameter `s ∈ I`, whose entrance point is the image under the transition
`negGradientFlow g hf (T k)` of the last point of the shorter chain. -/
theorem mem_pieceChains_snoc {I : Set ℝ} {k : ℕ} {x₀ : M} {τ : Fin k → ℝ} {s : ℝ}
    {p : Fin k → M × M} {q : M × M} :
    (x₀, (Fin.snoc τ s : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
        D.pieceChains P I (k + 1) ↔
      (x₀, τ, p) ∈ D.pieceChains P I k ∧ s ∈ I ∧ q ∈ P k x₀ τ p s ∧
        q.1 = negGradientFlow g hf (D.T k) (chainEnd x₀ p) := by
  simp only [mem_pieceChains_succ, Fin.init_snoc, Fin.snoc_last]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A chain through the first `k + 1` boxes restricts to one through the first `k` boxes. -/
theorem init_mem_pieceChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.pieceChains P I (k + 1)) :
    (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ D.pieceChains P I k :=
  hx.1

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Membership in the chains, box by box.** `(x₀, τ, p)` is a chain through `k` boxes along
`P` with parameters in `I` exactly when, for each `j < k`, `τ j ∈ I`, `p j` lies in the piece set
that `P j` gives for the chain through the first `j` boxes and the parameter `τ j`, and the
entrance point of `p j` is the image under `negGradientFlow g hf (T j)` of the last point of
that chain. -/
theorem mem_pieceChains_iff {I : Set ℝ} :
    ∀ {k : ℕ} {x : Chains M k}, x ∈ D.pieceChains P I k ↔
      ∀ j : Fin k, x.2.1 j ∈ I ∧
        x.2.2 j ∈ P j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
          (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) ∧
        (x.2.2 j).1 = negGradientFlow g hf (D.T j)
          (chainEnd x.1 fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i))
  | 0, x => by simp
  | k + 1, x => by
    rw [mem_pieceChains_succ, mem_pieceChains_iff, Fin.forall_fin_succ']
    -- The two sides agree up to `Fin.init q j = q j.castSucc` and
    -- `Fin.castSucc (Fin.castLE _ i) = Fin.castLE _ i`, which hold by definition.
    exact Iff.rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chains are monotone in the set of parameters. -/
theorem pieceChains_mono {I J : Set ℝ} (hIJ : I ⊆ J) :
    ∀ k, D.pieceChains P I k ⊆ D.pieceChains P J k
  | 0 => fun _ _ ↦ mem_univ _
  | k + 1 => fun _ hx ↦
    ⟨pieceChains_mono hIJ k hx.1, hIJ hx.2.1, hx.2.2.1, hx.2.2.2⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A chain with parameters in `I` whose parameters all lie in `J` is a chain with parameters
in `J`. -/
theorem mem_pieceChains_of_forall_mem {I J : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.pieceChains P I k)
    (hJ : ∀ j, x.2.1 j ∈ J) : x ∈ D.pieceChains P J k :=
  D.mem_pieceChains_iff.2 fun j ↦ ⟨hJ j, (D.mem_pieceChains_iff.1 hx j).2⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **A chain is determined by its first point, its parameters and some of its exit points** if
each piece is: let `R j s` be a relation between exit points of box `j` for the parameter `s`
such that two pieces of box `j` in the same piece set `P j x₀ τ p s`, with `s ∈ I`, that have the
same entrance point and related exit points are equal. Then two chains along `P` through `k`
boxes with the same first point and the same parameters, whose exit points at each box `j` are
related by `R j (τ j)`, are equal. For `R` always true, this says that a chain is determined by
its first point and its parameters when each piece is determined by its entrance point. -/
theorem eq_of_mem_pieceChains {I : Set ℝ} {R : ℕ → ℝ → M → M → Prop}
    (hP : ∀ j x₀ τ p s, s ∈ I → ∀ q ∈ P j x₀ τ p s, ∀ q' ∈ P j x₀ τ p s, q.1 = q'.1 →
      R j s q.2 q'.2 → q = q') :
    ∀ {k : ℕ} {x x' : Chains M k},
      x ∈ D.pieceChains P I k → x' ∈ D.pieceChains P I k → x.1 = x'.1 → x.2.1 = x'.2.1 →
        (∀ j : Fin k, R j (x.2.1 j) (x.2.2 j).2 (x'.2.2 j).2) → x = x'
  | 0, x, x', _, _, h₁, h₂, _ => Prod.ext h₁ (Prod.ext h₂ (funext fun j ↦ j.elim0))
  | k + 1, x, x', hx, hx', h₁, h₂, hR => by
    have hinit := eq_of_mem_pieceChains hP hx.1 hx'.1 h₁ (by rw [h₂])
      fun j ↦ hR (Fin.castSucc j)
    simp only [Prod.mk.injEq] at hinit
    obtain ⟨-, hs, hq, hfst⟩ := hx
    obtain ⟨-, -, hq', hfst'⟩ := hx'
    rw [← h₂, ← h₁, ← hinit.2.2] at hq'
    rw [← h₁, ← hinit.2.2] at hfst'
    have hlast := hP _ _ _ _ _ hs _ hq _ hq' (hfst.trans hfst'.symm) (hR (Fin.last k))
    refine Prod.ext h₁ (Prod.ext h₂ ?_)
    rw [← Fin.snoc_init_self x.2.2, ← Fin.snoc_init_self x'.2.2, hinit.2.2, hlast]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Equal entrance points into box `k` give equal ends of the first `k` pieces.** Two chains
through `k + 1` boxes along any piece sets (`BoxChainData.pieceChains`) whose last pieces enter
box `k` at the same point have the same last point after their first `k` pieces: each entrance
point is the image of that point under the flow for the transition time `D.T k`, and the flow is
injective. -/
theorem chainEnd_init_eq_of_mem_pieceChains_succ {I : Set ℝ} {k : ℕ}
    {x x' : Chains M (k + 1)} (hx : x ∈ D.pieceChains P I (k + 1))
    (hx' : x' ∈ D.pieceChains P I (k + 1))
    (he : (x.2.2 (Fin.last k)).1 = (x'.2.2 (Fin.last k)).1) :
    chainEnd x.1 (Fin.init x.2.2) = chainEnd x'.1 (Fin.init x'.2.2) := by
  rw [(D.mem_pieceChains_succ.1 hx).2.2.2, (D.mem_pieceChains_succ.1 hx').2.2.2] at he
  exact ((negGradientFlow g hf).toHomeomorph _).injective
    (by simpa only [Flow.toHomeomorph_apply] using he)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **A chain is determined by its parameters, its last point and some of its entrance points**
if each piece is determined by its exit point: let `R j s` be a relation between entrance points
of box `j` for the parameter `s` such that, for `s ∈ I`, two pieces of box `j` for the parameter
`s`, in the piece sets that `P j` gives for any two chains through the first `j` boxes, that have
the same exit point and related entrance points have the same entrance point. Then two chains
along `P` through `k` boxes with the same parameters and the same last point (`chainEnd`), whose
entrance points at each box `j` are related by `R j (τ j)`, are equal: going back from the last
box, the entrance point of each piece is determined by its exit point, and the last point of the
shorter chain by that entrance point, since the transition `negGradientFlow g hf (T j)` is
injective. For `k = 0` the last point is the first point. -/
theorem eq_of_mem_pieceChains_of_chainEnd_eq {I : Set ℝ} {R : ℕ → ℝ → M → M → Prop}
    (hP : ∀ j x₀ τ p x₀' τ' p' s, s ∈ I → ∀ q ∈ P j x₀ τ p s, ∀ q' ∈ P j x₀' τ' p' s,
      q.2 = q'.2 → R j s q.1 q'.1 → q.1 = q'.1) :
    ∀ {k : ℕ} {x x' : Chains M k},
      x ∈ D.pieceChains P I k → x' ∈ D.pieceChains P I k → x.2.1 = x'.2.1 →
        chainEnd x.1 x.2.2 = chainEnd x'.1 x'.2.2 →
        (∀ j : Fin k, R j (x.2.1 j) (x.2.2 j).1 (x'.2.2 j).1) → x = x'
  | 0, x, x', _, _, h₂, hend, _ =>
    Prod.ext (by simpa only [chainEnd_zero] using hend) (Prod.ext h₂ (funext fun j ↦ j.elim0))
  | k + 1, x, x', hx, hx', h₂, hend, hR => by
    rw [chainEnd_succ, chainEnd_succ] at hend
    obtain ⟨hinit, hs, hq, -⟩ := D.mem_pieceChains_succ.1 hx
    obtain ⟨hinit', -, hq', -⟩ := D.mem_pieceChains_succ.1 hx'
    rw [← h₂] at hq'
    have hlast := hP _ _ _ _ _ _ _ _ hs _ hq _ hq' hend (hR (Fin.last k))
    have h := eq_of_mem_pieceChains_of_chainEnd_eq hP hinit hinit' (by rw [h₂])
      (D.chainEnd_init_eq_of_mem_pieceChains_succ hx hx' hlast)
      fun j ↦ hR (Fin.castSucc j)
    simp only [Prod.mk.injEq] at h
    refine Prod.ext h.1 (Prod.ext h₂ ?_)
    rw [← Fin.snoc_init_self x.2.2, ← Fin.snoc_init_self x'.2.2, h.2.2]
    exact congrArg _ (Prod.ext hlast hend)

/-- The chains through `k` boxes along `P` closed off by `P'`: the chains of
`BoxChainData.pieceChains` along `P` whose piece of the last box `k - 1`, for `k ≥ 1`, lies also in
the piece set that `P' (k - 1)` gives for the chain through the first `k - 1` boxes and the last
parameter. With `P'` the pieces that end on the exit disc of their box, this puts the exit disc
only at the last box of the chain (`BoxChainData.gluedChains`,
`BoxChainData.closedParamChains`). -/
def closedChains (P P' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M))
    (I : Set ℝ) : (k : ℕ) → Set (Chains M k)
  | 0 => univ
  | k + 1 => {x | x ∈ D.pieceChains P I (k + 1) ∧
      x.2.2 (Fin.last k) ∈ P' k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k))}

variable {P' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
@[simp]
theorem mem_closedChains_zero {I : Set ℝ} (x : Chains M 0) :
    x ∈ D.closedChains P P' I 0 :=
  mem_univ x

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A chain through `k + 1` boxes is closed off by `P'` when it is a chain along `P` whose last
piece also lies in the piece set that `P' k` gives for the chain through the first `k` boxes and
the last parameter. -/
theorem mem_closedChains_succ {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} :
    x ∈ D.closedChains P P' I (k + 1) ↔ x ∈ D.pieceChains P I (k + 1) ∧
      x.2.2 (Fin.last k) ∈ P' k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) :=
  Iff.rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A closed chain is a chain. -/
theorem mem_pieceChains_of_mem_closedChains {I : Set ℝ} :
    ∀ {k : ℕ} {x : Chains M k}, x ∈ D.closedChains P P' I k →
      x ∈ D.pieceChains P I k
  | 0, x, _ => mem_univ x
  | _ + 1, _, hx => (D.mem_closedChains_succ.1 hx).1

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The step from `k` to `k + 1` boxes, for closed chains.** A chain through `k + 1` boxes
closed off by `P'` is a chain `(x₀, τ, p)` through the first `k` boxes along `P`, not closed off,
followed by a piece `q` of box `k` in both `P k x₀ τ p s` and `P' k x₀ τ p s`, with `s ∈ I`, whose
entrance point is the image under the transition of the last point of the shorter chain. -/
theorem mem_closedChains_snoc {I : Set ℝ} {k : ℕ} {x₀ : M} {τ : Fin k → ℝ} {s : ℝ}
    {p : Fin k → M × M} {q : M × M} :
    (x₀, (Fin.snoc τ s : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
        D.closedChains P P' I (k + 1) ↔
      (x₀, τ, p) ∈ D.pieceChains P I k ∧ s ∈ I ∧ q ∈ P k x₀ τ p s ∧ q ∈ P' k x₀ τ p s ∧
        q.1 = negGradientFlow g hf (D.T k) (chainEnd x₀ p) := by
  simp only [mem_closedChains_succ, mem_pieceChains_snoc, Fin.init_snoc, Fin.snoc_last]
  tauto

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The closed chains are monotone in the set of parameters. -/
theorem closedChains_mono {I J : Set ℝ} (hIJ : I ⊆ J) :
    ∀ k, D.closedChains P P' I k ⊆ D.closedChains P P' J k
  | 0 => fun _ _ ↦ mem_univ _
  | k + 1 => fun _ hx ↦
    let hx := D.mem_closedChains_succ.1 hx
    D.mem_closedChains_succ.2 ⟨D.pieceChains_mono hIJ (k + 1) hx.1, hx.2⟩

/-- The chains through the first `k` boxes with box times in `I`: the chains of
`BoxChainData.pieceChains` whose piece of box `j` is an orbit segment in box `j` of box time
`t j` from the entrance disc `γ j` (`BoxChainData.segmentPieces`), with its exit point free in
the box. -/
abbrev linkedChains (I : Set ℝ) (k : ℕ) : Set (Chains M k) :=
  D.pieceChains (fun j _ _ _ t ↦ D.segmentPieces j (D.γ j) univ t) I k

/-- The glued chains through the first `k` boxes with box times in `I` on the level `a`: the
chains `(x₀, t, p)` of `linkedChains` whose last piece, for `k ≥ 1`, ends on the exit disc `η`
of its box (`BoxChainData.closedChains`), with `f x₀ = a` and `x₀` in the unstable set of `c 0`,
and whose last point lies in the stable set of `c (k + 1)`. -/
def gluedChains (I : Set ℝ) (a : ℝ) (k : ℕ) : Set (Chains M k) :=
  {x | x ∈ D.closedChains (fun j _ _ _ t ↦ D.segmentPieces j (D.γ j) univ t)
      (fun j _ _ _ t ↦ D.segmentPieces j (D.γ j) (D.exitGraph j) t) I k ∧ f x.1 = a ∧
    x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∧
    chainEnd x.1 x.2.2 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1))}

theorem mem_gluedChains_iff {I : Set ℝ} {a : ℝ} {k : ℕ}
    {x : Chains M k} :
    x ∈ D.gluedChains I a k ↔
      x ∈ D.closedChains (fun j _ _ _ t ↦ D.segmentPieces j (D.γ j) univ t)
        (fun j _ _ _ t ↦ D.segmentPieces j (D.γ j) (D.exitGraph j) t) I k ∧ f x.1 = a ∧
      x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∧
      chainEnd x.1 x.2.2 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) :=
  Iff.rfl

/-- A glued chain is a chain of `linkedChains`. -/
theorem mem_linkedChains_of_mem_gluedChains {I : Set ℝ} {a : ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.gluedChains I a k) :
    x ∈ D.linkedChains I k :=
  D.mem_pieceChains_of_mem_closedChains hx.1

/-- The glued chains are monotone in the set of box times. -/
theorem gluedChains_mono {I J : Set ℝ} (hIJ : I ⊆ J) (a : ℝ) (k : ℕ) :
    D.gluedChains I a k ⊆ D.gluedChains J a k :=
  fun _ hx ↦ ⟨D.closedChains_mono hIJ k hx.1, hx.2⟩

/-- **No box.** The glued chains through no box are the points of the level `a` on orbits from
`c 0` to `c 1`. -/
@[simp]
theorem mem_gluedChains_zero {I : Set ℝ} {a : ℝ} {x : Chains M 0} :
    x ∈ D.gluedChains I a 0 ↔ f x.1 = a ∧
      x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∩
        (negGradientFlow g hf).stableSet (D.c 1) := by
  simp [mem_gluedChains_iff]

/-- **The step from `k` to `k + 1` boxes, for glued chains.** A glued chain through `k + 1` boxes
is a chain of `linkedChains` through the first `k` boxes, its last exit free, that starts on the
level `a` in the unstable set of `c 0`, followed by a glued pair of box `k` whose entrance point
is the image of the last point of the shorter chain under the transition, and whose exit point
lies on the exit disc `η k` and in the stable set of `c (k + 2)`. -/
theorem mem_gluedChains_snoc {I : Set ℝ} {a : ℝ} {k : ℕ} {x₀ : M} {t : Fin k → ℝ} {s : ℝ}
    {p : Fin k → M × M} {q : M × M} :
    (x₀, (Fin.snoc t s : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
        D.gluedChains I a (k + 1) ↔
      ((x₀, t, p) ∈ D.linkedChains I k ∧ f x₀ = a ∧
        x₀ ∈ (negGradientFlow g hf).unstableSet (D.c 0)) ∧ s ∈ I ∧
        (∃ y ∈ boxGluingPairs (D.Φ k) (D.r k) (D.ρ₀ k) (D.ρ₀' k) {s} (D.γ k) (D.η k),
          q = ((D.B k).read y.1, (D.B k).read y.2)) ∧
        q.1 = negGradientFlow g hf (D.T k) (chainEnd x₀ p) ∧
        q.2 ∈ (negGradientFlow g hf).stableSet (D.c (k + 2)) := by
  have hsub := D.segmentPieces_mono (γ' := D.γ k) (subset_univ (D.exitGraph k)) s
  simp only [mem_gluedChains_iff, mem_closedChains_snoc, ← mem_segmentPieces_exitGraph,
    chainEnd_snoc]
  constructor
  · rintro ⟨⟨h₁, h₂, -, h₃, h₄⟩, h₅, h₆, h₇⟩
    exact ⟨⟨h₁, h₅, h₆⟩, h₂, h₃, h₄, h₇⟩
  · rintro ⟨⟨h₁, h₅, h₆⟩, h₂, h₃, h₄, h₇⟩
    exact ⟨⟨h₁, h₂, hsub h₃, h₃, h₄⟩, h₅, h₆, h₇⟩

/-- Each `Φ j` reads the negative gradient flow in box `j` forward in time: for `t ≥ 0` and `y`
whose orbit under `Φ j` stays in the closed box of radius `r j` over `[0, t]`, the flow for time
`t` sends the point that box `j` reads as `y` to the point that it reads as `Φ j t y`. Times
`t < 0` are left out: for them `[0, t]` is empty, and the condition on the orbit would be
void. -/
def ReadsFlow : Prop :=
  ∀ j t y, 0 ≤ t →
    (∀ u ∈ Icc 0 t, D.Φ j u y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) →
      negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (D.Φ j t y)

theorem readsFlow_def : D.ReadsFlow ↔ ∀ j t y, 0 ≤ t →
    (∀ u ∈ Icc 0 t, D.Φ j u y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) →
      negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (D.Φ j t y) :=
  Iff.rfl

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`),
then the exit point of a piece of box `j` of box time `t ≥ 0` is the image of its entrance point
under the flow for the time `t`. -/
theorem snd_eq_negGradientFlow_fst_of_mem_segmentPieces (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {t : ℝ} (ht : 0 ≤ t) {q : M × M} (hq : q ∈ D.segmentPieces j γ' X t) :
    q.2 = negGradientFlow g hf t q.1 := by
  obtain ⟨w, -, hseg, -, rfl⟩ := D.mem_segmentPieces.1 hq
  rw [hΦ j _ _ ht hseg]

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`)
and the chart of box `j` is defined on the box of radius `r j`, then along an orbit of `Φ j` that
stays in the box over `[0, t]`, the flow on `M` from the reading of its first point `y` is, at
every time `u ∈ [0, t]`, in the source of the chart and at the reading of `Φ j u y`. -/
theorem negGradientFlow_mem_source_and_eq_read (hΦ : D.ReadsFlow) {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {y : (D.B j).stable × (D.B j).unstable} {t : ℝ}
    (hseg : ∀ u ∈ Icc 0 t, D.Φ j u y ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    ∀ u ∈ Icc 0 t, negGradientFlow g hf u ((D.B j).read y) ∈ (D.B j).q.source ∧
      negGradientFlow g hf u ((D.B j).read y) = (D.B j).read (D.Φ j u y) := by
  intro u hu
  have hflow := hΦ j u y hu.1 fun u' hu' ↦ hseg u' ⟨hu'.1, hu'.2.trans hu.2⟩
  refine ⟨?_, hflow⟩
  rw [hflow]
  exact (D.B j).read_mem_source (hread (hseg u hu))

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`)
and the chart of box `j` is defined on the box of radius `r j`, then along a piece of box `j` of
box time `t`, from `(γ' w, w)`, the flow on `M` from its entrance point stays in the source of
the chart at every time `u ∈ [0, t]`, where it is the reading of `Φ j u (γ' w, w)`. This is
`BoxChainData.mem_segmentPieces` with these two facts added; at `u = t` the second one is
`BoxChainData.snd_eq_negGradientFlow_fst_of_mem_segmentPieces`. -/
theorem exists_negGradientFlow_eq_read_of_mem_segmentPieces (hΦ : D.ReadsFlow) {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {t : ℝ} {q : M × M} (hq : q ∈ D.segmentPieces j γ' X t) :
    ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (∀ u ∈ Icc 0 t, D.Φ j u (γ' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) ∧
        negGradientFlow g hf u ((D.B j).read (γ' w, w)) ∈ (D.B j).q.source ∧
        negGradientFlow g hf u ((D.B j).read (γ' w, w)) = (D.B j).read (D.Φ j u (γ' w, w))) ∧
      D.Φ j t (γ' w, w) ∈ X ∧
        q = ((D.B j).read (γ' w, w), (D.B j).read (D.Φ j t (γ' w, w))) := by
  obtain ⟨w, hw, hseg, hX, rfl⟩ := D.mem_segmentPieces.1 hq
  exact ⟨w, hw, fun u hu ↦ ⟨hseg u hu, D.negGradientFlow_mem_source_and_eq_read hΦ hread hseg u hu⟩,
    hX, rfl⟩

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`)
and the chart of box `j` is defined on the box of radius `r j`, then every exit `x` of an entrance
disc `γ'` of box `j` with box time `t ≥ 0` (`SymplecticGeometry.boxExits`) is reached from a point
`(γ' w, w)` of the disc, `‖w‖ ≤ ρ₀ j`, along which, at every time `u ∈ [0, t]`, the orbit of `Φ j`
is in the box and the flow on `M` from the reading of `(γ' w, w)` is in the source of the chart
and is the reading of `Φ j u (γ' w, w)`; at `u = t` the flow is at the reading of `x`. -/
theorem exists_negGradientFlow_eq_read_of_mem_boxExits (hΦ : D.ReadsFlow) {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {γ' : (D.B j).unstable → (D.B j).stable} {t : ℝ} (ht : 0 ≤ t)
    {x : (D.B j).stable × (D.B j).unstable} (hx : x ∈ boxExits (D.Φ j) (D.r j) (D.ρ₀ j) t γ') :
    ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (∀ u ∈ Icc 0 t, D.Φ j u (γ' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) ∧
        negGradientFlow g hf u ((D.B j).read (γ' w, w)) ∈ (D.B j).q.source ∧
        negGradientFlow g hf u ((D.B j).read (γ' w, w)) = (D.B j).read (D.Φ j u (γ' w, w))) ∧
      negGradientFlow g hf t ((D.B j).read (γ' w, w)) = (D.B j).read x := by
  obtain ⟨w, hw, hseg, rfl⟩ := mem_boxExits.1 hx
  have hflow := D.negGradientFlow_mem_source_and_eq_read hΦ hread hseg
  exact ⟨w, hw, fun u hu ↦ ⟨hseg u hu, hflow u hu⟩, (hflow t ⟨ht, le_rfl⟩).2⟩

/-- **The exits of a box as graphs, read on `M`.** Let each `Φ j` read the negative gradient flow
forward in box `j` (`BoxChainData.ReadsFlow`), let the chart of box `j` be defined on the box of
radius `r j`, and let `T ≥ 0`. Let `γ' p`, for `p` in a set `A`, be entrance discs of box `j`, and
let `h p τ` be maps whose graph over the ball of radius `r j` of the unstable factor is the set of
exits `boxExits (D.Φ j) (D.r j) (D.ρ₀ j) (-log τ) (γ' p)` for `p ∈ A` and `0 < τ ≤ e ^ (-T)`, as
the maps `h` of `BoxChainData.exists_continuousOn_mem_boxPieces_univ` are. Then for such `p` and
`τ` and every `v` in that ball, the point `(h p τ v, v)` is reached from a point `(γ' p w, w)` of
the entrance disc, `‖w‖ ≤ ρ₀ j`, along which, at every time `u ∈ [0, -log τ]`, the orbit of `Φ j`
is in the box and the flow on `M` from the reading of `(γ' p w, w)` is in the source of the chart
and is the reading of the orbit; at `u = -log τ` the flow is at the reading of `(h p τ v, v)`.

This is the hypothesis `hexit` of
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` for `Q = A`,
`Φ = D.Φ j`, `δ = D.r j`, `ρ₀ = D.ρ₀ j`, `γ = γ'` and `T₀ = T`. -/
theorem exists_negGradientFlow_eq_read_of_image_eq_boxExits (hΦ : D.ReadsFlow) {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    {X : Type*} {A : Set X} {γ' : X → (D.B j).unstable → (D.B j).stable} {T : ℝ} (hT : 0 ≤ T)
    {h : X → ℝ → (D.B j).unstable → (D.B j).stable}
    (hgraph : ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A,
      (fun v ↦ (h p τ v, v)) '' closedBall 0 (D.r j) =
        boxExits (D.Φ j) (D.r j) (D.ρ₀ j) (-Real.log τ) (γ' p)) :
    ∀ p ∈ A, ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j),
      ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
        (∀ u ∈ Icc 0 (-Real.log τ),
          D.Φ j u (γ' p w, w) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
              closedBall (0 : (D.B j).unstable) (D.r j) ∧
            negGradientFlow g hf u ((D.B j).read (γ' p w, w)) ∈ (D.B j).q.source ∧
            negGradientFlow g hf u ((D.B j).read (γ' p w, w)) =
              (D.B j).read (D.Φ j u (γ' p w, w))) ∧
          negGradientFlow g hf (-Real.log τ) ((D.B j).read (γ' p w, w)) =
            (D.B j).read (h p τ v, v) := by
  intro p hp τ hτ v hv
  have hx : (h p τ v, v) ∈ boxExits (D.Φ j) (D.r j) (D.ρ₀ j) (-Real.log τ) (γ' p) :=
    hgraph τ hτ p hp ▸ mem_image_of_mem _ hv
  exact D.exists_negGradientFlow_eq_read_of_mem_boxExits hΦ hread
    (hT.trans (Real.le_neg_log_of_le_exp_neg hτ.1 hτ.2)) hx

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`),
then in a chain with box times `≥ 0` the exit point of each box is the image of its entrance
point under the flow for the box time. -/
theorem snd_eq_negGradientFlow_fst
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ∀ {k : ℕ} {x : Chains M k},
      x ∈ D.linkedChains I k → ∀ j, (x.2.2 j).2 = negGradientFlow g hf (x.2.1 j) (x.2.2 j).1
  | 0, _, _, j => j.elim0
  | k + 1, x, hx, j => by
    induction j using Fin.lastCases with
    | last => exact D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ (hI hx.2.1) hx.2.2.1
    | cast j => exact snd_eq_negGradientFlow_fst hΦ hI hx.1 j

/-- **A chain lies on one orbit.** If each `Φ j` reads the negative gradient flow
forward in box `j` (`BoxChainData.ReadsFlow`) and the box times are `≥ 0`, then the last point
of a chain `(x₀, t, p)` through `k` boxes is the image of `x₀` under the flow for the sum of
the transition times `T j` and the box times `t j`. -/
theorem chainEnd_eq_negGradientFlow
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ∀ {k : ℕ} {x : Chains M k},
      x ∈ D.linkedChains I k →
        chainEnd x.1 x.2.2 = negGradientFlow g hf (∑ j : Fin k, (D.T j + x.2.1 j)) x.1
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [chainEnd_succ, D.snd_eq_negGradientFlow_fst hΦ hI hx, hx.2.2.2,
      chainEnd_eq_negGradientFlow hΦ hI hx.1, Fin.sum_univ_castSucc, ← Flow.map_add,
      ← Flow.map_add]
    congr 1
    simp only [Fin.init, Fin.val_castSucc, Fin.val_last]
    ring

/-- **Every point of a chain is on the orbit of its first point.** If each `Φ j` reads the
negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`) and the box times are
`≥ 0`, then the entrance and exit points of each box of a chain `(x₀, t, p)` are images of `x₀`
under the flow. -/
theorem exists_eq_negGradientFlow_of_mem_linkedChains
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ∀ {k : ℕ} {x : Chains M k},
      x ∈ D.linkedChains I k → ∀ j, ∃ s s' : ℝ,
        (x.2.2 j).1 = negGradientFlow g hf s x.1 ∧ (x.2.2 j).2 = negGradientFlow g hf s' x.1
  | 0, _, _, j => j.elim0
  | k + 1, x, hx, j => by
    induction j using Fin.lastCases with
    | last =>
      have hfst : (x.2.2 (Fin.last k)).1 = negGradientFlow g hf
          (D.T k + ∑ j : Fin k, (D.T j + x.2.1 (Fin.castSucc j))) x.1 := by
        rw [hx.2.2.2, D.chainEnd_eq_negGradientFlow hΦ hI hx.1, Flow.map_add]
        simp only [Fin.init]
      refine ⟨_, x.2.1 (Fin.last k) + (D.T k + ∑ j : Fin k, (D.T j + x.2.1 (Fin.castSucc j))),
        hfst, ?_⟩
      rw [D.snd_eq_negGradientFlow_fst hΦ hI hx, hfst, ← Flow.map_add]
    | cast j => exact exists_eq_negGradientFlow_of_mem_linkedChains hΦ hI hx.1 j

/-- **A chain is determined by its first point and its box times.** If each `Φ j` reads the
negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`) and the box times are
`≥ 0`, two chains through `k` boxes with the same first point and the same box times are
equal. -/
theorem eq_of_mem_linkedChains
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) {k : ℕ}
    {x x' : Chains M k} (hx : x ∈ D.linkedChains I k)
    (hx' : x' ∈ D.linkedChains I k) (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1) : x = x' :=
  D.eq_of_mem_pieceChains (R := fun _ _ _ _ ↦ True)
    (fun _ _ _ _ _ hs q hq q' hq' hfst _ ↦ Prod.ext hfst (by
      rw [D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ (hI hs) hq,
        D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ (hI hs) hq', hfst]))
    hx hx' h₁ h₂ fun _ ↦ trivial

/-! ### Chains with box parameters

In the chains above, box `j` is crossed in box time `t j` along the fixed entrance disc `γ j`.
For the step from `k` to `k + 1` boxes, one parametrizes box `j` instead by `τ j ≥ 0`, the box
time being `-Real.log (τ j)` for `τ j > 0`, and lets the face `τ j = 0` carry a broken pair of
box `j`: the point `(γ 0, 0)` of the entrance disc on the stable factor and a point `(0, y)` of
the box on the unstable factor. The entrance disc of box `j` is given by a family
`Γ j x₀ τ' p s`, which may depend on the chain `(x₀, τ', p)` through the first `j` boxes and on
the parameter `s` of box `j`; the constant family `fun j _ _ _ _ ↦ γ j` gives back the chains
above (`BoxChainData.mem_paramChains_const_iff`).

As in the chains above, the exit point of every box but the last is free: the glued orbits leave
an intermediate box in a family of exit points, which the transition carries into the next box,
as in Tau Ceti's two-box model. Only a chain closed off at its last box
(`BoxChainData.closedParamChains`) ends on the exit disc `η` of that box, and there its broken
pair is `(γ 0, 0)`, `(0, η 0)`, the value at `τ = 0` of the gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`. -/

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

variable {D} in
/-- If the maps `Φ i` read the flow in their boxes, they still do after every radius is shrunk,
whatever the new entrance radii and transition times: the reading is asked only along orbits
that stay in the smaller boxes. -/
theorem ReadsFlow.of_le (hΦ : D.ReadsFlow) {ρ₀ r T : ℕ → ℝ} (hr : ∀ j, r j ≤ D.r j) :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).ReadsFlow := by
  intro i t y ht hy
  exact hΦ i t y ht fun u hu ↦
    prod_mono (closedBall_subset_closedBall (hr i)) (closedBall_subset_closedBall (hr i)) (hy u hu)

variable {D} in
/-- If the maps `Φ i` read the flow in their boxes, they still do after box `j` is updated to a
radius `r ≤ D.r j`, whatever its entrance radius and transition time: the reading is asked only
along orbits that stay in the smaller box. -/
theorem ReadsFlow.updateBox (hΦ : D.ReadsFlow) {j : ℕ} {r : ℝ} (hr : r ≤ D.r j) (ρ T : ℝ) :
    (D.updateBox j ρ r T).ReadsFlow :=
  hΦ.of_le fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hij]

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

variable
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- The chains through the first `k` boxes with box parameters in `I`, along the entrance discs
`Γ`: the chains of `BoxChainData.pieceChains` whose piece of box `j` is a piece of box `j` with
parameter `τ j` (`BoxChainData.boxPieces`) along the entrance disc `Γ j x₀ τ' p' (τ j)`, where
`(x₀, τ', p')` is the chain through the first `j` boxes, with its exit point free in the box. -/
noncomputable abbrev paramChains (I : Set ℝ) (k : ℕ) : Set (Chains M k) :=
  D.pieceChains (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) univ s) I k

/-- The chains through the first `k` boxes do not depend on the entrance radius, the radius and
the transition time of a box `j ≥ k`: updating them leaves `BoxChainData.paramChains`
unchanged. -/
theorem paramChains_updateBox {I : Set ℝ} {j : ℕ} (ρ r T : ℝ) :
    ∀ {k : ℕ}, k ≤ j →
      (D.updateBox j ρ r T).paramChains Γ I k = D.paramChains Γ I k
  | 0, _ => rfl
  | k + 1, hk => by
    ext x
    rw [mem_pieceChains_succ, mem_pieceChains_succ,
      boxPieces_updateBox_of_ne (D := D) (by omega : k ≠ j),
      T_updateBox_of_ne _ (by omega : k ≠ j)]
    exact and_congr (Set.ext_iff.1 (paramChains_updateBox ρ r T (k := k) (by omega)) _) Iff.rfl

/-- The chains through the first `k` boxes do not depend on the entrance discs `Γ i` of a box
`i ≥ k`: replacing them leaves `BoxChainData.paramChains` unchanged. -/
theorem paramChains_update_of_le {I : Set ℝ} {i : ℕ}
    (Γᵢ : M → (Fin i → ℝ) → (Fin i → M × M) → ℝ → (D.B i).unstable → (D.B i).stable) :
    ∀ {k : ℕ}, k ≤ i → D.paramChains (Function.update Γ i Γᵢ) I k = D.paramChains Γ I k
  | 0, _ => rfl
  | k + 1, hk => by
    ext x
    rw [mem_pieceChains_succ, mem_pieceChains_succ, Function.update_of_ne (by omega : k ≠ i)]
    exact and_congr (Set.ext_iff.1 (paramChains_update_of_le Γᵢ (k := k) (by omega)) _) Iff.rfl

variable (Γ) in
/-- The chains with box parameters in `I` along the entrance discs `Γ`, closed off at their last
box: the chains of `BoxChainData.paramChains` whose piece of the last box `k - 1`, for `k ≥ 1`,
ends on the exit disc `η (k - 1)` (`BoxChainData.closedChains`). -/
noncomputable abbrev closedParamChains (I : Set ℝ) (k : ℕ) : Set (Chains M k) :=
  D.closedChains (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) univ s)
    (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) (D.exitGraph j) s) I k

/-- **Positive parameters and fixed discs give the chains of `linkedChains`.** For the constant
family of entrance discs `γ j` and parameters in `I ⊆ (0, ∞)`, `(x₀, τ, p)` is a chain with box
parameters in `I` exactly when every `τ j` lies in `I` and `(x₀, -log ∘ τ, p)` is a chain of
`BoxChainData.linkedChains`, with box times `-Real.log (τ j)`. -/
theorem mem_paramChains_const_iff {I : Set ℝ} (hI : I ⊆ Ioi 0) {k : ℕ}
    {x : Chains M k} :
    x ∈ D.paramChains (fun j _ _ _ _ ↦ D.γ j) I k ↔
      (∀ j, x.2.1 j ∈ I) ∧ (x.1, fun j ↦ -Real.log (x.2.1 j), x.2.2) ∈ D.linkedChains univ k := by
  refine D.mem_pieceChains_iff.trans (Iff.trans ?_ (and_congr_right' D.mem_pieceChains_iff.symm))
  simp only [mem_univ, true_and]
  refine ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ ?_⟩, fun h j ↦ ⟨h.1 j, ?_⟩⟩
  · rw [← D.boxPieces_of_pos (hI (h j).1)]
    exact (h j).2
  · rw [D.boxPieces_of_pos (hI (h.1 j))]
    exact h.2 j

/-- **The face of a vanishing parameter.** In a chain with box parameters whose parameter `τ j`
is `≤ 0`, the piece of box `j` is a broken pair: the points that box `j` reads as `(γ' 0, 0)` and
as `(0, y)` for some `y` with `‖y‖ ≤ r j`, for the entrance disc `γ'` that `Γ j` gives for the
chain through the first `j` boxes. -/
theorem exists_apply_eq_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0) : ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j),
    x.2.2 j = ((D.B j).read (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
        (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0, 0),
      (D.B j).read (0, y)) := by
  have hq := (D.mem_pieceChains_iff.1 hx j).2.1
  rw [D.boxPieces_of_nonpos hj] at hq
  obtain ⟨y, hy, -, hq⟩ := hq
  exact ⟨y, hy, hq⟩

/-- **The entrance of a broken last piece is the centre of its disc.** In a chain through the
first `k + 1` boxes with last box parameter `≤ 0`, let the entrance disc `γ'` that `Γ k` gives
for the chain through the first `k` boxes map `closedBall 0 (ρ₀ k)` into `closedBall 0 (r k)`,
with `ρ₀ k ≤ r k`, and let box `k` read its box of radius `r k` inside its chart. If the
last piece enters box `k` at the point read as `(γ' u, u)` with `‖u‖ ≤ ρ₀ k`, then `u = 0`. -/
theorem eq_zero_of_mem_paramChains_of_nonpos {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.paramChains Γ I (k + 1)) (hτ : x.2.1 (Fin.last k) ≤ 0)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hΓr : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    {u : (D.B k).unstable} (hu : u ∈ closedBall 0 (D.ρ₀ k))
    (he : (x.2.2 (Fin.last k)).1 = (D.B k).read
      (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) u, u)) : u = 0 := by
  have hρ₀ : 0 ≤ D.ρ₀ k := nonneg_of_mem_closedBall hu
  obtain ⟨-, -, hlast, -⟩ := D.mem_pieceChains_succ.1 hx
  rw [D.boxPieces_of_nonpos hτ] at hlast
  obtain ⟨_, -, -, hpiece⟩ := hlast
  exact (Prod.mk.inj ((D.B k).injOn_read hread
    ⟨hΓr hu, closedBall_subset_closedBall hρr hu⟩
    ⟨hΓr (mem_closedBall_self hρ₀), mem_closedBall_self (hρ₀.trans hρr)⟩
    (he.symm.trans (congrArg Prod.fst hpiece)))).2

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

/-- **The face of a vanishing parameter, in the stable and unstable sets.** Suppose that the
points that box `j` reads in its box of radius `r j` on the stable factor lie in the stable
set of `c (j + 1)`, and those on the unstable factor in its unstable set, and that the entrance
disc that `Γ j` gives for the chain through the first `j` boxes sends `0` into the ball of
radius `r j`. Then in a chain with box parameters whose parameter `τ j` is `≤ 0`, the entrance
point of box `j` lies in the stable set of `c (j + 1)` and the exit point in its unstable set. -/
theorem mem_stableSet_and_mem_unstableSet_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hΓ : ‖Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0‖ ≤ D.r j) :
    (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (x.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.mem_stableSet_and_mem_unstableSet_of_mem_boxPieces (D.mem_pieceChains_iff.1 hx j).2.1 hj hS hU
    hΓ

/-- **The last box of a closed chain at a vanishing parameter.** In a chain with box parameters
through `k + 1` boxes closed off at its last box `k`, whose last parameter is `≤ 0`, the piece of
box `k` is the broken pair read from `(γ' 0, 0)` and `(0, η k 0)`, for the entrance disc `γ'`
that `Γ k` gives for the chain through the first `k` boxes. -/
theorem apply_last_eq_of_mem_closedParamChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.closedParamChains Γ I (k + 1))
    (hk : x.2.1 (Fin.last k) ≤ 0) :
    x.2.2 (Fin.last k) = ((D.B k).read (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2)
      (x.2.1 (Fin.last k)) 0, 0), (D.B k).read (0, D.η k 0)) := by
  have hq := (D.mem_closedChains_succ.1 hx).2
  rw [D.boxPieces_of_nonpos hk] at hq
  obtain ⟨y, -, hy, hq⟩ := hq
  have hy : y = D.η k 0 := (D.mem_exitGraph.1 hy).2
  rw [hq, hy]

/-- **Off the face, the last piece of a closed chain is not broken.** Let `Φ k` be a semiflow on
the box of radius `r k` whose time-`v` maps, `0 < v ≤ 1`, satisfy
`SymplecticGeometry.FlowConeEstimates`, let the points that box `k` reads in that box lie in the
stable set of `c (k + 1)` only on the stable factor and in its unstable set only on the unstable
factor, let the entrance disc that `Γ k` gives for the chain through the first `k` boxes map the
ball of radius `ρ₀ k ≤ r k` into the box and let the exit disc miss the fixed point:
`η k 0 ≠ 0`. Then in a chain with box parameters through `k + 1` boxes closed off at its last box
`k`, whose last parameter lies in `(0, 1]`, if the entrance point of box `k` lies in the stable
set of `c (k + 1)`, its exit point does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_closedParamChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.closedParamChains Γ I (k + 1))
    (hk : x.2.1 (Fin.last k) ∈ Ioc 0 1) (hΦ : IsBoxSemiflow (D.Φ k) (D.r k)) {S : ℝ≥0}
    (hΦs : FlowConeEstimates (D.Φ k) (D.r k) S) (hρ₀r : D.ρ₀ k ≤ D.r k)
    (hS : ∀ y ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
        closedBall (0 : (D.B k).unstable) (D.r k),
      (D.B k).read y ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) → y.2 = 0)
    (hU : ∀ y ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
        closedBall (0 : (D.B k).unstable) (D.r k),
      (D.B k).read y ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)) → y.1 = 0)
    (hΓ : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    (hη : D.η k 0 ≠ 0)
    (hs : (x.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1))) :
    (x.2.2 (Fin.last k)).2 ∉ (negGradientFlow g hf).unstableSet (D.c (k + 1)) := by
  intro hu
  have hq := (D.mem_closedChains_succ.1 hx).2
  rw [D.boxPieces_of_pos hk.1] at hq
  obtain ⟨y, hy, hxy⟩ := D.mem_segmentPieces_exitGraph.1 hq
  obtain ⟨t, rfl, w, hw, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hy
  have hlog : 0 ≤ -Real.log (x.2.1 (Fin.last k)) :=
    neg_nonneg.2 (Real.log_nonpos hk.1.le hk.2)
  rw [hxy] at hs hu
  have hw0 := hS _ ⟨hΓ hw, closedBall_subset_closedBall hρ₀r hw⟩ hs
  have hz0 := hU _ (heq ▸ hseg _ ⟨hlog, le_rfl⟩) hu
  exact ne_of_mem_boxGluingPairs hΦ hΦs hρ₀r (singleton_subset_iff.2 hlog) hΓ hη hy
    _ _ (by simp only at hw0 hz0; rw [hw0, hz0])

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

/-- **Off the face, a piece of any box is not broken.** Suppose that each `Φ j` reads the
negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`), that box `j` reads its box
of radius `r j` injectively, and that the entrance disc `γ'` that `Γ j` gives for the chain
through the first `j` boxes maps the ball of radius `ρ₀ j ≤ r j` into the box and misses the
critical point: `γ' 0 ≠ 0`. Then in a chain with box parameters whose parameter `τ j` lies in
`(0, 1]`, if the entrance point of box `j` lies in the stable set of `c (j + 1)`, its exit point,
which is free in the box, does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ}
    {k : ℕ} {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ∈ Ioc 0 1)
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hΓ : MapsTo (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j))
      (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hΓ0 : Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0 ≠ 0)
    (hs : (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))) :
    (x.2.2 j).2 ∉ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces hΦ (D.mem_pieceChains_iff.1 hx j).2.1 hj
    hread hρ₀r hΓ hΓ0 hs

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

/-- **The face of a box in a chain, exactly.** Under the hypotheses of
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces` at box `j`, for
the entrance disc that `Γ j` gives for the chain through the first `j` boxes: in a chain with box
parameters whose parameter `τ j` lies in `[0, 1]`, `τ j = 0` exactly when the piece of box `j` is
broken at `c (j + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    {j : Fin k} (hj : x.2.1 j ∈ Icc 0 1)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀ : 0 ≤ D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hΓ : MapsTo (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j))
      (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hΓ0 : Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0 ≠ 0) :
    x.2.1 j = 0 ↔ (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (x.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hΦ
    (D.mem_pieceChains_iff.1 hx j).2.1 hj hS hU hread hρ₀ hρ₀r hΓ hΓ0

/-- **The face of the last box of a chain, exactly.** Under the hypotheses of
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces` at box `k`, for
the entrance disc that `Γ k` gives for the chain through the first `k` boxes: in a chain with box
parameters through `k + 1` boxes whose last parameter lies in `[0, 1]`, this parameter vanishes
exactly when the piece of the last box `k` is broken at `c (k + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x : Chains M (k + 1)}
    (hx : x ∈ D.paramChains Γ I (k + 1)) (hk : x.2.1 (Fin.last k) ∈ Icc 0 1)
    (hS : ∀ y : (D.B k).stable, ‖y‖ ≤ D.r k →
      (D.B k).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)))
    (hU : ∀ y : (D.B k).unstable, ‖y‖ ≤ D.r k →
      (D.B k).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)))
    (hread : InjOn (D.B k).read
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k)))
    (hρ₀ : 0 ≤ D.ρ₀ k) (hρ₀r : D.ρ₀ k ≤ D.r k)
    (hΓ : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    (hΓ0 : Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) 0 ≠ 0) :
    x.2.1 (Fin.last k) = 0 ↔
      (x.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) ∧
        (x.2.2 (Fin.last k)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)) :=
  D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hΦ
    (D.mem_pieceChains_succ.1 hx).2.2.1 hk hS hU hread hρ₀ hρ₀r hΓ hΓ0

/-- **A chain with box parameters is determined by its first point, its parameters and its
broken exits.** If each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and the parameters lie in `[0, 1]`, two chains with box parameters
through `k` boxes with the same first point and the same parameters, which have the same exit
point at each box `j` with `τ j = 0`, are equal: a piece with parameter `τ j > 0` is determined
by its entrance point, and one with `τ j = 0` by the discs and its exit point. -/
theorem eq_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Icc 0 1) {k : ℕ}
    {x x' : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    (hx' : x' ∈ D.paramChains Γ I k) (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1)
    (h₃ : ∀ j, x.2.1 j = 0 → (x.2.2 j).2 = (x'.2.2 j).2) : x = x' := by
  refine D.eq_of_mem_pieceChains (R := fun _ s y y' ↦ s = 0 → y = y')
    (fun j x₀ τ p s hs q hq q' hq' hfst hR ↦ ?_) hx hx' h₁ h₂ h₃
  refine Prod.ext hfst ?_
  rcases (hI hs).1.eq_or_lt with hs0 | hs0
  · exact hR hs0.symm
  · -- Both pieces are orbit segments with the same entrance point and the same box time.
    have hlog : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs0.le (hI hs).2)
    rw [D.boxPieces_of_pos hs0] at hq hq'
    rw [D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq,
      D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq', hfst]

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

/-- **A chain with box parameters is determined by its parameters, its last point and its broken
entrances.** If each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and the parameters lie in `[0, 1]`, two chains with box parameters
through `k` boxes with the same parameters and the same last point (`chainEnd`), which have the
same entrance point at each box `j` with `τ j = 0`, are equal: a piece with parameter `τ j > 0`
is determined by its exit point, whatever the entrance discs. For parameters in `(0, 1]` the
last hypothesis is void, and two chains with the same parameters and the same last point are
equal. For `k = 0` the last point is the first point. -/
theorem eq_of_mem_paramChains_of_chainEnd_eq (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Icc 0 1)
    {k : ℕ} {x x' : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    (hx' : x' ∈ D.paramChains Γ I k) (h₂ : x.2.1 = x'.2.1)
    (hend : chainEnd x.1 x.2.2 = chainEnd x'.1 x'.2.2)
    (h₃ : ∀ j, x.2.1 j = 0 → (x.2.2 j).1 = (x'.2.2 j).1) : x = x' := by
  refine D.eq_of_mem_pieceChains_of_chainEnd_eq (R := fun _ s y y' ↦ s = 0 → y = y')
    (fun j _ _ _ _ _ _ s hs q hq q' hq' h hR ↦ ?_) hx hx' h₂ hend h₃
  rcases (hI hs).1.eq_or_lt with hs0 | hs0
  · exact hR hs0.symm
  · exact D.fst_eq_of_mem_boxPieces_of_snd_eq hΦ hs0 (hI hs).2 hq hq' h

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

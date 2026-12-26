/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Dynamics.Flow.Stable
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Analysis.SpecialFunctions.Log.ContinuousOn
import SymplecticGeometry.Dynamics.Flow.Tube
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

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

The chains with box parameters, which the step from `k` to `k + 1` boxes uses, are built on
these in `CornerModel/BoxPieces.lean` (the pieces of one box with a parameter) and
`CornerModel/ParamChains.lean` (the chains made of them).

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
* `SymplecticGeometry.BoxChainData.Chains.flowMove`: a chain moved along the orbits of a flow,
  its entrance point into each box `j` and the exit point before it by the time `t j`, with its
  box parameters changed to match; the identity for `t = 0` (`Chains.flowMove_zero`), and two
  moves compose by adding their times (`Chains.flowMove_flowMove`); it reads the times `t j`
  only for `j ≤ n` (`Chains.flowMove_congr`); it keeps nonnegative box parameters nonnegative
  (`Chains.flowMove_snd_fst_nonneg`); times of absolute value `< ε` multiply the box
  parameters by at most `exp (2 * ε)` (`Chains.flowMove_snd_fst_lt`), and small times keep a
  chain near a reference chain (`Chains.exists_forall_flowMove_mem`). On a chain with one more
  piece at its end it is computed piece by piece (`Chains.flowMove_snoc`); with the times
  `Pi.single (k + 1) t`, it moves only the passage after box `k` (`Chains.flowMove_single_last`,
  `Chains.flowMove_single_snoc`).
* `SymplecticGeometry.BoxChainData.Chains.init`: a chain through `k + 1` boxes restricted to its
  first `k`, and `SymplecticGeometry.BoxChainData.Chains.take`: a chain through `n` boxes
  restricted to its first `m ≤ n`; keeping all boxes is the identity (`Chains.take_eq_self`),
  keeping all but the last is `Chains.init` (`Chains.take_eq_init`), and the restriction commutes
  with `Chains.flowMove` (`Chains.take_flowMove`).
  The entrance and exit points of a continuous family of chains are continuous
  (`Chains.continuous_entrance`, `Chains.continuous_exit`).
* `SymplecticGeometry.BoxChainData.ReadsFlow`: each `Φ j` reads the flow forward in box `j`,
  through the point `SymplecticGeometry.NegGradientBoxChart.read` that the box chart reads.
* `SymplecticGeometry.BoxChainData.exitGraph`: the exit disc of a box, in box coordinates.
* `SymplecticGeometry.BoxChainData.segmentPieces`: the pairs of points that a box reads as the
  ends of an orbit segment of a given box time from the entrance disc, with exits in a given
  set.
* `SymplecticGeometry.BoxChainData.pieceChains`: the chains through `k` boxes along a family of
  sets of pieces, with parameters in `I`, without conditions at their two ends, and
  `SymplecticGeometry.BoxChainData.closedChains`: those whose last piece lies in a second family.
* `SymplecticGeometry.BoxChainData.FollowsFlow`: each entrance point of a chain is the image
  under the flow of the last point before it, the link between the boxes of `pieceChains`.
* `SymplecticGeometry.BoxChainData.linkedChains`: the chains whose pieces are orbit segments of
  box times in `I`, with free exits.
* `SymplecticGeometry.BoxChainData.gluedChains`: those whose last piece ends on the exit disc,
  that start on a level in the unstable set of `c₀` and end in the stable set of `c (k + 1)`.

## Main results

* `SymplecticGeometry.BoxChainData.mem_pieceChains_iff`: membership in the chains, box by box.
* `SymplecticGeometry.BoxChainData.followsFlow_succ_iff`: a chain follows the flow when it enters
  box `0` at the image of its first point and box `j + 1` at the image of its exit point from
  box `j`.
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
* `SymplecticGeometry.BoxChainData.exists_negGradientFlow_eq_read_of_mem_segmentPieces`: along a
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

namespace Chains

section flowMove

omit [CompactSpace M] [T2Space M]

variable {n : ℕ}

/-- **A chain moved along its orbits.** For a flow `φ` and times `t j`, the chain `c` with each
entrance point `(c.2.2 j).1` moved by `φ (t j)`, each exit point `(c.2.2 j).2` moved by
`φ (t (j + 1))`, and each box parameter `c.2.1 j` multiplied by `exp (t j - t (j + 1))`; the first
point stays. So the exit point of piece `j` and the entrance point of piece `j + 1` are moved by
the same time. -/
noncomputable def flowMove (φ : Flow ℝ M) (t : ℕ → ℝ) (c : Chains M n) : Chains M n :=
  (c.1, fun j : Fin n ↦ c.2.1 j * Real.exp (t j - t ((j : ℕ) + 1)),
    fun j : Fin n ↦ (φ (t j) (c.2.2 j).1, φ (t ((j : ℕ) + 1)) (c.2.2 j).2))

theorem flowMove_def (φ : Flow ℝ M) (t : ℕ → ℝ) (c : Chains M n) :
    c.flowMove φ t = (c.1, fun j : Fin n ↦ c.2.1 j * Real.exp (t j - t ((j : ℕ) + 1)),
      fun j : Fin n ↦ (φ (t j) (c.2.2 j).1, φ (t ((j : ℕ) + 1)) (c.2.2 j).2)) :=
  (rfl)

@[simp]
theorem flowMove_fst (φ : Flow ℝ M) (t : ℕ → ℝ) (c : Chains M n) :
    (c.flowMove φ t).1 = c.1 :=
  (rfl)

@[simp]
theorem flowMove_snd_fst (φ : Flow ℝ M) (t : ℕ → ℝ) (c : Chains M n) :
    (c.flowMove φ t).2.1 = fun j : Fin n ↦ c.2.1 j * Real.exp (t j - t ((j : ℕ) + 1)) :=
  (rfl)

@[simp]
theorem flowMove_snd_snd (φ : Flow ℝ M) (t : ℕ → ℝ) (c : Chains M n) :
    (c.flowMove φ t).2.2 =
      fun j : Fin n ↦ (φ (t j) (c.2.2 j).1, φ (t ((j : ℕ) + 1)) (c.2.2 j).2) :=
  (rfl)

/-- A move by times of absolute value `< ε` multiplies each box parameter by at most
`exp (2 * ε)`: if `0 ≤ c.2.1 j < C / exp (2 * ε)`, the parameter of the moved chain is `< C`. -/
theorem flowMove_snd_fst_lt (φ : Flow ℝ M) {t : ℕ → ℝ} {ε : ℝ} (ht : ∀ i, |t i| < ε)
    {c : Chains M n} {j : Fin n} {C : ℝ} (h0 : 0 ≤ c.2.1 j) (hC : c.2.1 j < C / Real.exp (2 * ε)) :
    (c.flowMove φ t).2.1 j < C := by
  rw [flowMove_snd_fst]
  exact Real.mul_exp_sub_lt_of_lt_div_exp h0 hC
    (by linarith [le_abs_self (t j), neg_abs_le (t ((j : ℕ) + 1)), ht j, ht ((j : ℕ) + 1)])

/-- A move keeps a nonnegative box parameter nonnegative: it multiplies it by a positive
exponential. -/
theorem flowMove_snd_fst_nonneg (φ : Flow ℝ M) (t : ℕ → ℝ) {c : Chains M n} {j : Fin n}
    (h0 : 0 ≤ c.2.1 j) : 0 ≤ (c.flowMove φ t).2.1 j := by
  rw [flowMove_snd_fst]
  exact mul_nonneg h0 (Real.exp_pos _).le

/-- **Small moves keep a chain near a reference chain.** Let `z j` be the entrance and exit points
of a chain through `n` boxes, `δ > 0`, and let `N j` be neighbourhoods of the entrance points
`(z j).1` into the boxes `0 < j`, and `V j` of the exit points `(z j).2`. Then there are `ε` with
`0 < ε ≤ 1` and neighbourhoods `N' j` of the same entrance points and `V' j` of the same exit
points such that, for every chain `c` with box parameters in `[0, δ / exp 2)`, entrance points into
the boxes `0 < j` in `N' j` and exit points in `V' j`, and every family of times `t` with
`|t i| < ε`, the moved chain `c.flowMove φ t` has box parameters `< δ`, entrance points into the
boxes `0 < j` in `N j`, and exit points in `V j`. -/
theorem exists_forall_flowMove_mem (φ : Flow ℝ M) (z : Fin n → M × M) (δ : ℝ) {N V : ℕ → Set M}
    (hN : ∀ j : Fin n, 0 < (j : ℕ) → N j ∈ 𝓝 (z j).1) (hV : ∀ j : Fin n, V j ∈ 𝓝 (z j).2) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ N' V' : ℕ → Set M,
      (∀ j : Fin n, 0 < (j : ℕ) → N' j ∈ 𝓝 (z j).1) ∧ (∀ j : Fin n, V' j ∈ 𝓝 (z j).2) ∧
      ∀ (c : Chains M n) (t : ℕ → ℝ), (∀ j, 0 ≤ c.2.1 j) → (∀ j, c.2.1 j < δ / Real.exp 2) →
        (∀ j : Fin n, 0 < (j : ℕ) → (c.2.2 j).1 ∈ N' j) → (∀ j : Fin n, (c.2.2 j).2 ∈ V' j) →
        (∀ i, |t i| < ε) →
        (∀ j, (c.flowMove φ t).2.1 j < δ) ∧
        (∀ j : Fin n, 0 < (j : ℕ) → ((c.flowMove φ t).2.2 j).1 ∈ N j) ∧
        ∀ j : Fin n, ((c.flowMove φ t).2.2 j).2 ∈ V j := by
  -- For each point, small times carry the points of a smaller neighbourhood into the given one.
  choose IE hIE WE hWE hE using fun (j : Fin n) (hj : 0 < (j : ℕ)) ↦
    Filter.mem_prod_iff.1 (φ.eventually_apply_mem_of_mem_nhds (hN j hj))
  choose IV hIV WV hWV hVW using fun j : Fin n ↦
    Filter.mem_prod_iff.1 (φ.eventually_apply_mem_of_mem_nhds (hV j))
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1
    (Filter.iInter_mem.2 fun j ↦ inter_mem (Filter.iInter_mem.2 (hIE j)) (hIV j))
  let NE : ℕ → Set M := fun j ↦ if hj : j < n then ⋂ h0 : 0 < j, WE ⟨j, hj⟩ h0 else univ
  let VE : ℕ → Set M := fun j ↦ if hj : j < n then WV ⟨j, hj⟩ else univ
  have hNE : ∀ j : Fin n, NE j = ⋂ h0 : 0 < (j : ℕ), WE j h0 := fun j ↦ dite_eq_left j.isLt
  have hVE : ∀ j : Fin n, VE j = WV j := fun j ↦ dite_eq_left j.isLt
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, NE, VE,
    fun j _ ↦ (hNE j).symm ▸ Filter.iInter_mem.2 (hWE j), fun j ↦ (hVE j).symm ▸ hWV j, ?_⟩
  intro c t hc0 hcδ hcN hcV ht
  have htI : ∀ i (j : Fin n), t i ∈ (⋂ hj : 0 < (j : ℕ), IE j hj) ∩ IV j := fun i j ↦
    mem_iInter.1 (hεI (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (ht i).trans_le (min_le_left _ _))) j
  refine ⟨fun j ↦ flowMove_snd_fst_lt φ (fun i ↦ (ht i).trans_le (min_le_right _ _)) (hc0 j)
    (by rw [mul_one]; exact hcδ j), fun j hj ↦ ?_, fun j ↦ ?_⟩
  · have h := hcN j hj
    rw [hNE] at h
    rw [flowMove_snd_snd]
    exact hE j hj (mk_mem_prod (mem_iInter.1 (htI _ j).1 hj) (mem_iInter.1 h hj))
  · have h := hcV j
    rw [hVE] at h
    rw [flowMove_snd_snd]
    exact hVW j (mk_mem_prod (htI _ j).2 h)

/-- If `t 0 = 0`, the move `c.flowMove φ t` keeps the entrance point into box `0`. -/
theorem flowMove_snd_snd_zero_fst (φ : Flow ℝ M) {t : ℕ → ℝ} (ht : t 0 = 0) {k : ℕ}
    (c : Chains M (k + 1)) : ((c.flowMove φ t).2.2 0).1 = (c.2.2 0).1 := by
  simp only [flowMove_snd_snd, Fin.val_zero, ht, Flow.map_zero_apply]

/-- If `t 0 = 0`, moving the first point of `c.flowMove φ t` by `φ (t 0)` changes nothing. -/
theorem mk_flowMove_snd_of_apply_zero (φ : Flow ℝ M) {t : ℕ → ℝ} (ht : t 0 = 0)
    (c : Chains M n) : (φ (t 0) c.1, (c.flowMove φ t).2) = c.flowMove φ t := by
  rw [ht, Flow.map_zero_apply, ← flowMove_fst φ t c, Prod.mk.eta]

/-- The move by the times `0` is the identity. -/
@[simp]
theorem flowMove_zero (φ : Flow ℝ M) (c : Chains M n) : c.flowMove φ 0 = c := by
  simp only [flowMove_def, Pi.zero_apply, sub_self, Real.exp_zero, mul_one, Flow.map_zero_apply]

/-- The move of a chain through `n` boxes reads the times `t j` only for `j ≤ n`: two families of
times that agree there give the same move. -/
theorem flowMove_congr (φ : Flow ℝ M) {t t' : ℕ → ℝ} (h : ∀ j ≤ n, t j = t' j) (c : Chains M n) :
    c.flowMove φ t = c.flowMove φ t' := by
  simp only [flowMove_def, Prod.mk.injEq, true_and]
  constructor <;> funext j <;> rw [h j j.isLt.le, h (j + 1) (Nat.succ_le_of_lt j.isLt)]

/-- The move by the times `t` followed by the move by the times `t'` is the move by `t + t'`. -/
theorem flowMove_flowMove (φ : Flow ℝ M) (t t' : ℕ → ℝ) (c : Chains M n) :
    (c.flowMove φ t).flowMove φ t' = c.flowMove φ (t + t') := by
  simp only [flowMove_def, Pi.add_apply, Prod.mk.injEq, true_and]
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · rw [mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [add_comm (t j), add_comm (t _), Flow.map_add, Flow.map_add]

/-- The move of a chain with one more piece `q` and box parameter `b` at its end: the move of the
shorter chain, with the parameter `b * exp (t k - t (k + 1))` and the piece `q` moved by the times
`t k` and `t (k + 1)` at its end. -/
theorem flowMove_snoc (φ : Flow ℝ M) (t : ℕ → ℝ) {k : ℕ} (x₀ : M) (τ : Fin k → ℝ) (b : ℝ)
    (p : Fin k → M × M) (q : M × M) :
    flowMove φ t ((x₀, Fin.snoc τ b, Fin.snoc p q) : Chains M (k + 1)) =
      (x₀, Fin.snoc (flowMove φ t ((x₀, τ, p) : Chains M k)).2.1
          (b * Real.exp (t k - t (k + 1))),
        Fin.snoc (flowMove φ t ((x₀, τ, p) : Chains M k)).2.2
          (φ (t k) q.1, φ (t (k + 1)) q.2)) := by
  simp only [flowMove_def, Prod.mk.injEq, true_and]
  constructor <;> refine funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]

/-- The move of a chain through `k + 1` boxes by the times that vanish except at `k + 1`, where
they are `t`: only the last exit point moves, by `φ t`, and the last box parameter is multiplied
by `exp (-t)`. -/
theorem flowMove_single_last (φ : Flow ℝ M) {k : ℕ} (c : Chains M (k + 1)) (t : ℝ) :
    c.flowMove φ (Pi.single (k + 1) t) =
      (c.1, Function.update c.2.1 (Fin.last k) (c.2.1 (Fin.last k) * Real.exp (-t)),
        Function.update c.2.2 (Fin.last k)
          ((c.2.2 (Fin.last k)).1, φ t (c.2.2 (Fin.last k)).2)) := by
  simp only [flowMove_def, Prod.mk.injEq, true_and]
  constructor <;> refine funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ ?_) j <;>
    simp [i.isLt.ne, (i.isLt.trans k.lt_succ_self).ne, Fin.castSucc_ne_last]

/-- The move of a chain through `k + 2` boxes by the times that vanish except at `k + 1`, where
they are `t`: the passage from box `k` to box `k + 1` moves by `φ t`, the parameter of box `k` is
multiplied by `exp (-t)` and that of box `k + 1` by `exp t`. -/
theorem flowMove_single_snoc (φ : Flow ℝ M) {k : ℕ} (x₀ : M) (τ : Fin (k + 1) → ℝ) (b : ℝ)
    (p : Fin (k + 1) → M × M) (q : M × M) (t : ℝ) :
    flowMove φ (Pi.single (k + 1) t) ((x₀, Fin.snoc τ b, Fin.snoc p q) : Chains M (k + 2)) =
      (x₀, Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
          (b * Real.exp t),
        Fin.snoc (Function.update p (Fin.last k) ((p (Fin.last k)).1, φ t (p (Fin.last k)).2))
          (φ t q.1, q.2)) := by
  rw [flowMove_snoc, flowMove_single_last]
  simp

end flowMove

section init

omit [TopologicalSpace M] [CompactSpace M] [T2Space M]

variable {k : ℕ}

/-- **The restriction of a chain to its first boxes.** The chain `c` through `k + 1` boxes
without its last box: the same first point, and its first `k` box parameters and pieces. -/
def init (c : Chains M (k + 1)) : Chains M k :=
  (c.1, Fin.init c.2.1, Fin.init c.2.2)

theorem init_def (c : Chains M (k + 1)) : c.init = (c.1, Fin.init c.2.1, Fin.init c.2.2) :=
  (rfl)

@[simp]
theorem init_fst (c : Chains M (k + 1)) : c.init.1 = c.1 :=
  (rfl)

@[simp]
theorem init_snd_fst (c : Chains M (k + 1)) : c.init.2.1 = Fin.init c.2.1 :=
  (rfl)

@[simp]
theorem init_snd_snd (c : Chains M (k + 1)) : c.init.2.2 = Fin.init c.2.2 :=
  (rfl)

@[simp]
theorem init_mk (x₀ : M) (τ : Fin (k + 1) → ℝ) (p : Fin (k + 1) → M × M) :
    init ((x₀, τ, p) : Chains M (k + 1)) = (x₀, Fin.init τ, Fin.init p) :=
  (rfl)

/-- A chain with one more box parameter `b` and piece `q` at its end restricts to the shorter
chain. -/
theorem init_snoc (x₀ : M) (τ : Fin k → ℝ) (b : ℝ) (p : Fin k → M × M) (q : M × M) :
    init ((x₀, Fin.snoc τ b, Fin.snoc p q) : Chains M (k + 1)) = (x₀, τ, p) := by
  rw [init_mk, Fin.init_snoc, Fin.init_snoc]

end init

section take

omit [TopologicalSpace M] [CompactSpace M] [T2Space M]

variable {n : ℕ}

/-- **The restriction of a chain to its first `m` boxes.** For `m ≤ n`, the chain `c` through `n`
boxes without its last `n - m` boxes: the same first point, and its first `m` box parameters and
pieces (`Fin.take`). -/
def take (m : ℕ) (h : m ≤ n) (c : Chains M n) : Chains M m :=
  (c.1, Fin.take m h c.2.1, Fin.take m h c.2.2)

theorem take_def (m : ℕ) (h : m ≤ n) (c : Chains M n) :
    c.take m h = (c.1, Fin.take m h c.2.1, Fin.take m h c.2.2) :=
  (rfl)

@[simp]
theorem take_fst (m : ℕ) (h : m ≤ n) (c : Chains M n) : (c.take m h).1 = c.1 :=
  (rfl)

@[simp]
theorem take_snd_fst (m : ℕ) (h : m ≤ n) (c : Chains M n) :
    (c.take m h).2.1 = Fin.take m h c.2.1 :=
  (rfl)

@[simp]
theorem take_snd_snd (m : ℕ) (h : m ≤ n) (c : Chains M n) :
    (c.take m h).2.2 = Fin.take m h c.2.2 :=
  (rfl)

@[simp]
theorem take_mk (m : ℕ) (h : m ≤ n) (x₀ : M) (τ : Fin n → ℝ) (p : Fin n → M × M) :
    take m h ((x₀, τ, p) : Chains M n) = (x₀, Fin.take m h τ, Fin.take m h p) :=
  (rfl)

/-- Keeping the first box of a chain: its first point, and its box parameter and piece of box
`0`. -/
theorem take_one (c : Chains M (n + 1)) :
    c.take 1 (Nat.le_add_left 1 n) = (c.1, fun _ ↦ c.2.1 0, fun _ ↦ c.2.2 0) := by
  simp only [take_def, Prod.mk.injEq, true_and]
  constructor <;> funext j <;> simp only [Fin.take_apply, Fin.fin_one_eq_zero j, Fin.castLE_zero]

/-- Keeping all `n` boxes of a chain through `n` boxes changes nothing. -/
@[simp]
theorem take_eq_self (c : Chains M n) : c.take n le_rfl = c := by
  rw [take_def, Fin.take_eq_self, Fin.take_eq_self]

/-- Keeping the first `n` boxes of a chain through `n + 1` boxes is `Chains.init`. -/
@[simp]
theorem take_eq_init (c : Chains M (n + 1)) : c.take n n.le_succ = c.init := by
  rw [take_def, init_def, Fin.take_eq_init, Fin.take_eq_init]

/-- Keeping the first `l` boxes of a chain and then the first `m ≤ l` of these keeps its first `m`
boxes. -/
@[simp]
theorem take_take {m l : ℕ} (h : m ≤ l) (h' : l ≤ n) (c : Chains M n) :
    (c.take l h').take m h = c.take m (h.trans h') := by
  simp only [take_def, Fin.take_take]

/-- Keeping the first `m ≤ n` boxes of `Chains.init c`, for a chain `c` through `n + 1` boxes,
keeps the first `m` boxes of `c`. -/
@[simp]
theorem take_init {m : ℕ} (h : m ≤ n) (c : Chains M (n + 1)) :
    c.init.take m h = c.take m (Nat.le_succ_of_le h) := by
  simp only [take_def, init_def, Fin.take_init]

/-- Restricting a chain through `n` boxes to its first `m + 1` boxes, then dropping the last of
these, keeps its first `m` boxes. -/
@[simp]
theorem init_take {m : ℕ} (h : m + 1 ≤ n) (c : Chains M n) :
    (c.take (m + 1) h).init = c.take m (Nat.le_of_succ_le h) := by
  rw [← take_eq_init, take_take]

end take

omit [CompactSpace M] [T2Space M] in
/-- Moving a chain along its orbits commutes with keeping its first `m` boxes. -/
theorem take_flowMove (φ : Flow ℝ M) (t : ℕ → ℝ) {n m : ℕ} (h : m ≤ n) (c : Chains M n) :
    (c.flowMove φ t).take m h = (c.take m h).flowMove φ t := by
  simp only [take_def, flowMove_def, Prod.mk.injEq, true_and]
  constructor <;> funext j <;> simp only [Fin.take_apply, Fin.val_castLE]

section continuous

omit [CompactSpace M] [T2Space M]

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {e : X → Chains M n}

/-- The entrance point `((e x).2.2 j).1` into box `j` of a continuous family of chains `e x`
depends continuously on `x`. -/
theorem continuous_entrance (he : Continuous e) (j : Fin n) :
    Continuous fun x ↦ ((e x).2.2 j).1 :=
  continuous_fst.comp ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp he)))

/-- The exit point `((e x).2.2 j).2` from box `j` of a continuous family of chains `e x` depends
continuously on `x`. -/
theorem continuous_exit (he : Continuous e) (j : Fin n) :
    Continuous fun x ↦ ((e x).2.2 j).2 :=
  continuous_snd.comp ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp he)))

end continuous

end Chains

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

/-- The pieces of box `j` do not read its transition time: for the data whose box `j` keeps its
entrance radius and its radius, they are those of `D`. -/
theorem segmentPieces_updateBox_self (j : ℕ) (T : ℝ) (γ' : (D.B j).unstable → (D.B j).stable)
    (X : Set ((D.B j).stable × (D.B j).unstable)) (t : ℝ) :
    (D.updateBox j (D.ρ₀ j) (D.r j) T).segmentPieces j γ' X t = D.segmentPieces j γ' X t := by
  rw [segmentPieces_def, segmentPieces_def, ρ₀_updateBox_self, r_updateBox_self]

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
  | k + 1 => {x | x.init ∈ pieceChains P I k ∧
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
    x ∈ D.pieceChains P I (k + 1) ↔ x.init ∈ D.pieceChains P I k ∧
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
  simp only [mem_pieceChains_succ, Chains.init_snoc, Fin.init_snoc, Fin.snoc_last]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A chain through the first `k + 1` boxes restricts to one through the first `k` boxes. -/
theorem init_mem_pieceChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.pieceChains P I (k + 1)) :
    x.init ∈ D.pieceChains P I k :=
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
        x.2.2 j ∈ P j x.1 (Fin.take j j.isLt.le x.2.1) (Fin.take j j.isLt.le x.2.2) (x.2.1 j) ∧
        (x.2.2 j).1 = negGradientFlow g hf (D.T j)
          (chainEnd x.1 (Fin.take j j.isLt.le x.2.2))
  | 0, x => by simp
  | k + 1, x => by
    rw [mem_pieceChains_succ, mem_pieceChains_iff, Fin.forall_fin_succ']
    simp only [Chains.init_fst, Chains.init_snd_fst, Chains.init_snd_snd]
    -- The two sides agree up to `Fin.init q j = q j.castSucc` and
    -- `Fin.take j _ (Fin.init q) = Fin.take j _ q`, which hold by definition.
    exact Iff.rfl

/-- **A chain follows the flow between its boxes** if each of its entrance points is the image
under `negGradientFlow g hf (T j)` of the last point of the chain through the boxes before it:
the condition that `BoxChainData.pieceChains` puts between consecutive boxes, without its
conditions on the parameters and on the pieces. -/
def FollowsFlow {k : ℕ} (x : Chains M k) : Prop :=
  ∀ j : Fin k, (x.2.2 j).1 = negGradientFlow g hf (D.T j)
    (chainEnd x.1 (Fin.take j j.isLt.le x.2.2))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem followsFlow_def {k : ℕ} {x : Chains M k} :
    D.FollowsFlow x ↔ ∀ j : Fin k, (x.2.2 j).1 = negGradientFlow g hf (D.T j)
      (chainEnd x.1 (Fin.take j j.isLt.le x.2.2)) :=
  Iff.rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- A chain through no box follows the flow. -/
@[simp]
theorem followsFlow_zero (x : Chains M 0) : D.FollowsFlow x :=
  fun j ↦ j.elim0

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **A chain through `k + 1` boxes follows the flow** exactly when it enters box `0` at the
image of its first point under `negGradientFlow g hf (T 0)`, and box `j + 1` at the image of its
exit point from box `j` under `negGradientFlow g hf (T (j + 1))`. -/
theorem followsFlow_succ_iff {k : ℕ} {x : Chains M (k + 1)} :
    D.FollowsFlow x ↔ (x.2.2 0).1 = negGradientFlow g hf (D.T 0) x.1 ∧
      ∀ j : Fin k, (x.2.2 j.succ).1 = negGradientFlow g hf (D.T (j + 1)) (x.2.2 j.castSucc).2 := by
  rw [followsFlow_def, Fin.forall_fin_succ]
  -- `chainEnd` on `Fin ↑0` and on `Fin ↑j.succ` reduces to the first point and to the exit point
  -- of box `j`, and `Fin.take _ _ q (Fin.last j) = q j.castSucc`, by definition.
  exact Iff.rfl

variable {D} in
omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The entrance point into box `0` of a chain that follows the flow is the image of its first
point under `negGradientFlow g hf (T 0)`. -/
theorem FollowsFlow.entrance_zero {k : ℕ} {x : Chains M (k + 1)} (h : D.FollowsFlow x) :
    (x.2.2 0).1 = negGradientFlow g hf (D.T 0) x.1 :=
  (D.followsFlow_succ_iff.1 h).1

variable {D} in
omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The first point of a chain that follows the flow and its entrance point into box `0` lie in
the same invariant sets of the flow. -/
theorem FollowsFlow.entrance_zero_mem_iff {k : ℕ} {x : Chains M (k + 1)} (h : D.FollowsFlow x)
    {S : Set M} (hS : IsInvariant (negGradientFlow g hf) S) : (x.2.2 0).1 ∈ S ↔ x.1 ∈ S := by
  rw [h.entrance_zero, hS.flow_apply_mem_iff]

variable {D} in
omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The entrance point into box `j + 1` of a chain that follows the flow is the image of its exit
point from box `j` under `negGradientFlow g hf (T (j + 1))`. -/
theorem FollowsFlow.entrance_succ {k : ℕ} {x : Chains M (k + 1)} (h : D.FollowsFlow x)
    (j : Fin k) :
    (x.2.2 j.succ).1 = negGradientFlow g hf (D.T (j + 1)) (x.2.2 j.castSucc).2 :=
  (D.followsFlow_succ_iff.1 h).2 j

variable {D} in
omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chain through the first `k` boxes of a chain through `k + 1` boxes that follows the flow
follows the flow. -/
theorem FollowsFlow.init {k : ℕ} {x : Chains M (k + 1)} (h : D.FollowsFlow x) :
    D.FollowsFlow x.init :=
  fun j ↦ h j.castSucc

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chains of `BoxChainData.pieceChains` follow the flow. -/
theorem followsFlow_of_mem_pieceChains {I : Set ℝ} {k : ℕ} {x : Chains M k}
    (hx : x ∈ D.pieceChains P I k) : D.FollowsFlow x :=
  fun j ↦ (D.mem_pieceChains_iff.1 hx j).2.2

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
    have hinit := eq_of_mem_pieceChains hP hx.1 hx'.1 h₁
      (by rw [Chains.init_snd_fst, Chains.init_snd_fst, h₂]) fun j ↦ hR (Fin.castSucc j)
    simp only [Chains.init_def, Prod.mk.injEq] at hinit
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
    have h := eq_of_mem_pieceChains_of_chainEnd_eq hP hinit hinit'
      (by rw [Chains.init_snd_fst, Chains.init_snd_fst, h₂])
      (D.chainEnd_init_eq_of_mem_pieceChains_succ hx hx' hlast)
      fun j ↦ hR (Fin.castSucc j)
    simp only [Chains.init_def, Prod.mk.injEq] at h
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

variable {D} in
/-- If the maps `Φ i` read the flow in their boxes, they still do after every radius is shrunk,
whatever the new entrance radii and transition times: the reading is asked only along orbits
that stay in the smaller boxes. -/
theorem ReadsFlow.of_le (hΦ : D.ReadsFlow) {ρ₀ r T : ℕ → ℝ} (hr : ∀ j, r j ≤ D.r j) :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).ReadsFlow := by
  intro i t y ht hy
  exact hΦ i t y ht fun u hu ↦
    closedBall_prod_closedBall_subset_of_le (hr i) (hy u hu)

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
    have hinit := chainEnd_eq_negGradientFlow hΦ hI hx.1
    rw [Chains.init_fst, Chains.init_snd_fst, Chains.init_snd_snd] at hinit
    rw [chainEnd_succ, D.snd_eq_negGradientFlow_fst hΦ hI hx, hx.2.2.2, hinit,
      Fin.sum_univ_castSucc, ← Flow.map_add, ← Flow.map_add]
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
        have hinit := D.chainEnd_eq_negGradientFlow hΦ hI hx.1
        rw [Chains.init_fst, Chains.init_snd_fst, Chains.init_snd_snd] at hinit
        rw [hx.2.2.2, hinit, Flow.map_add]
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

end BoxChainData

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
public import TauCeti.Dynamics.Flow.Stable

/-!
# Glued chains through several boxes

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of a `C²`
function `f` on a compact boundaryless manifold, and `c₀, c₁, …` critical points of `f`, with a
box chart `B j` (`SymplecticGeometry.NegGradientBoxChart`) at `c (j + 1)` for each `j`, a map
`Φ j` reading the flow in that box, and entrance and exit discs `γ j`, `η j` of the box. This
file defines the chains that one glues through the first `k` boxes: a point `x₀` and, for each
`j < k`, a one-box glued pair of box `j` (`SymplecticGeometry.boxGluingPairs` for `Φ j`, read on
`M` through the chart), of box time `t j`, whose entrance point is the image under `φ (T j)` of
the exit point of box `j - 1`, or of `x₀` for `j = 0`. The transition times `T j` are fixed.
The glued chains with transit times in `I` on the level `a` are those whose point `x₀` lies on
`{f = a}` and in the unstable set of `c₀`, and whose last point lies in the stable set of
`c (k + 1)`.

The chains are defined by one recursion on `k`, over a family of sets of pieces for each box
(`SymplecticGeometry.BoxChainData.pieceChains`), so that a chain through `k + 1` boxes is a chain
through the first `k` boxes followed by one piece at the last box: this is the step of the
induction on `k` that glues through several boxes. Along a chain with box times `≥ 0`, when each
`Φ j` reads the flow `φ` forward in its box (`SymplecticGeometry.BoxChainData.ReadsFlow`), every
point is on the orbit of `x₀`, and the chain is determined by `x₀` and its box times; so
injectivity of the gluing comes from the chain, as `φ` is a flow.

For the step from `k` to `k + 1` boxes the file also defines chains with box parameters
`τ j ≥ 0` in place of box times: box `j` is crossed in box time `-Real.log (τ j)` when
`τ j > 0`, and carries its broken pair, from the stable factor to the unstable factor, when
`τ j = 0`, as in the gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`. Their entrance discs
may change with the chain through the earlier boxes and with `τ j`, as the discs of
`SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow` do.

The shape of the chains follows Tau Ceti's model of the gluing through two boxes,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti.Analysis.Calculus.Morse.Gluing.Corner`), where the exits of the first box are carried
into the second by a transition map and glued there again.

## Main definitions

* `SymplecticGeometry.BoxChainData`: the critical points, box charts, readings of the flow,
  radii, discs and transition times along which one glues.
* `SymplecticGeometry.BoxChainData.chainEnd`: the last point of a chain.
* `SymplecticGeometry.BoxChainData.ReadsFlow`: each `Φ j` reads the flow forward in box `j`,
  through the point `SymplecticGeometry.NegGradientBoxChart.read` that the box chart reads.
* `SymplecticGeometry.BoxChainData.gluedPieces`: the pairs of points that a box reads as glued
  pairs of a given box time.
* `SymplecticGeometry.BoxChainData.pieceChains`: the chains through `k` boxes along a family of
  sets of pieces, with parameters in `I`, without conditions at their two ends.
* `SymplecticGeometry.BoxChainData.linkedChains`: those whose pieces are glued pairs, of box
  times in `I`.
* `SymplecticGeometry.BoxChainData.gluedChains`: those that start on a level in the unstable set
  of `c₀` and end in the stable set of `c (k + 1)`.
* `SymplecticGeometry.BoxChainData.boxPieces`: the glued pairs of a box with a parameter
  `τ > 0`, and its broken pair for `τ ≤ 0`.
* `SymplecticGeometry.BoxChainData.paramChains`: the chains through `k` boxes with box
  parameters in `I`, along a family of entrance discs.

## Main results

* `SymplecticGeometry.BoxChainData.mem_pieceChains_iff`: membership in the chains, box by box.
* `SymplecticGeometry.BoxChainData.mem_pieceChains_snoc`,
  `SymplecticGeometry.BoxChainData.mem_gluedChains_snoc`: the step from `k` to `k + 1` boxes.
* `SymplecticGeometry.BoxChainData.mem_gluedChains_zero`: for `k = 0` the glued chains are the
  points of the level `a` on orbits from `c₀` to `c₁`.
* `SymplecticGeometry.BoxChainData.chainEnd_eq_negGradientFlow`: the last point of a chain is
  on the orbit of its first point, after the sum of its transition and box times, and
  `SymplecticGeometry.BoxChainData.exists_eq_negGradientFlow_of_mem_linkedChains`: so is each of
  its points.
* `SymplecticGeometry.BoxChainData.eq_of_mem_pieceChains`: a chain is determined by its first
  point and its parameters when each piece is determined by its entrance point, and so
  `SymplecticGeometry.BoxChainData.eq_of_mem_linkedChains`: a chain is determined by its first
  point and its box times.
* `SymplecticGeometry.BoxChainData.mem_paramChains_const_iff`: with positive parameters and fixed
  discs, the chains with box parameters are those of `linkedChains`.
* `SymplecticGeometry.BoxChainData.mem_stableSet_and_mem_unstableSet_of_mem_paramChains`,
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_paramChains`:
  a box with parameter `0` is broken at its critical point, and one with a positive parameter is
  not.
* `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains`: a chain with box parameters is
  determined by its first point and its parameters.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces`: the pieces of one box,
  chosen continuously in its parameter and along a continuous family of entrance discs, read on
  `M`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Function Metric Set TauCeti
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
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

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

/-- The glued pieces of box `j` of box time `t` along the entrance disc `γ'`: the pairs of points
of `M` that box `j` reads as one-box glued pairs of box time `t`
(`SymplecticGeometry.boxGluingPairs`) from the entrance disc `γ'` to the exit disc `η j`. -/
def gluedPieces (j : ℕ) (γ' : (D.B j).unstable → (D.B j).stable) (t : ℝ) : Set (M × M) :=
  {q | ∃ y ∈ boxGluingPairs (D.Φ j) (D.r j) (D.ρ₀ j) (D.ρ₀' j) {t} γ' (D.η j),
    q = ((D.B j).read y.1, (D.B j).read y.2)}

theorem mem_gluedPieces {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable} {t : ℝ} {q : M × M} :
    q ∈ D.gluedPieces j γ' t ↔
      ∃ y ∈ boxGluingPairs (D.Φ j) (D.r j) (D.ρ₀ j) (D.ρ₀' j) {t} γ' (D.η j),
        q = ((D.B j).read y.1, (D.B j).read y.2) :=
  Iff.rfl

/-- The chains through the first `k` boxes along the piece sets `P` with parameters in `I`:
triples `(x₀, τ, p)` of a point `x₀`, parameters `τ j ∈ I` and, for each box `j < k`, a pair
`p j ∈ P j x₀ τ' p' (τ j)` of an entrance and an exit point, where `(x₀, τ', p')` is the chain
through the first `j` boxes, whose entrance point is the image under
`negGradientFlow g hf (T j)` of the last point of that chain. No condition is put on `x₀` and on
the last point. The chains of `BoxChainData.linkedChains` and of `BoxChainData.paramChains` are
the instances of this recursion. -/
def pieceChains (P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M))
    (I : Set ℝ) : (k : ℕ) → Set (M × (Fin k → ℝ) × (Fin k → M × M))
  | 0 => univ
  | k + 1 => {x | (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ pieceChains P I k ∧
      x.2.1 (Fin.last k) ∈ I ∧
      x.2.2 (Fin.last k) ∈ P k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) ∧
      (x.2.2 (Fin.last k)).1 = negGradientFlow g hf (D.T k) (chainEnd x.1 (Fin.init x.2.2))}

variable {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
@[simp]
theorem mem_pieceChains_zero {I : Set ℝ} (x : M × (Fin 0 → ℝ) × (Fin 0 → M × M)) :
    x ∈ D.pieceChains P I 0 :=
  mem_univ x

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chains through `k + 1` boxes, unfolded once. -/
theorem mem_pieceChains_succ {I : Set ℝ} {k : ℕ}
    {x : M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)} :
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
    {x : M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)} (hx : x ∈ D.pieceChains P I (k + 1)) :
    (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ D.pieceChains P I k :=
  hx.1

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Membership in the chains, box by box.** `(x₀, τ, p)` is a chain through `k` boxes along
`P` with parameters in `I` exactly when, for each `j < k`, `τ j ∈ I`, `p j` lies in the piece set
that `P j` gives for the chain through the first `j` boxes and the parameter `τ j`, and the
entrance point of `p j` is the image under `negGradientFlow g hf (T j)` of the last point of
that chain. -/
theorem mem_pieceChains_iff {I : Set ℝ} :
    ∀ {k : ℕ} {x : M × (Fin k → ℝ) × (Fin k → M × M)}, x ∈ D.pieceChains P I k ↔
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
/-- **A chain is determined by its first point and its parameters** if each piece is: if two
pieces of box `j` in the same piece set `P j x₀ τ p s`, with `s ∈ I`, that have the same entrance
point are equal, then two chains along `P` through `k` boxes with the same first point and the
same parameters are equal. -/
theorem eq_of_mem_pieceChains {I : Set ℝ}
    (hP : ∀ j x₀ τ p s, s ∈ I → ∀ q ∈ P j x₀ τ p s, ∀ q' ∈ P j x₀ τ p s, q.1 = q'.1 → q = q') :
    ∀ {k : ℕ} {x x' : M × (Fin k → ℝ) × (Fin k → M × M)},
      x ∈ D.pieceChains P I k → x' ∈ D.pieceChains P I k → x.1 = x'.1 → x.2.1 = x'.2.1 →
        x = x'
  | 0, x, x', _, _, h₁, h₂ => Prod.ext h₁ (Prod.ext h₂ (funext fun j ↦ j.elim0))
  | k + 1, x, x', hx, hx', h₁, h₂ => by
    have hinit := eq_of_mem_pieceChains hP hx.1 hx'.1 h₁ (by rw [h₂])
    simp only [Prod.mk.injEq] at hinit
    obtain ⟨-, hs, hq, hfst⟩ := hx
    obtain ⟨-, -, hq', hfst'⟩ := hx'
    rw [← h₂, ← h₁, ← hinit.2.2] at hq'
    rw [← h₁, ← hinit.2.2] at hfst'
    have hlast := hP _ _ _ _ _ hs _ hq _ hq' (hfst.trans hfst'.symm)
    refine Prod.ext h₁ (Prod.ext h₂ ?_)
    rw [← Fin.snoc_init_self x.2.2, ← Fin.snoc_init_self x'.2.2, hinit.2.2, hlast]

/-- The chains through the first `k` boxes with box times in `I`: the chains of
`BoxChainData.pieceChains` whose piece of box `j` is a one-box glued pair of box `j` of box time
`t j` (`BoxChainData.gluedPieces`) along the entrance disc `γ j`. -/
abbrev linkedChains (I : Set ℝ) (k : ℕ) : Set (M × (Fin k → ℝ) × (Fin k → M × M)) :=
  D.pieceChains (fun j _ _ _ t ↦ D.gluedPieces j (D.γ j) t) I k

/-- The glued chains through the first `k` boxes with box times in `I` on the level `a`: the
chains `(x₀, t, p)` of `linkedChains` with `f x₀ = a` and `x₀` in the unstable set of `c 0`,
whose last point lies in the stable set of `c (k + 1)`. -/
def gluedChains (I : Set ℝ) (a : ℝ) (k : ℕ) : Set (M × (Fin k → ℝ) × (Fin k → M × M)) :=
  {x | x ∈ D.linkedChains I k ∧ f x.1 = a ∧ x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∧
    chainEnd x.1 x.2.2 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1))}

theorem mem_gluedChains_iff {I : Set ℝ} {a : ℝ} {k : ℕ}
    {x : M × (Fin k → ℝ) × (Fin k → M × M)} :
    x ∈ D.gluedChains I a k ↔ x ∈ D.linkedChains I k ∧ f x.1 = a ∧
      x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∧
      chainEnd x.1 x.2.2 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) :=
  Iff.rfl

/-- The glued chains are monotone in the set of box times. -/
theorem gluedChains_mono {I J : Set ℝ} (hIJ : I ⊆ J) (a : ℝ) (k : ℕ) :
    D.gluedChains I a k ⊆ D.gluedChains J a k :=
  fun _ hx ↦ ⟨D.pieceChains_mono hIJ k hx.1, hx.2⟩

/-- **No box.** The glued chains through no box are the points of the level `a` on orbits from
`c 0` to `c 1`. -/
@[simp]
theorem mem_gluedChains_zero {I : Set ℝ} {a : ℝ} {x : M × (Fin 0 → ℝ) × (Fin 0 → M × M)} :
    x ∈ D.gluedChains I a 0 ↔ f x.1 = a ∧
      x.1 ∈ (negGradientFlow g hf).unstableSet (D.c 0) ∩
        (negGradientFlow g hf).stableSet (D.c 1) := by
  simp [mem_gluedChains_iff]

/-- **The step from `k` to `k + 1` boxes, for glued chains.** A glued chain through `k + 1` boxes
is a chain through the first `k` boxes that starts on the level `a` in the unstable set of `c 0`,
followed by a glued pair of box `k` whose entrance point is the image of the last point of the
shorter chain under the transition, and whose exit point lies in the stable set of `c (k + 2)`. -/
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
  simp only [mem_gluedChains_iff, mem_pieceChains_snoc, mem_gluedPieces, chainEnd_succ,
    Fin.snoc_last]
  tauto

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
then the exit point of a glued piece of box `j` of box time `t ≥ 0` is the image of its entrance
point under the flow for the time `t`. -/
theorem snd_eq_negGradientFlow_fst_of_mem_gluedPieces (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {t : ℝ} (ht : 0 ≤ t) {q : M × M}
    (hq : q ∈ D.gluedPieces j γ' t) : q.2 = negGradientFlow g hf t q.1 := by
  obtain ⟨y, hy, rfl⟩ := D.mem_gluedPieces.1 hq
  obtain ⟨t, rfl, w, -, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hy
  rw [← heq, hΦ j _ _ ht hseg]

/-- If each `Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`),
then in a chain with box times `≥ 0` the exit point of each box is the image of its entrance
point under the flow for the box time. -/
theorem snd_eq_negGradientFlow_fst
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ∀ {k : ℕ} {x : M × (Fin k → ℝ) × (Fin k → M × M)},
      x ∈ D.linkedChains I k → ∀ j, (x.2.2 j).2 = negGradientFlow g hf (x.2.1 j) (x.2.2 j).1
  | 0, _, _, j => j.elim0
  | k + 1, x, hx, j => by
    induction j using Fin.lastCases with
    | last => exact D.snd_eq_negGradientFlow_fst_of_mem_gluedPieces hΦ (hI hx.2.1) hx.2.2.1
    | cast j => exact snd_eq_negGradientFlow_fst hΦ hI hx.1 j

/-- **A chain lies on one orbit.** If each `Φ j` reads the negative gradient flow
forward in box `j` (`BoxChainData.ReadsFlow`) and the box times are `≥ 0`, then the last point
of a chain `(x₀, t, p)` through `k` boxes is the image of `x₀` under the flow for the sum of
the transition times `T j` and the box times `t j`. -/
theorem chainEnd_eq_negGradientFlow
    (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ∀ {k : ℕ} {x : M × (Fin k → ℝ) × (Fin k → M × M)},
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
    ∀ {k : ℕ} {x : M × (Fin k → ℝ) × (Fin k → M × M)},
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
    {x x' : M × (Fin k → ℝ) × (Fin k → M × M)} (hx : x ∈ D.linkedChains I k)
    (hx' : x' ∈ D.linkedChains I k) (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1) : x = x' :=
  D.eq_of_mem_pieceChains (fun _ _ _ _ _ hs q hq q' hq' hfst ↦ Prod.ext hfst (by
    rw [D.snd_eq_negGradientFlow_fst_of_mem_gluedPieces hΦ (hI hs) hq,
      D.snd_eq_negGradientFlow_fst_of_mem_gluedPieces hΦ (hI hs) hq', hfst])) hx hx' h₁ h₂


/-! ### Chains with box parameters

In the chains above, box `j` is crossed in box time `t j` along the fixed entrance disc `γ j`.
For the step from `k` to `k + 1` boxes, one parametrizes box `j` instead by `τ j ≥ 0`, the box
time being `-Real.log (τ j)` for `τ j > 0`, and lets the face `τ j = 0` carry the broken pair of
box `j`: the point `(γ 0, 0)` of the entrance disc on the stable factor and the point `(0, η 0)`
of the exit disc on the unstable factor, the value at `τ = 0` of the gluing parametrization
`SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`. The entrance disc of
box `j` is given by a family `Γ j x₀ τ' p s`, which may depend on the chain `(x₀, τ', p)` through
the first `j` boxes and on the parameter `s` of box `j`; the constant family `fun j _ _ _ _ ↦ γ j`
gives back the chains above (`BoxChainData.mem_paramChains_const_iff`). -/

/-- The pieces of box `j` with parameter `τ` along the entrance disc `γ'`: for `τ > 0`, the glued
pieces of box time `-Real.log τ` (`BoxChainData.gluedPieces`); for `τ ≤ 0`, the one broken pair
of box `j`, read from `(γ' 0, 0)` on the stable factor and `(0, η j 0)` on the unstable
factor. -/
noncomputable def boxPieces (j : ℕ) (γ' : (D.B j).unstable → (D.B j).stable) (τ : ℝ) :
    Set (M × M) :=
  if 0 < τ then D.gluedPieces j γ' (-Real.log τ)
  else {((D.B j).read (γ' 0, 0), (D.B j).read (0, D.η j 0))}

theorem boxPieces_of_pos {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable} {τ : ℝ}
    (hτ : 0 < τ) : D.boxPieces j γ' τ = D.gluedPieces j γ' (-Real.log τ) :=
  ite_eq_left hτ

theorem boxPieces_of_nonpos {j : ℕ} {γ' : (D.B j).unstable → (D.B j).stable} {τ : ℝ}
    (hτ : τ ≤ 0) :
    D.boxPieces j γ' τ = {((D.B j).read (γ' 0, 0), (D.B j).read (0, D.η j 0))} :=
  ite_eq_right hτ.not_gt

variable
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- The chains through the first `k` boxes with box parameters in `I`, along the entrance discs
`Γ`: the chains of `BoxChainData.pieceChains` whose piece of box `j` is a piece of box `j` with
parameter `τ j` (`BoxChainData.boxPieces`) along the entrance disc `Γ j x₀ τ' p' (τ j)`, where
`(x₀, τ', p')` is the chain through the first `j` boxes. -/
noncomputable abbrev paramChains (I : Set ℝ) (k : ℕ) : Set (M × (Fin k → ℝ) × (Fin k → M × M)) :=
  D.pieceChains (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) s) I k

/-- **Positive parameters and fixed discs give the chains of `linkedChains`.** For the constant
family of entrance discs `γ j` and parameters in `I ⊆ (0, ∞)`, `(x₀, τ, p)` is a chain with box
parameters in `I` exactly when every `τ j` lies in `I` and `(x₀, -log ∘ τ, p)` is a chain of
`BoxChainData.linkedChains`, with box times `-Real.log (τ j)`. -/
theorem mem_paramChains_const_iff {I : Set ℝ} (hI : I ⊆ Ioi 0) {k : ℕ}
    {x : M × (Fin k → ℝ) × (Fin k → M × M)} :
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
is `≤ 0`, the piece of box `j` is the broken pair: the points that box `j` reads as `(γ' 0, 0)`
and `(0, η j 0)`, for the entrance disc `γ'` that `Γ j` gives for the chain through the first
`j` boxes. -/
theorem apply_eq_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : M × (Fin k → ℝ) × (Fin k → M × M)} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0) :
    x.2.2 j = ((D.B j).read (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
        (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0, 0),
      (D.B j).read (0, D.η j 0)) := by
  have hq := (D.mem_pieceChains_iff.1 hx j).2.1
  rwa [D.boxPieces_of_nonpos hj, mem_singleton_iff] at hq

/-- **The face of a vanishing parameter, in the stable and unstable sets.** Suppose that the
points that box `j` reads in its box of radius `r j` on the stable factor lie in the stable
set of `c (j + 1)`, and those on the unstable factor in its unstable set, and that the entrance
disc that `Γ j` gives for the chain through the first `j` boxes and the exit disc `η j` send `0`
into the ball of radius `r j`. Then in a chain with box parameters whose parameter `τ j` is
`≤ 0`, the entrance point of box `j` lies in the stable set of `c (j + 1)` and the exit point in
its unstable set. -/
theorem mem_stableSet_and_mem_unstableSet_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : M × (Fin k → ℝ) × (Fin k → M × M)} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hΓ : ‖Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0‖ ≤ D.r j)
    (hη : ‖D.η j 0‖ ≤ D.r j) :
    (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (x.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  rw [D.apply_eq_of_mem_paramChains hx hj]
  exact ⟨hS _ hΓ, hU _ hη⟩

/-- **Off the face, a piece is not broken.** Let `Φ j` be a semiflow on the box of radius `r j`
whose time-`v` maps, `0 < v ≤ 1`, satisfy `SymplecticGeometry.FlowConeEstimates`, let the points
that box `j` reads in that box lie in the stable set of `c (j + 1)` only on the stable factor and
in its unstable set only on the unstable factor, let the entrance disc that `Γ j` gives for the
chain through the first `j` boxes map the ball of radius `ρ₀ j ≤ r j` into the box and let the
exit disc miss the fixed point: `η j 0 ≠ 0`. Then in a chain with box parameters whose parameter
`τ j` lies in `(0, 1]`, if the entrance point of box `j` lies in the stable set of `c (j + 1)`,
its exit point does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : M × (Fin k → ℝ) × (Fin k → M × M)} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ∈ Ioc 0 1) (hΦ : IsBoxSemiflow (D.Φ j) (D.r j)) {S : ℝ≥0}
    (hΦs : FlowConeEstimates (D.Φ j) (D.r j) S) (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hS : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j),
      (D.B j).read y ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) → y.2 = 0)
    (hU : ∀ y ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j),
      (D.B j).read y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) → y.1 = 0)
    (hΓ : MapsTo (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j))
      (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hη : D.η j 0 ≠ 0)
    (hs : (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))) :
    (x.2.2 j).2 ∉ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  intro hu
  have hq := (D.mem_pieceChains_iff.1 hx j).2.1
  rw [D.boxPieces_of_pos hj.1] at hq
  obtain ⟨y, hy, hxy⟩ := D.mem_gluedPieces.1 hq
  obtain ⟨t, rfl, w, hw, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hy
  have hlog : 0 ≤ -Real.log (x.2.1 j) := neg_nonneg.2 (Real.log_nonpos hj.1.le hj.2)
  rw [hxy] at hs hu
  have hw0 := hS _ ⟨hΓ hw, closedBall_subset_closedBall hρ₀r hw⟩ hs
  have hz0 := hU _ (heq ▸ hseg _ ⟨hlog, le_rfl⟩) hu
  exact ne_of_mem_boxGluingPairs hΦ hΦs hρ₀r (singleton_subset_iff.2 hlog) hΓ hη hy
    _ _ (by simp only at hw0 hz0; rw [hw0, hz0])

/-- **A chain with box parameters is determined by its first point and its parameters.** If each
`Φ j` reads the negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`) and the
parameters lie in `[0, 1]`, two chains with box parameters through `k` boxes with the same first
point and the same parameters are equal: a piece with parameter `τ j > 0` is determined by its
entrance point, and one with `τ j = 0` by the discs. -/
theorem eq_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Icc 0 1) {k : ℕ}
    {x x' : M × (Fin k → ℝ) × (Fin k → M × M)} (hx : x ∈ D.paramChains Γ I k)
    (hx' : x' ∈ D.paramChains Γ I k) (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1) : x = x' := by
  refine D.eq_of_mem_pieceChains (fun j x₀ τ p s hs q hq q' hq' hfst ↦ ?_) hx hx' h₁ h₂
  rcases (hI hs).1.eq_or_lt with hs0 | hs0
  · rw [D.boxPieces_of_nonpos hs0.ge, mem_singleton_iff] at hq hq'
    rw [hq, hq']
  · -- Both pieces are glued pairs with the same entrance point and the same box time.
    have hlog : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs0.le (hI hs).2)
    rw [D.boxPieces_of_pos hs0] at hq hq'
    refine Prod.ext hfst ?_
    rw [D.snd_eq_negGradientFlow_fst_of_mem_gluedPieces hΦ hlog hq,
      D.snd_eq_negGradientFlow_fst_of_mem_gluedPieces hΦ hlog hq', hfst]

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
(`BoxChainData.boxPieces`): a glued pair of box time `-Real.log τ` read on `M` for `τ > 0`, and
the broken pair of box `j` for `τ = 0`.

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
      ∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ A, F (τ, p) ∈ D.boxPieces j (γ' p) τ := by
  set box := closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)
  obtain ⟨T₀, F, hFc, hFs, hF0⟩ := exists_continuousOn_flow_mem_box_and_flow_mem_graph hΦ hΦc
    hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hSS' hρ₀' (h := fun _ ↦ D.η j) hγ hγr (fun _ _ ↦ hη)
    (fun _ _ ↦ hηr) hγc (fun _ _ ↦ continuousOn_const)
  set T := max T₀ 0
  have hT : Real.exp (-T) ≤ Real.exp (-T₀) := Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))
  have hT1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))
  set I := Icc 0 (Real.exp (-T)) ×ˢ A
  have hI : I ⊆ Icc 0 (Real.exp (-T₀)) ×ˢ A := prod_mono (Icc_subset_Icc_right hT) le_rfl
  -- Both points of `F (τ, p)` lie in the box: for `τ > 0` they are the ends of an orbit segment
  -- in the box, and for `τ = 0` they are the points of the discs over `0`.
  have hbox : ∀ q ∈ I, (F q).1 ∈ box ∧ (F q).2 ∈ box := by
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [hF0 p hp]
      exact ⟨⟨hγr p hp (mem_closedBall_self hρ₀.le), mem_closedBall_self (hρ₀.le.trans hρ₀r)⟩,
        ⟨mem_closedBall_self (hρ₀.le.trans hρ₀r), hηr (mem_closedBall_self hρ₀'.le)⟩⟩
    · obtain ⟨w, hw, hseg, z, -, heq, hF⟩ := hFs τ ⟨hτ0, hτ.2.trans hT⟩ p hp
      have hlog : 0 ≤ -Real.log τ := neg_nonneg.2 (Real.log_nonpos hτ0.le (hτ.2.trans hT1))
      rw [hF]
      refine ⟨⟨hγr p hp hw, closedBall_subset_closedBall hρ₀r hw⟩, ?_⟩
      rw [← heq]
      exact hseg _ ⟨hlog, le_rfl⟩
  have hrc : ContinuousOn (D.B j).read box := (D.B j).continuousOn_read hread
  refine ⟨T, le_max_right _ _, fun q ↦ ((D.B j).read (F q).1, (D.B j).read (F q).2),
    (hrc.comp (continuous_fst.comp_continuousOn (hFc.mono hI)) fun q hq ↦ (hbox q hq).1).prodMk
      (hrc.comp (continuous_snd.comp_continuousOn (hFc.mono hI)) fun q hq ↦ (hbox q hq).2),
    fun τ hτ p hp ↦ ?_⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · dsimp only
    rw [D.boxPieces_of_nonpos le_rfl, hF0 p hp, mem_singleton_iff]
  · obtain ⟨w, hw, hseg, z, hz, heq, hF⟩ := hFs τ ⟨hτ0, hτ.2.trans hT⟩ p hp
    rw [D.boxPieces_of_pos hτ0]
    exact D.mem_gluedPieces.2 ⟨F (τ, p), mem_boxGluingPairs.2
      ⟨_, rfl, w, hw, hseg, z, hz, heq, hF⟩, rfl⟩

end BoxChainData

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainExits
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamCube
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.ExitGraphs
import SymplecticGeometry.Data.Fin.Tuple.Set
public import SymplecticGeometry.Data.Fin.Tuple.PadEnds
import TauCeti.Topology.Homeomorph.CompactQuotient
import TauCeti.Topology.Homeomorph.SetCongr
import SymplecticGeometry.Topology.Homeomorph.Closure

/-!
# The step of the gluing through one more box: its chains, its disc and its charts

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes. `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ`
extends a continuous family `P` of chains through the first `k + 1` boxes to a family `P'`
through the first `k + 2`. This file sets up the two objects that the step through box `k + 1`
needs in order to describe the image of `P'` without referring to `P'`:

* the set `SymplecticGeometry.BoxChainData.succChains` of chains through the first `k + 2`
  boxes that continue a chain of a given set `G` and whose last piece enters box `k + 1` at a
  point of small slice coordinate;
* the entrance disc `SymplecticGeometry.BoxChainData.succDisc` of box `k + 1`, fixed on every
  chain through the first `k + 1` boxes from a member map on chains and the discs `Γ'` of the
  transition, at the slice of the point to which the transition carries the end of the chain.

`SymplecticGeometry.BoxChainData.succDisc_eq` shows that on the chains of `P` that the step
uses, this disc is the disc `Γ'` that the step asks for, so that the family of discs updated at
box `k + 1` by `succDisc` meets the hypothesis on the discs of
`exists_continuousOn_mem_paramChains_succ_of_discs`.
`SymplecticGeometry.BoxChainData.image_eq_succChains` shows that, when the disc of box `k + 1`
is `succDisc`, the family `P'` maps the positive part of its cube onto `succChains` of the image
`G` of the positive part of the cube of `P`.

`SymplecticGeometry.BoxChainData.IsParamChart` bundles part of the hypothesis that the induction
over the boxes carries from one box to the next: a map `P` that parametrizes a set `G` of chains
through the first `k + 1` boxes by a corner cube `K`, continuous and injective on `K`, with the
faces of `K` at the broken chains. Then `P` is a homeomorphism from `K` onto the closure of `G`
(`IsParamChart.exists_homeomorph`), by `ContinuousOn.exists_homeomorph_closure_image_of_injOn`,
since `K` is compact and lies in the closure of its positive part. The rest of that hypothesis,
the exit graphs of the last box along `P`, is in `ParamChainChart/ExitGraphs.lean`.
`SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance` says that two values of `P` with
the same parameter `y` and the same first `k` box parameters whose last pieces enter box `k` at
the same point agree up to their last piece.
`SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast` says that, when the last box
parameter vanishes, the first point and the first `k` pieces of a value of `P` do not depend on
the vector `v` from which the last exit point is read.

The step itself, `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`, is in
`ParamChainChart/Succ.lean`.

## Main definitions

* `SymplecticGeometry.BoxChainData.succChains`: the chains through the first `k + 2` boxes,
  with box parameters in `(0, a]`, that continue a chain of `G` and enter box `k + 1` at a point
  whose slice coordinate has norm at most `δ`.
* `SymplecticGeometry.BoxChainData.succDisc`: the entrance disc of box `k + 1` on a chain
  through the first `k + 1` boxes.
* `SymplecticGeometry.BoxChainData.IsParamChart`: a parametrization of a set of chains by a
  corner cube.
* `SymplecticGeometry.BoxChainData.IsPadEndsChart`: a map to chains that is a chart `P` with
  zeros put at the ends of its box parameters, read piece by piece.
* `SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance`: the first point and the first
  `k` pieces of a value of `P` are determined by `y`, the first `k` box parameters and the
  entrance point of the last piece.
* `SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast`: when the last box
  parameter vanishes, the first point and the first `k` pieces of a value of `P` do not depend
  on the unstable vector `v`, which gives the exit point of the last piece.

## Main results

* `SymplecticGeometry.BoxChainData.isDeterminedByLastEntrance_zero`: every map whose values are
  chains through one box has this property, since the first point is the entrance point moved
  back by the transition time `D.T 0`.
* `SymplecticGeometry.BoxChainData.isIndependentOfExitAtBrokenLast_zero`: a map whose values at
  `τ = 0` are the broken chains of `SymplecticGeometry.BoxChainData.exists_isParamChart_zero`
  has the property `IsIndependentOfExitAtBrokenLast`.
* `SymplecticGeometry.BoxChainData.succDisc_eq`: on a chain of `P` at the exit coordinate
  `ν (τ k) (m (τ, y)) s u` that the transition carries to the point read from
  `(Γ' (τ k) (m (τ, y)) s u, u)`, of slice `s`, the disc `succDisc` is `Γ' (τ k) (m (τ, y)) s`.
* `SymplecticGeometry.BoxChainData.apply_eq_of_eq_succDisc`: the same over the whole cube of the
  step, in the form that `exists_continuousOn_mem_paramChains_succ_of_discs` asks of the discs.
* `SymplecticGeometry.BoxChainData.image_eq_succChains`: the image of the positive part of the
  cube under `P'` is `succChains G`.
* `SymplecticGeometry.BoxChainData.IsParamChart.mono`: a parametrization of chains by the cube
  `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` restricts, for a compact `S₀ ⊆ S`, to one by
  `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of the image of the positive part of that cube.
* `SymplecticGeometry.BoxChainData.IsParamChart.image_eq_closure`: such a parametrization maps
  the cube onto the closure of the chains.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_homeomorph`: such a parametrization is
  a homeomorphism from the cube onto the closure of the chains.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_homeomorph_padEnds`: restricted to the
  face of the cube where the first box parameter vanishes if the first box sits at the start of
  the trajectory and the last one vanishes if the last box sits at its end, and the other
  coordinates lie in compact sets (`{0}` for the last free coordinate at an end with a box), such
  a parametrization is a homeomorphism
  from `[0, a'] ^ k × S₀ × K` onto the chains of that face, with box parameters `τ` padded by
  `Fin.padEnds`. `IsParamChart.mem_segmentPieces_of_pos` reads the pieces of its chains at
  positive box parameters as orbit segments.
* `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add`,
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos`:
  moving the exit point of one piece along its orbit by a time `t`, forward when the moved
  orbit segment stays in its box, and backward with no condition. The moves of the entrance of
  one piece, of the last exit or entrance of a chain of `paramChains` and of the passage between
  two boxes are in `ParamChainPassage.lean`, and the moves of the last exit point of a value of
  a parametrization along its orbit in `ParamChainMove/Basic.lean`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Set Topology TauCeti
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
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- The chains through the first `k + 2` boxes along the discs `Γ` with box parameters in
`(0, a]` (`BoxChainData.paramChains`) that continue a chain of `G`, that is, whose first point
and first `k + 1` box parameters and pieces form a chain of `G`, and whose last piece enters
box `k + 1` at a point `e` with `‖pr (readStable e)‖ ≤ δ`, where `readStable` is the stable
coordinate in the chart of box `k + 1`. -/
def succChains {W : Type*} [Norm W] {k : ℕ} (G : Set (Chains M (k + 1)))
    (Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
    (a δ : ℝ) (pr : (D.B (k + 1)).stable → W) : Set (Chains M (k + 2)) :=
  {x | x ∈ D.paramChains Γ (Ioc 0 a) (k + 2) ∧
    x.init ∈ G ∧
    ‖pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)‖ ≤ δ}

theorem mem_succChains_iff {W : Type*} [Norm W] {k : ℕ} {G : Set (Chains M (k + 1))}
    {a δ : ℝ} {pr : (D.B (k + 1)).stable → W} {x : Chains M (k + 2)} :
    x ∈ D.succChains G Γ a δ pr ↔ x ∈ D.paramChains Γ (Ioc 0 a) (k + 2) ∧
      x.init ∈ G ∧
      ‖pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)‖ ≤ δ :=
  Iff.rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The entrance disc of box `k + 1` on a chain `(x₀, τ, p)` through the first `k + 1` boxes,
for every box parameter of box `k + 1`: the disc `Γ' (τ k) (μ (x₀, τ, p)) s`, where `s` is the
image under `pr` of the stable coordinate, in the chart of box `k + 1`, of the point to which
the transition `negGradientFlow g hf (D.T (k + 1))` carries the end of the chain. -/
noncomputable def succDisc {X W : Type*} {k : ℕ} (μ : Chains M (k + 1) → X)
    (Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable)
    (pr : (D.B (k + 1)).stable → W) :
    M → (Fin (k + 1) → ℝ) → (Fin (k + 1) → M × M) → ℝ →
      (D.B (k + 1)).unstable → (D.B (k + 1)).stable :=
  fun x₀ τ p _ ↦ Γ' (τ (Fin.last k)) (μ (x₀, τ, p))
    (pr ((D.B (k + 1)).readStable (negGradientFlow g hf (D.T (k + 1)) (chainEnd x₀ p))))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem succDisc_apply {X W : Type*} {k : ℕ} (μ : Chains M (k + 1) → X)
    (Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable)
    (pr : (D.B (k + 1)).stable → W) (x₀ : M) (τ : Fin (k + 1) → ℝ) (p : Fin (k + 1) → M × M)
    (t : ℝ) :
    D.succDisc μ Γ' pr x₀ τ p t = Γ' (τ (Fin.last k)) (μ (x₀, τ, p))
      (pr ((D.B (k + 1)).readStable (negGradientFlow g hf (D.T (k + 1)) (chainEnd x₀ p)))) :=
  (rfl)

/-- **The disc of the step through box `k + 1`, on the chains of the step.** Let `P (τ, y, v)`,
for `τ ∈ [0, a] ^ (k + 1)`, `y ∈ S` and `‖v‖ ≤ r k`, be chains through the first `k + 1` boxes
with box parameters `τ`, whose last exit point is read in box `k` from
`(h (m (τ, y)) (τ k) v, v)`, and let `μ` be a member map on chains with
`μ (P (τ, y, v)) = m (τ, y)`. Let `τ ∈ [0, a] ^ (k + 1)`, `y ∈ S`, `s` and `u` be such that
`v = ν (τ k) (m (τ, y)) s u` has norm at most `r k`, the transition carries the exit read from
`(h (m (τ, y)) (τ k) v, v)` to the point read from `(Γ' (τ k) (m (τ, y)) s u, u)`, this pair
lies in the domain where box `k + 1` reads points, and `pr (Γ' (τ k) (m (τ, y)) s u) = s`.
Then the disc `succDisc μ Γ' pr` on the chain `P (τ, y, v)` is `Γ' (τ k) (m (τ, y)) s`, at
every box parameter of box `k + 1`. -/
theorem succDisc_eq {X Y W : Type*} {k : ℕ} {a : ℝ} {S : Set Y}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    {pr : (D.B (k + 1)).stable → W}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    (hPτ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v))
    (hμ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {s : W}
    {u : (D.B (k + 1)).unstable}
    (hνr : ν (τ (Fin.last k)) (m (τ, y)) s u ∈ closedBall (0 : (D.B k).unstable) (D.r k))
    (hflow : negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
        (h (m (τ, y)) (τ (Fin.last k)) (ν (τ (Fin.last k)) (m (τ, y)) s u),
          ν (τ (Fin.last k)) (m (τ, y)) s u)) =
        (D.B (k + 1)).read (Γ' (τ (Fin.last k)) (m (τ, y)) s u, u))
    (hq : (D.B (k + 1)).addL (Γ' (τ (Fin.last k)) (m (τ, y)) s u, u) ∈ (D.B (k + 1)).q.target)
    (hpr : pr (Γ' (τ (Fin.last k)) (m (τ, y)) s u) = s) (t : ℝ) :
    D.succDisc μ Γ' pr (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
        (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
      Γ' (τ (Fin.last k)) (m (τ, y)) s := by
  set x := P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)
  have hx : (x.1, τ, x.2.2) = x := by rw [← hPτ τ hτ y hy _ hνr]
  rw [succDisc_apply, hx, hμ τ hτ y hy _ hνr, chainEnd_succ, hPh τ hτ y hy _ hνr, hflow,
    NegGradientBoxChart.readStable_read _ hq]
  exact congrArg _ hpr

/-- **The disc of the step through box `k + 1` on its chains, over the new cube.** Let `P`, `m`,
`h` and `μ` be as in `BoxChainData.succDisc_eq`. Let the triples `(τ' k, m (Fin.init τ', y), s)`
for `(τ', y, s)` in `[0, a'] ^ (k + 2) × S × closedBall 0 δ₁'` lie in a set `A₁` over which the
transition carries the exit read from `ν q.1 q.2.1 q.2.2 u` to the point read from
`(Γ' q.1 q.2.1 q.2.2 u, u)` for `‖u‖ ≤ R ≤ r (k + 1)`; let the discs `Γ' q` map the closed ball of
radius `R` into that of radius `r (k + 1)`, where box `k + 1` reads points, and `pr` read `q.2.2`
off them; and let the disc of box `k + 1` be `BoxChainData.succDisc μ Γ' pr`. Then, on the chain
`P (τ, y, ν (τ k) (m (τ, y)) s u)` with `τ ∈ [0, a'] ^ (k + 1)`, `y ∈ S`, `‖s‖ ≤ δ₁'` and
`‖u‖ ≤ R`, this disc is `Γ' (τ k) (m (τ, y)) s` at every box parameter in `[0, a']`, as
`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs` asks of the discs. -/
theorem apply_eq_of_eq_succDisc {X Y W : Type*} [SeminormedAddCommGroup W] {k : ℕ}
    {a a' δ₁' R : ℝ} (ha : a' ≤ a) (hR : R ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hPτ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v))
    {μ : Chains M (k + 1) → X}
    (hμ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y))
    {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      (paramCube (Icc 0 a') S δ₁') A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 R) (closedBall 0 (D.r (k + 1))))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr) :
    ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
        ∀ t ∈ Icc 0 a', Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s := by
  intro τ hτ y hy s hs u hu t ht
  have hsnoc : (Fin.snoc τ 0 : Fin (k + 2) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a' := by
    intro i _
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      exact ⟨le_rfl, ht.1.trans ht.2⟩
    · rw [Fin.snoc_castSucc]
      exact hτ j (mem_univ j)
  have hq : (τ (Fin.last k), m (τ, y), s) ∈ A₁ := by
    simpa only [Fin.snoc_castSucc, Fin.init_snoc] using
      hm (x := (Fin.snoc τ 0, y, s)) (mk_mem_paramCube.2 ⟨hsnoc, hy, hs⟩)
  obtain ⟨hνr, hflow⟩ := hν _ hq u hu
  rw [hΓ]
  exact D.succDisc_eq hPτ hPh hμ (pi_mono (fun _ _ ↦ Icc_subset_Icc_right ha) hτ) hy hνr hflow
    (hread' ⟨hΓr _ hq hu, closedBall_subset_closedBall hR hu⟩) (hpr _ hq u hu) t

/-- **The chains of the step through box `k + 1` are its new chains.** Let `P`, `m`, `h`, `A₁`,
`ν`, `Γ'`, `h₁`, `σ` and `P'` be as in `BoxChainData.exists_eq_of_mem_paramChains_succ`, where now
`P (τ, y, v)` has box parameters `τ`, `h` are exit graphs of box `k` along `P` for the member
maps `m` and `μ` (`BoxChainData.HasChainExitGraphs`) with `a' ≤ e ^ (-T₀)`, the chart of box `k`
reads its whole box, `σ` and `P'` are a step through box `k + 1` from the discs `Γ'` for the
radii `R` and `r (k + 1)` (`BoxChainData.IsSuccOfDiscs`), the entrance radius of box `k + 1` is
at most `R`, the discs `Γ' q` over `A₁` have slice `pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2`, the disc
of box `k + 1` is `BoxChainData.succDisc μ Γ' pr`, and `(0, a'] ⊆ I`.

Then `P'` maps the positive part of its cube,
`(0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))`, onto
`BoxChainData.succChains` of the image `G` of the positive part of the cube of `P`: the chains
through the first `k + 2` boxes with box parameters in `(0, a']` that continue a chain of `G` and
whose last piece enters box `k + 1` at a point of slice of norm at most `δ₁'`.

A value of `P'` continues the value of `P` at `σ`, and its last piece enters at a point read from
`(Γ' _ _ s u, u)`, of slice `s`. Conversely, the last piece of a chain `x` of `succChains`
continuing `P (τ, y, v)` enters on the disc `succDisc μ Γ' pr`, at a point read from
`(Γ' (τ k) (m (τ, y)) s u, u)`, where `s` is its slice. The transition carries both the exit read
from `v` and the exit read from `ν (τ k) (m (τ, y)) s u` to this point, so these are equal, and
`BoxChainData.exists_eq_of_mem_paramChains_succ` gives `x` as a value of `P'`. -/
theorem image_eq_succChains (hΦ : D.ReadsFlow) {X Y W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W] {I : Set ℝ} {k : ℕ}
    {a a' δ₁' R T₀ T₁ : ℝ} (ha : a' ≤ a) (hI : Ioc 0 a' ⊆ I) (haT₀ : a' ≤ Real.exp (-T₀))
    (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hρ : D.ρ₀ (k + 1) ≤ R)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hPτ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    {m : (Fin (k + 1) → ℝ) × Y → X} {A : Set X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      (paramCube (Icc 0 a') S δ₁') A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf (D.T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 R) (closedBall 0 (D.r (k + 1))))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (hh₁ : IsBoxExitGraphs (D.Φ (k + 1)) (D.r (k + 1)) (D.ρ₀ (k + 1)) T₁
      (fun q ↦ Γ' q.1 q.2.1 q.2.2) A₁ h₁)
    (hΓ : Γ (k + 1) = D.succDisc μ Γ' pr)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hsucc : D.IsSuccOfDiscs k a' δ₁' R (D.r (k + 1)) S P m Γ' ν σ P')
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ')
    (hP'h : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
          (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
            v')) :
    P' '' paramCube (Ioc 0 a') (S ×ˢ closedBall 0 δ₁') (D.r (k + 1)) =
      D.succChains (P '' (paramCube (Ioc 0 a) S (D.r k))) Γ a' δ₁'
        pr := by
  obtain ⟨-, hT₀, hh, -, hmA, hPh, hμ⟩ := hE
  have hIcc : ∀ {n : ℕ} {b : ℝ}, (univ.pi fun _ : Fin n ↦ Ioc 0 b) ⊆ univ.pi fun _ ↦ Icc 0 b :=
    fun {_ _} ↦ pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  have htie := D.apply_eq_of_eq_succDisc ha hsucc.le hsucc.mapsTo_addL hPτ hPh hμ hm hν hΓr hpr hΓ
  ext x
  constructor
  · -- A value of `P'` is a chain of `succChains`.
    rintro ⟨⟨τ', ⟨y, s⟩, v'⟩, hq', rfl⟩
    obtain ⟨hτ', ⟨hy, hs⟩, hv'⟩ := mk_mem_paramCube.1 hq'
    have hτ'c := hIcc hτ'
    obtain ⟨u, hu, hσ, hΓu, hentr⟩ := hsucc.exists_entrance τ' hτ'c y hy s hs v' hv'
    obtain ⟨hmem, hpar⟩ := hP'mem τ' hτ'c (y, s) ⟨hy, hs⟩ v' hv'
    have hq := hm (x := (τ', y, s)) (mk_mem_paramCube.2 ⟨hτ'c, hy, hs⟩)
    have hinit : Fin.init τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Ioc 0 a) :=
      mapsTo_finInit_univ_pi (s := fun _ ↦ Ioc 0 a') (fun _ ↦ Ioc_subset_Ioc_right ha) hτ'
    have hνr : ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u ∈
        closedBall (0 : (D.B k).unstable) (D.r k) := (hν _ hq u hu).1
    obtain ⟨h1, h2, h3⟩ := hsucc.apply_eq τ' ((y, s), v')
    rw [hσ] at h1 h3
    refine ⟨D.mem_pieceChains_of_forall_mem hmem fun j ↦ ?_,
      ⟨(Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u),
        mk_mem_paramCube.2 ⟨hinit, hy, hνr⟩, ?_⟩, ?_⟩
    · rw [hpar]
      exact hτ' j (mem_univ j)
    · rw [Chains.init_def, h2, h1, h3]
      exact Prod.ext rfl (Prod.ext (hPτ _ (hIcc hinit) y hy _ hνr) rfl)
    · rw [hentr, NegGradientBoxChart.readStable_read _
        (hsucc.mapsTo_addL ⟨hΓu, closedBall_subset_closedBall hsucc.le hu⟩), hpr _ hq u hu]
      exact mem_closedBall_zero_iff.1 hs
  · -- A chain of `succChains` is a value of `P'`.
    rintro ⟨hx, ⟨⟨τ, y, v⟩, hq, hxP⟩, hs⟩
    obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
    obtain ⟨x₀, τ', ps⟩ := x
    rw [Chains.init_mk] at hxP
    have hτ' : τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Ioc 0 a') :=
      fun j _ ↦ D.param_mem_of_mem_pieceChains hx j
    have hτ'c := hIcc hτ'
    have hτa := hIcc hτ
    have hττ' : τ = Fin.init τ' := by
      rw [← hPτ τ hτa y hy v hv, hxP]
    subst hττ'
    set p := m (Fin.init τ', y)
    set s := pr ((D.B (k + 1)).readStable (ps (Fin.last (k + 1))).1)
    obtain ⟨-, -, hlast, hentr⟩ := D.mem_pieceChains_succ.1 hx
    dsimp only at hlast hentr
    -- The last piece enters on the disc `Γ' (τ' k) p s`.
    have hdisc : Γ (k + 1) x₀ (Fin.init τ') (Fin.init ps) (τ' (Fin.last (k + 1))) =
        Γ' (τ' (Fin.last k).castSucc) p s := by
      have hμx : μ (x₀, Fin.init τ', Fin.init ps) = p := by rw [← hxP, hμ _ hτa y hy v hv]
      rw [hΓ, succDisc_apply, hμx, ← hentr]
      rfl
    rw [hdisc, D.boxPieces_of_pos (hτ' _ (mem_univ _)).1] at hlast
    obtain ⟨u, hu, -, -, hpsl⟩ := D.mem_segmentPieces.1 hlast
    have hu' : u ∈ closedBall (0 : (D.B (k + 1)).unstable) R := closedBall_subset_closedBall hρ hu
    have hsδ : s ∈ closedBall (0 : W) δ₁' := mem_closedBall_zero_iff.2 hs
    have hq := hm (x := (τ', y, s)) (mk_mem_paramCube.2 ⟨hτ'c, hy, hsδ⟩)
    obtain ⟨hνr, hflow⟩ := hν _ hq u hu'
    dsimp only at hνr hflow
    -- The transition carries both exits to the entrance point, so `v = ν (τ' k) p s u`.
    have hτk : τ' (Fin.last k).castSucc ∈ Icc 0 (Real.exp (-T₀)) :=
      ⟨(hτ'c _ (mem_univ _)).1, (hτ'c _ (mem_univ _)).2.trans haT₀⟩
    have hpA : p ∈ A := hmA ⟨hτa, hy⟩
    have hexit : negGradientFlow g hf (D.T (k + 1)) ((D.B k).read (h p
        (τ' (Fin.last k).castSucc) (ν (τ' (Fin.last k).castSucc) p s u),
          ν (τ' (Fin.last k).castSucc) p s u)) =
        negGradientFlow g hf (D.T (k + 1))
          ((D.B k).read (h p (τ' (Fin.last k).castSucc) v, v)) := by
      have hps1 : (ps (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) p s u, u) := by rw [hpsl]
      have hps : Fin.init ps = (P (Fin.init τ', y, v)).2.2 := by rw [hxP]
      rw [hflow, ← hps1, hentr, chainEnd_succ, hps, hPh _ hτa y hy v hv]
      rfl
    have hvν := (Prod.mk.inj ((D.B k).injOn_read hread
      ⟨hh.mapsTo_closedBall hT₀ hτk hpA hνr, hνr⟩ ⟨hh.mapsTo_closedBall hT₀ hτk hpA hv, hv⟩
      (((negGradientFlow g hf).toHomeomorph _).injective
        (by simpa only [Flow.toHomeomorph_apply] using hexit)))).2
    obtain ⟨v', hv', hxv'⟩ := D.exists_eq_of_mem_paramChains_succ hΦ ha hT₁ he hPh hm
      hν hΓr hh₁ htie hP'mem hP'h hsucc τ' hτ'c y hy s hsδ u hu' (x₀, τ', ps)
      (D.pieceChains_mono hI _ hx) rfl (by rw [hvν]; exact hxP)
    exact ⟨_, mk_mem_paramCube.2 ⟨hτ', ⟨hy, hsδ⟩, hv'⟩, hxv'.symm⟩

/-! ### Moving the exit of a piece along its orbit -/

/-- **Moving the exit of a piece along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `q` be a piece of box `j` of box time `s ≥ 0` along the
entrance disc `γ'`. If `s + t ≥ 0` and the orbit of `Φ j` from each point `(γ' w, w)` of the disc
read as the entrance point `q.1` stays in the box over `[0, s + t]`, then the entrance point of
`q` followed by the image of its exit point under the flow for the time `t` is a piece of box `j`
of box time `s + t`, along the same disc, with free exit. -/
theorem mk_negGradientFlow_snd_mem_segmentPieces_add (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s t : ℝ} (hs : 0 ≤ s) (hst : 0 ≤ s + t) {q : M × M} (hq : q ∈ D.segmentPieces j γ' X s)
    (hseg : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j), (D.B j).read (γ' w, w) = q.1 →
      ∀ u ∈ Icc 0 (s + t), D.Φ j u (γ' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    (q.1, negGradientFlow g hf t q.2) ∈ D.segmentPieces j γ' univ (s + t) := by
  obtain ⟨w, hw, hseg₀, -, rfl⟩ := D.mem_segmentPieces.1 hq
  refine D.mem_segmentPieces.2 ⟨w, hw, hseg w hw rfl, mem_univ _, ?_⟩
  rw [← (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq hs hseg₀,
    ← (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq hst (hseg w hw rfl),
    add_comm s t, Flow.map_add]

/-- **Moving the exit of a piece back along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `q` be a piece of box `j` of box time `s` along the entrance
disc `γ'`, with any exit set. If `t ≤ 0` and `s + t ≥ 0`, then the entrance point of `q` followed
by the image of its exit point under the flow for the time `t` is a piece of box `j` of box time
`s + t`, along the same disc, with free exit. Unlike
`BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add`, no condition on orbits is needed:
the new box time is shorter than the old one. -/
theorem mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s t : ℝ} (ht : t ≤ 0) (hst : 0 ≤ s + t) {q : M × M}
    (hq : q ∈ D.segmentPieces j γ' X s) :
    (q.1, negGradientFlow g hf t q.2) ∈ D.segmentPieces j γ' univ (s + t) := by
  have hs : 0 ≤ s := by linarith
  obtain ⟨w, hw, hseg, -, rfl⟩ := D.mem_segmentPieces.1 hq
  have hseg' : ∀ u ∈ Icc 0 (s + t),
      D.Φ j u (γ' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j) :=
    fun u hu ↦ hseg u ⟨hu.1, by linarith [hu.2]⟩
  refine D.mem_segmentPieces.2 ⟨w, hw, hseg', mem_univ _, ?_⟩
  rw [← (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq hs hseg,
    ← (D.readsFlow_def.1 hΦ j).negGradientFlow_read_eq hst hseg',
    ← Flow.map_add, add_comm t]

/-- **A parametrization of chains by a corner cube.** The map `P` parametrizes the set `G` of
chains through the first `k + 1` boxes along the discs `Γ` by the cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)`, with `S` compact and `0 < a`: `P` is continuous
and injective on `K`, sends `K` into the chains with box parameters in `[0, a]`, and sends
`(τ, y, v)` to a chain with box parameters `τ`; the image of the positive part
`(0, a] ^ (k + 1) × S × closedBall 0 (r k)` of `K` is `G`; and the faces of the cube are the
broken chains: on `K`, the box parameter `τ j` vanishes exactly when the piece `j` of the chain
`P (τ, y, v)` enters box `j` on the stable set and leaves it on the unstable set of the critical
point `c (j + 1)`. -/
structure IsParamChart
    (Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
    {Y : Type*} [TopologicalSpace Y] (k : ℕ) (a : ℝ) (S : Set Y)
    (G : Set (Chains M (k + 1)))
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) : Prop where
  isCompact : IsCompact S
  pos : 0 < a
  continuousOn : ContinuousOn P (paramCube (Icc 0 a) S (D.r k))
  injOn : InjOn P (paramCube (Icc 0 a) S (D.r k))
  mem_paramChains : ∀ q ∈ paramCube (Icc 0 a) S (D.r k),
    P q ∈ D.paramChains Γ (Icc 0 a) (k + 1)
  snd_fst : ∀ q ∈ paramCube (Icc 0 a) S (D.r k), (P q).2.1 = q.1
  image_eq : P '' (paramCube (Ioc 0 a) S (D.r k)) = G
  eq_zero_iff : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ∀ j : Fin (k + 1),
      τ j = 0 ↔ ((P (τ, y, v)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        ((P (τ, y, v)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))

variable {D} in
/-- The chain `P (τ, y, v)` of a parametrization `P` (`BoxChainData.IsParamChart`) has box
parameters `τ`, for every point `(τ, y, v)` of its cube. -/
theorem IsParamChart.snd_fst_apply {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ :=
  fun τ hτ y hy v hv ↦ hP.snd_fst (τ, y, v) (mk_mem_paramCube.2 ⟨hτ, hy, hv⟩)

variable {D} in
/-- A parametrization of chains through the first `k + 1` boxes (`BoxChainData.IsParamChart`)
is still one after the entrance radius, the radius and the transition time of a later box
`j > k` are updated. -/
theorem IsParamChart.updateBox {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {j : ℕ} (hkj : k < j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).IsParamChart Γ k a S G P := by
  have hr : (D.updateBox j ρ r T).r k = D.r k := D.r_updateBox_of_ne hkj.ne _ _ _
  exact
    { isCompact := hP.isCompact
      pos := hP.pos
      continuousOn := hr ▸ hP.continuousOn
      injOn := hr ▸ hP.injOn
      mem_paramChains := by
        rw [hr, paramChains_updateBox D _ _ _ hkj]
        exact hP.mem_paramChains
      snd_fst := hr ▸ hP.snd_fst
      image_eq := hr ▸ hP.image_eq
      eq_zero_iff := hr ▸ hP.eq_zero_iff }

variable {D} in
/-- A parametrization `P` of chains through the first `k + 1` boxes by the cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) restricts, for a
compact set `S₀ ⊆ S`, to a parametrization by `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of
the image under `P` of the positive part `(0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)`. -/
theorem IsParamChart.mono {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {S₀ : Set Y} (hS₀ : IsCompact S₀) (hS : S₀ ⊆ S) :
    D.IsParamChart Γ k a S₀
      (P '' (paramCube (Ioc 0 a) S₀ (D.r k))) P := by
  have hK : paramCube (Icc 0 a) S₀ (D.r k) ⊆
      (paramCube (Icc 0 a) S (D.r k) : Set ((Fin (k + 1) → ℝ) × Y × (D.B k).unstable)) :=
    paramCube_mono subset_rfl hS le_rfl
  exact
    { isCompact := hS₀
      pos := hP.pos
      continuousOn := hP.continuousOn.mono hK
      injOn := hP.injOn.mono hK
      mem_paramChains := fun q hq ↦ hP.mem_paramChains q (hK hq)
      snd_fst := fun q hq ↦ hP.snd_fst q (hK hq)
      image_eq := rfl
      eq_zero_iff := fun τ hτ y hy ↦ hP.eq_zero_iff τ hτ y (hS hy) }

variable {D} in
/-- A parametrization of chains through the first `k + 1` boxes (`BoxChainData.IsParamChart`)
along the discs `Γ` is still one along `Γ` with the disc of a later box `j > k` replaced, since
its chains do not reach box `j`. -/
theorem IsParamChart.update_of_lt {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {j : ℕ} (hkj : k < j)
    (Γⱼ : M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable) :
    D.IsParamChart (Function.update Γ j Γⱼ) k a S G P :=
  { hP with
    mem_paramChains := by
      rw [D.paramChains_update_of_le _ hkj]
      exact hP.mem_paramChains }

variable {D} in
/-- The corner cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` of a parametrization
(`BoxChainData.IsParamChart`) is compact. -/
theorem IsParamChart.isCompact_cube {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    IsCompact (paramCube (Icc 0 a) S (D.r k) : Set ((Fin (k + 1) → ℝ) × Y × (D.B k).unstable)) :=
  isCompact_paramCube isCompact_Icc hP.isCompact _

variable {D} in
/-- The corner cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` of a parametrization
(`BoxChainData.IsParamChart`) lies in the closure of its positive part
`(0, a] ^ (k + 1) × S × closedBall 0 (r k)`. -/
theorem IsParamChart.cube_subset_closure {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    (paramCube (Icc 0 a) S (D.r k) : Set ((Fin (k + 1) → ℝ) × Y × (D.B k).unstable)) ⊆
      closure (paramCube (Ioc 0 a) S (D.r k)) := by
  rw [closure_paramCube, closure_Ioc hP.pos.ne]
  exact paramCube_mono subset_rfl subset_closure le_rfl

variable {D} in
/-- A parametrization `P` of a set `G` of chains by the corner cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) maps `K` onto the
closure of `G`. -/
theorem IsParamChart.image_eq_closure {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    P '' (paramCube (Icc 0 a) S (D.r k)) = closure G := by
  rw [← hP.image_eq]
  exact hP.continuousOn.image_eq_closure_image hP.isCompact_cube
    (paramCube_mono Ioc_subset_Icc_self subset_rfl le_rfl) hP.cube_subset_closure

/-- A parametrization `P` of a set `G` of chains by the corner cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) is a
homeomorphism from `K` onto the closure of `G`. -/
theorem IsParamChart.exists_homeomorph {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    ∃ e : (paramCube (Icc 0 a) S (D.r k) : Set _) ≃ₜ closure G,
      ∀ q, (e q : Chains M (k + 1)) = P q.val := by
  rw [← hP.image_eq]
  exact hP.continuousOn.exists_homeomorph_closure_image_of_injOn hP.injOn hP.isCompact_cube
    (paramCube_mono Ioc_subset_Icc_self subset_rfl le_rfl) hP.cube_subset_closure

variable {D} in
/-- A parametrization `P` of a set `G` of chains by the corner cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) maps each point of
that cube into the closure of `G`. -/
theorem IsParamChart.apply_mem_closure {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {q : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable}
    (hq : q ∈ paramCube (Icc 0 a) S (D.r k)) :
    P q ∈ closure G :=
  hP.image_eq_closure ▸ mem_image_of_mem P hq

variable {D} in
/-- The pieces of the chains of a parametrization (`BoxChainData.IsParamChart`) at a positive
box parameter: for `(τ, y, v)` in the cube with `0 < τ i`, the piece `i` of `P (τ, y, v)` is a
piece of box `i` of box time `-Real.log (τ i)` (`BoxChainData.segmentPieces`), along the
entrance disc that `Γ i` gives on the chain through the first `i` boxes, with free exit. -/
theorem IsParamChart.mem_segmentPieces_of_pos {Y : Type*} [TopologicalSpace Y] {n : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (n + 1))}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)}
    (hP : D.IsParamChart Γ n a S G P) {τ : Fin (n + 1) → ℝ}
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S) {v : (D.B n).unstable}
    (hv : v ∈ closedBall 0 (D.r n)) {i : Fin (n + 1)} (hi : 0 < τ i) :
    (P (τ, y, v)).2.2 i ∈ D.segmentPieces i
      (Γ i (P (τ, y, v)).1 (Fin.take i i.isLt.le τ)
        (Fin.take i i.isLt.le (P (τ, y, v)).2.2) (τ i))
      univ (-Real.log (τ i)) := by
  have h := (D.mem_pieceChains_iff.1
    (hP.mem_paramChains (τ, y, v) (mk_mem_paramCube.2 ⟨hτ, hy, hv⟩)) i).2.1
  rw [hP.snd_fst_apply τ hτ y hy v hv, D.boxPieces_of_pos hi] at h
  exact h

variable (Γ) in
/-- **A map is a chart `P` with zeros put at the ends of its box parameters.** Let `P` map points
`(τ, y, v)`, with `τ : Fin (n + 1) → ℝ`, to chains through `n + 1` boxes, let the booleans `bs`
and `be` satisfy `n + 1 = bs.toNat + k + be.toNat`, and let `Q` be a set of points `(τ, y, v)`
with `τ : Fin k → ℝ`. A map `e` from `Q` to a set of chains has this property if, for every
`(τ, y, v) ∈ Q`, with `τ'` the box parameters given by `τ` with a `0` put first if `bs` and last
if `be` (`Fin.padEnds`):
* `e (τ, y, v) = P (τ', y, v)`, and the box parameters of this chain are `τ'`;
* at each index `i` with `0 < τ' i`, the piece `i` of `e (τ, y, v)` is a piece of box `i` of box
  time `-Real.log (τ' i)` (`BoxChainData.segmentPieces`), along the entrance disc that `Γ i`
  gives on the chain through the first `i` boxes, with free exit;
* `τ' i = 0` exactly when the piece `i` of `e (τ, y, v)` enters on the stable set and leaves on
  the unstable set of the critical point `c (i + 1)`. -/
def IsPadEndsChart {Y : Type*} {n : ℕ}
    (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)) {bs be : Bool} {k : ℕ}
    (hk : n + 1 = bs.toNat + k + be.toNat) {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} (e : Q → C) : Prop :=
  ∀ q, (e q : Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) ∧
    (e q : Chains M (n + 1)).2.1 = Fin.padEnds (Nat.le.intro hk.symm) q.val.1 ∧
    (∀ i : Fin (n + 1), 0 < Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i →
      (e q : Chains M (n + 1)).2.2 i ∈ D.segmentPieces i
        (Γ i (e q : Chains M (n + 1)).1
          (Fin.take i i.isLt.le (Fin.padEnds (Nat.le.intro hk.symm) q.val.1))
          (Fin.take i i.isLt.le (e q : Chains M (n + 1)).2.2)
          (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))
        univ (-Real.log (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))) ∧
    ∀ i : Fin (n + 1), Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i = 0 ↔
      ((e q : Chains M (n + 1)).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((e q : Chains M (n + 1)).2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1))

variable {D} in
theorem isPadEndsChart_def {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} :
    D.IsPadEndsChart Γ P hk e ↔
      ∀ q, (e q : Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) ∧
        (e q : Chains M (n + 1)).2.1 = Fin.padEnds (Nat.le.intro hk.symm) q.val.1 ∧
        (∀ i : Fin (n + 1), 0 < Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i →
          (e q : Chains M (n + 1)).2.2 i ∈ D.segmentPieces i
            (Γ i (e q : Chains M (n + 1)).1
              (Fin.take i i.isLt.le (Fin.padEnds (Nat.le.intro hk.symm) q.val.1))
              (Fin.take i i.isLt.le (e q : Chains M (n + 1)).2.2)
              (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))
            univ (-Real.log (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))) ∧
        ∀ i : Fin (n + 1), Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i = 0 ↔
          ((e q : Chains M (n + 1)).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
            ((e q : Chains M (n + 1)).2.2 i).2 ∈
              (negGradientFlow g hf).unstableSet (D.c (i + 1)) :=
  Iff.rfl

variable {D} in
/-- A map that is a chart `P` with zeros put at the ends of its box parameters takes each point
`(τ, y, v)` of its domain to the chain `P (τ', y, v)`, where `τ'` is `τ` with a `0` put first if
`bs` and last if `be` (`Fin.padEnds`). -/
theorem IsPadEndsChart.coe_apply {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} (he : D.IsPadEndsChart Γ P hk e) (q : Q) :
    (e q : Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) :=
  (isPadEndsChart_def.1 he q).1

variable {D} in
/-- For a map `e` that is a chart with zeros put at the ends of its box parameters, the box
parameters of the chain `e (τ, y, v)` are `τ` with a `0` put first if `bs` and last if `be`
(`Fin.padEnds`). -/
theorem IsPadEndsChart.snd_fst_apply {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} (he : D.IsPadEndsChart Γ P hk e) (q : Q) :
    (e q : Chains M (n + 1)).2.1 = Fin.padEnds (Nat.le.intro hk.symm) q.val.1 :=
  (isPadEndsChart_def.1 he q).2.1

variable {D} in
/-- The pieces of a map `e` that is a chart with zeros put at the ends of its box parameters, at
a positive box parameter: if `τ'` is `τ` padded by `Fin.padEnds` and `0 < τ' i`, then the piece
`i` of `e (τ, y, v)` is a piece of box `i` of box time `-Real.log (τ' i)`
(`BoxChainData.segmentPieces`), along the entrance disc that `Γ i` gives on the chain through the
first `i` boxes, with free exit. -/
theorem IsPadEndsChart.mem_segmentPieces_of_pos {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} (he : D.IsPadEndsChart Γ P hk e) (q : Q)
    {i : Fin (n + 1)} (hi : 0 < Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i) :
    (e q : Chains M (n + 1)).2.2 i ∈ D.segmentPieces i
      (Γ i (e q : Chains M (n + 1)).1
        (Fin.take i i.isLt.le (Fin.padEnds (Nat.le.intro hk.symm) q.val.1))
        (Fin.take i i.isLt.le (e q : Chains M (n + 1)).2.2)
        (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))
      univ (-Real.log (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i)) :=
  (isPadEndsChart_def.1 he q).2.2.1 i hi

variable {D} in
/-- For a map `e` that is a chart with zeros put at the ends of its box parameters, with `τ'` the
padding of `τ` by `Fin.padEnds`, `τ' i = 0` exactly when the piece `i` of `e (τ, y, v)` enters on
the stable set and leaves on the unstable set of the critical point `c (i + 1)`. -/
theorem IsPadEndsChart.eq_zero_iff {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} (he : D.IsPadEndsChart Γ P hk e) (q : Q)
    (i : Fin (n + 1)) :
    Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i = 0 ↔
      ((e q : Chains M (n + 1)).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((e q : Chains M (n + 1)).2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)) :=
  (isPadEndsChart_def.1 he q).2.2.2 i

variable {D} in
/-- Whether a map is a chart `P` with zeros put at the ends of its box parameters depends only on
the chains that it gives, not on the set of chains that it lands in. -/
theorem IsPadEndsChart.congr {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C C' : Set (Chains M (n + 1))} {e : Q → C} {e' : Q → C'} (he : D.IsPadEndsChart Γ P hk e)
    (h : ∀ q, (e' q : Chains M (n + 1)) = e q) : D.IsPadEndsChart Γ P hk e' := by
  rw [isPadEndsChart_def] at he ⊢
  simpa only [h] using he

variable {D} in
/-- A map that is a chart `P` with zeros put at the ends of its box parameters takes each point
`q` of its domain whose box parameters are `0` to the chain `P (0, y, v)`, where `(y, v)` are the
other coordinates of `q`. -/
theorem IsPadEndsChart.coe_apply_of_fst_eq_zero {Y : Type*} {n : ℕ}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)}
    {C : Set (Chains M (n + 1))} {e : Q → C} (he : D.IsPadEndsChart Γ P hk e) {q : Q}
    (hq : q.val.1 = 0) : (e q : Chains M (n + 1)) = P (0, q.val.2) := by
  rw [he.coe_apply q, hq, Fin.padEnds_zero]

variable {D} in
/-- **A parametrization restricted to the face of the ends of a trajectory.** Let `P` be a
parametrization of chains through `n + 1` boxes by the cube
`[0, a] ^ (n + 1) × S × closedBall 0 (r n)` (`BoxChainData.IsParamChart`), and let the booleans
`bs` and `be` say whether the first and the last box sit at the ends of the trajectory, with
`n + 1 = bs.toNat + k + be.toNat`. For `0 ≤ a' ≤ a`, a compact `S₀ ⊆ S` and a compact
`K ⊆ closedBall 0 (r n)`, let `F` be the set of points `(τ, y, v)` of the cube with
`τ ∈ [0, a'] ^ (n + 1)`, `τ 0 = 0` if `bs`, `τ n = 0` if `be`, `y ∈ S₀` and `v ∈ K`; at an end
with a box one takes `K = {0}`.

Then `(τ, y, v) ↦ P (Fin.padEnds _ τ, y, v)`, with `τ` shifted by `bs.toNat` places, is a
homeomorphism `e` from `[0, a'] ^ k × S₀ × K` onto `P '' F`: the box parameters of `e (τ, y, v)`
are `τ` with a `0` put first if `bs` and last if `be`. At each index `i` where these box
parameters are positive, the piece `i` of `e (τ, y, v)` is a piece of box time `-Real.log` of
that parameter, and the parameter vanishes exactly when that piece enters on the stable set and
leaves on the unstable set of the critical point `c (i + 1)`: `e` has the properties that
`BoxChainData.IsPadEndsChart` names. -/
theorem IsParamChart.exists_homeomorph_padEnds {Y : Type*} [TopologicalSpace Y] {n : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (n + 1))}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)}
    (hP : D.IsParamChart Γ n a S G P) (bs be : Bool) {k : ℕ}
    (hk : n + 1 = bs.toNat + k + be.toNat) {a' : ℝ} (ha' : 0 ≤ a') (ha : a' ≤ a)
    {S₀ : Set Y} (hS₀ : IsCompact S₀) (hS : S₀ ⊆ S) {K : Set (D.B n).unstable}
    (hK : IsCompact K) (hKr : K ⊆ closedBall 0 (D.r n)) :
    ∃ e : ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ (S₀ ×ˢ K) : Set _) ≃ₜ
        P '' {q | q.1 ∈ univ.pi (fun _ ↦ Icc 0 a') ∧ (bs = true → q.1 0 = 0) ∧
          (be = true → q.1 (Fin.last n) = 0) ∧ q.2.1 ∈ S₀ ∧ q.2.2 ∈ K},
      D.IsPadEndsChart Γ P hk e := by
  set Q := (univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ (S₀ ×ˢ K)
  set ι : (Fin k → ℝ) × Y × (D.B n).unstable → (Fin (n + 1) → ℝ) × Y × (D.B n).unstable :=
    Prod.map (Fin.padEnds (Nat.le.intro hk.symm)) id
  have himι : Fin.padEnds (Nat.le.intro hk.symm) '' univ.pi (fun _ : Fin k ↦ Icc 0 a') =
      {τ : Fin (n + 1) → ℝ | τ ∈ univ.pi (fun _ ↦ Icc 0 a') ∧ (bs = true → τ 0 = 0) ∧
        (be = true → τ (Fin.last n) = 0)} :=
    Fin.padEnds_image_univ_pi hk ⟨le_rfl, ha'⟩
  have hQ : MapsTo ι Q (paramCube (Icc 0 a) S (D.r n)) := by
    rintro ⟨τ, y, v⟩ ⟨hτ, hy, hv⟩
    refine mk_mem_paramCube.2 ⟨fun i _ ↦ ?_, hS hy, hKr hv⟩
    exact Icc_subset_Icc_right ha
      (Fin.padEnds_mem_univ_pi (s := Icc 0 a') _ ⟨le_rfl, ha'⟩ hτ i (mem_univ i))
  have hcont : ContinuousOn (P ∘ ι) Q :=
    hP.continuousOn.comp ((Fin.continuous_padEnds _).prodMap continuous_id).continuousOn hQ
  have hinj : InjOn (P ∘ ι) Q := fun q hq q' hq' hqq' ↦ by
    have h := hP.injOn (hQ hq) (hQ hq') hqq'
    simp only [ι, Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (Fin.padEnds_injective _ h.1) h.2
  have himage : (P ∘ ι) '' Q = P '' {q | q.1 ∈ univ.pi (fun _ ↦ Icc 0 a') ∧
      (bs = true → q.1 0 = 0) ∧ (be = true → q.1 (Fin.last n) = 0) ∧ q.2.1 ∈ S₀ ∧ q.2.2 ∈ K} := by
    rw [image_comp, prodMap_image_prod, himι, image_id]
    congr 1
    ext ⟨τ, y, v⟩
    simp only [mem_prod, mem_ofPred_eq, and_assoc]
  have hQc : IsCompact Q :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (hS₀.prod hK)
  refine ⟨(hQc.imageHomeomorph hcont hinj).trans (Homeomorph.setCongr himage),
    isPadEndsChart_def.2 fun q ↦ ?_⟩
  have he : ((hQc.imageHomeomorph hcont hinj).trans (Homeomorph.setCongr himage) q :
      Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) := by
    simp only [Homeomorph.trans_apply, Homeomorph.setCongr_apply,
      IsCompact.imageHomeomorph_apply, Prod.map_def, id_eq, Function.comp_apply, ι]
  obtain ⟨hτ, hy, hv⟩ := mem_paramCube.1 (hQ q.property)
  rw [he]
  exact ⟨rfl, hP.snd_fst_apply _ hτ _ hy _ hv,
    fun i hi ↦ hP.mem_segmentPieces_of_pos hτ hy hv hi, hP.eq_zero_iff _ hτ _ hy _ hv⟩

/-- **A map to chains whose first pieces are determined by the last entrance point.** On the
cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`, two values `P (τ, y, v)` and `P (τ', y, v')`
with `Fin.init τ = Fin.init τ'` whose last pieces enter box `k` at the same point have the same
first point and the same first `k` pieces. -/
def IsDeterminedByLastEntrance {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) : Prop :=
  ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
    Fin.init τ = Fin.init τ' → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).1 = ((P (τ', y, v')).2.2 (Fin.last k)).1 →
          (P (τ, y, v)).1 = (P (τ', y, v')).1 ∧
            Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ', y, v')).2.2

theorem isDeterminedByLastEntrance_def {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) :
    D.IsDeterminedByLastEntrance k a S P ↔
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
        ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
        Fin.init τ = Fin.init τ' → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ, y, v)).2.2 (Fin.last k)).1 = ((P (τ', y, v')).2.2 (Fin.last k)).1 →
              (P (τ, y, v)).1 = (P (τ', y, v')).1 ∧
                Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ', y, v')).2.2 :=
  Iff.rfl

variable {D} in
/-- The property `BoxChainData.IsDeterminedByLastEntrance` passes to a smaller set of parameters
`y`. -/
theorem IsDeterminedByLastEntrance.mono {Y : Type*} {k : ℕ} {a : ℝ} {S S₀ : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsDeterminedByLastEntrance k a S P) (hS : S₀ ⊆ S) :
    D.IsDeterminedByLastEntrance k a S₀ P :=
  (D.isDeterminedByLastEntrance_def k a S₀ P).2 fun τ hτ τ' hτ' hinit y hy ↦
    (D.isDeterminedByLastEntrance_def k a S P).1 hP τ hτ τ' hτ' hinit y (hS hy)

variable {D} in
/-- The property `BoxChainData.IsDeterminedByLastEntrance` of a map to chains through the first
`k + 1` boxes survives an update of the entrance radius, the radius and the transition time of a
later box `j > k`. -/
theorem IsDeterminedByLastEntrance.updateBox {Y : Type*} {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsDeterminedByLastEntrance k a S P) {j : ℕ} (hkj : k < j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).IsDeterminedByLastEntrance k a S P := by
  rw [isDeterminedByLastEntrance_def, D.r_updateBox_of_ne hkj.ne]
  exact (D.isDeterminedByLastEntrance_def k a S P).1 hP

/-- **Through one box, the first point is determined by the entrance point.** Every map `P`
whose values on the cube `[0, a] × S × closedBall 0 (r 0)` are chains through the first box
with box parameters in some set `I` (`BoxChainData.paramChains`) has the property
`BoxChainData.IsDeterminedByLastEntrance`: the entrance point of the piece of box `0` is the
image of the first point under the flow for the transition time `D.T 0`, and the flow is
injective. -/
theorem isDeterminedByLastEntrance_zero {Y : Type*} {a : ℝ} {S : Set Y} {I : Set ℝ}
    {P : (Fin 1 → ℝ) × Y × (D.B 0).unstable → Chains M 1}
    (hP : ∀ q ∈ paramCube (Icc 0 a) S (D.r 0),
      P q ∈ D.paramChains Γ I 1) :
    D.IsDeterminedByLastEntrance 0 a S P := by
  refine (D.isDeterminedByLastEntrance_def 0 a S P).2
    fun τ hτ τ' hτ' _ y hy v hv v' hv' he ↦ ⟨?_, Subsingleton.elim _ _⟩
  simpa only [chainEnd_zero] using D.chainEnd_init_eq_of_mem_pieceChains_succ
    (hP (τ, y, v) (mk_mem_paramCube.2 ⟨hτ, hy, hv⟩))
    (hP (τ', y, v') (mk_mem_paramCube.2 ⟨hτ', hy, hv'⟩)) he

/-- **A map to chains whose first pieces do not depend on the exit at a broken last box.** On
the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`, for box parameters `τ` with
`τ (Fin.last k) = 0`, the values `P (τ, y, v)` and `P (τ, y, v')` have the same first point and
the same first `k` pieces. -/
def IsIndependentOfExitAtBrokenLast {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) : Prop :=
  ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) = 0 → ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        (P (τ, y, v)).1 = (P (τ, y, v')).1 ∧
          Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ, y, v')).2.2

theorem isIndependentOfExitAtBrokenLast_def {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) :
    D.IsIndependentOfExitAtBrokenLast k a S P ↔
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) = 0 → ∀ y ∈ S,
        ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            (P (τ, y, v)).1 = (P (τ, y, v')).1 ∧
              Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ, y, v')).2.2 :=
  Iff.rfl

variable {D} in
/-- The property `BoxChainData.IsIndependentOfExitAtBrokenLast` passes to a smaller set of
parameters `y`. -/
theorem IsIndependentOfExitAtBrokenLast.mono {Y : Type*} {k : ℕ} {a : ℝ} {S S₀ : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsIndependentOfExitAtBrokenLast k a S P) (hS : S₀ ⊆ S) :
    D.IsIndependentOfExitAtBrokenLast k a S₀ P :=
  (D.isIndependentOfExitAtBrokenLast_def k a S₀ P).2 fun τ hτ hb y hy ↦
    (D.isIndependentOfExitAtBrokenLast_def k a S P).1 hP τ hτ hb y (hS hy)

variable {D} in
/-- The property `BoxChainData.IsIndependentOfExitAtBrokenLast` of a map to chains through the
first `k + 1` boxes survives an update of the entrance radius, the radius and the transition time
of a later box `j > k`. -/
theorem IsIndependentOfExitAtBrokenLast.updateBox {Y : Type*} {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsIndependentOfExitAtBrokenLast k a S P) {j : ℕ} (hkj : k < j) (ρ r T : ℝ) :
    (D.updateBox j ρ r T).IsIndependentOfExitAtBrokenLast k a S P := by
  rw [isIndependentOfExitAtBrokenLast_def, D.r_updateBox_of_ne hkj.ne]
  exact (D.isIndependentOfExitAtBrokenLast_def k a S P).1 hP

/-- **At box `0`, the first point does not depend on the exit at a broken box.** A map `P`
whose value at `τ = 0` is the broken chain that `BoxChainData.exists_isParamChart_zero` gives,
whose first point is the point read from `(y, 0)` moved back by the transition time `D.T 0`, has
the property `BoxChainData.IsIndependentOfExitAtBrokenLast`: that first point does not involve
`v`, and a chain through one box has no earlier pieces. -/
theorem isIndependentOfExitAtBrokenLast_zero {a : ℝ} {S : Set (D.B 0).stable}
    {P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1}
    (hP : ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0),
      P (0, y, v) = (negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)), 0,
        fun _ ↦ ((D.B 0).read (y, 0), (D.B 0).read (0, v)))) :
    D.IsIndependentOfExitAtBrokenLast 0 a S P := by
  refine (D.isIndependentOfExitAtBrokenLast_def 0 a S P).2
    fun τ _ hτ0 y hy v hv v' hv' ↦ ⟨?_, Subsingleton.elim _ _⟩
  obtain rfl : τ = 0 := funext <| Fin.forall_fin_one.2 hτ0
  rw [hP y hy v hv, hP y hy v' hv']

end BoxChainData

end SymplecticGeometry

end

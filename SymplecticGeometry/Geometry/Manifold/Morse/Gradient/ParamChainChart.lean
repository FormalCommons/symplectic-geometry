/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainSlope
import SymplecticGeometry.Data.Fin.Tuple.Set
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
since `K` is compact and lies in the closure of its positive part.
`SymplecticGeometry.BoxChainData.HasChainExitGraphs` bundles the rest of that hypothesis: exit
graphs of the last box along `P`, with the member maps they are taken over.
`SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance` says that two values of `P` with
the same parameter `y` and the same first `k` box parameters whose last pieces enter box `k` at
the same point agree up to their last piece.
`SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast` says that, when the last box
parameter vanishes, the first point and the first `k` pieces of a value of `P` do not depend on
the vector `v` from which the last exit point is read.

`SymplecticGeometry.BoxChainData.IsParamChart.exists_succ` is the step itself. It applies
`exists_continuousOn_mem_paramChains_succ` (`ParamChainSlope.lean`), which chooses the slope bound
`L'` of box `k + 1` before its radius `r'` and its transition time `T`, with the disc
`succDisc` at box `k + 1` of the data updated to `r'` and `T`, which meets the hypothesis on the
discs by `SymplecticGeometry.BoxChainData.apply_eq_of_eq_succDisc`, and shows that the new family
`P'` is again a parametrization, now of `succChains` of `G`, with exit graphs along it, with the
broken chain of `P` at the corner `τ' = 0`, and reaching every chain that continues a chain of
`P` near the broken one, whose first pieces are determined by the entrance point of the last
one, and, when the last box parameter vanishes, do not depend on the exit of the last one: there
the last piece enters box `k + 1` at the centre of its disc
(`SymplecticGeometry.BoxChainData.eq_zero_of_mem_paramChains_of_nonpos`), whatever its exit.
It also returns the exit coordinate `ν` of the discs `Γ'`: the transport of the exits of box `k`
onto the discs, the slices of the disc points, and the covering of the exit vectors near `z` by
`ν`. It keeps the order of choices of that theorem.

The step through one more box adapts the proof of Tau Ceti's two-box corner chart
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`), with chains through several boxes in
place of two and continuity in place of smoothness.

## Main definitions

* `SymplecticGeometry.BoxChainData.succChains`: the chains through the first `k + 2` boxes,
  with box parameters in `(0, a]`, that continue a chain of `G` and enter box `k + 1` at a point
  whose slice coordinate has norm at most `δ`.
* `SymplecticGeometry.BoxChainData.succDisc`: the entrance disc of box `k + 1` on a chain
  through the first `k + 1` boxes.
* `SymplecticGeometry.BoxChainData.IsParamChart`: a parametrization of a set of chains by a
  corner cube.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs`: exit graphs of the last box along such a
  parametrization.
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
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_homeomorph`: such a parametrization is
  a homeomorphism from the cube onto the closure of the chains.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`: the step through box `k + 1` turns
  a parametrization with exit graphs into one through one more box, with the slope bound of box
  `k + 1` chosen before its radius and its transition time.
* `SymplecticGeometry.BoxChainData.snoc_snoc_negGradientFlow_mem_paramChains`: moving the
  passage from box `k` to box `k + 1` of a chain of `paramChains` along its orbit by a time `t`,
  with the parameters of the two boxes multiplied by `Real.exp (-t)` and `Real.exp t`, gives
  again a chain of `paramChains`, when the moved orbit segments stay in their boxes and the moved
  entrance point lies on the disc of box `k + 1`;
  `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains`: the same for the
  last exit of a chain alone, and
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add`,
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos`,
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_fst_mem_segmentPieces_sub`: the same for
  the exit and the entrance of one piece. The moves of the last exit point of a value of a
  parametrization along its orbit are in `ParamChainMove.lean`.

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
    (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ G ∧
    ‖pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)‖ ≤ δ}

theorem mem_succChains_iff {W : Type*} [Norm W] {k : ℕ} {G : Set (Chains M (k + 1))}
    {a δ : ℝ} {pr : (D.B (k + 1)).stable → W} {x : Chains M (k + 2)} :
    x ∈ D.succChains G Γ a δ pr ↔ x ∈ D.paramChains Γ (Ioc 0 a) (k + 2) ∧
      (x.1, Fin.init x.2.1, Fin.init x.2.2) ∈ G ∧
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
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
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
      hm (x := (Fin.snoc τ 0, y, s)) ⟨hsnoc, hy, hs⟩
  obtain ⟨hνr, hflow⟩ := hν _ hq u hu
  rw [hΓ]
  exact D.succDisc_eq hPτ hPh hμ (pi_mono (fun _ _ ↦ Icc_subset_Icc_right ha) hτ) hy hνr hflow
    (hread' ⟨hΓr _ hq hu, closedBall_subset_closedBall hR hu⟩) (hpr _ hq u hu) t

/-- **The chains of the step through box `k + 1` are its new chains.** Let `P`, `m`, `h`, `A₁`,
`ν`, `Γ'`, `h₁`, `σ` and `P'` be as in `BoxChainData.exists_eq_of_mem_paramChains_succ`, where now
`P (τ, y, v)` has box parameters `τ`, `m` takes values in a set `A` over which `h` are exit graphs
of box `k` (`SymplecticGeometry.IsBoxExitGraphs`) with `a' ≤ e ^ (-T₀)`, the chart of box `k`
reads its whole box, the entrance radius of box `k + 1` is at most `R`, the discs `Γ' q` over
`A₁` have slice `pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2`, `μ (P (τ, y, v)) = m (τ, y)`, the disc of
box `k + 1` is `BoxChainData.succDisc μ Γ' pr`, and `(0, a'] ⊆ I`.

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
    [TopologicalSpace X] [SeminormedAddCommGroup W] {I : Set ℝ} {k : ℕ} {a a' δ₁' R T₀ T₁ : ℝ}
    (ha : a' ≤ a) (hI : Ioc 0 a' ⊆ I) (hT₀ : 0 ≤ T₀) (haT₀ : a' ≤ Real.exp (-T₀))
    (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hρ : D.ρ₀ (k + 1) ≤ R) (hR : R ≤ D.r (k + 1))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {A : Set X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hh : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h)
    (hmA : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A)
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
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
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
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ')
    (hP'h : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
          (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
            v'))
    (hP'e : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R,
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
        Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u ∈ closedBall 0 (D.r (k + 1)) ∧
        ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) :
    P' '' ((univ.pi fun _ ↦ Ioc 0 a') ×ˢ ((S ×ˢ closedBall 0 δ₁') ×ˢ
        closedBall 0 (D.r (k + 1)))) =
      D.succChains (P '' ((univ.pi fun _ ↦ Ioc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)))) Γ a' δ₁'
        pr := by
  have hIcc : ∀ {n : ℕ} {b : ℝ}, (univ.pi fun _ : Fin n ↦ Ioc 0 b) ⊆ univ.pi fun _ ↦ Icc 0 b :=
    fun {_ _} ↦ pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  have htie := D.apply_eq_of_eq_succDisc ha hR hread' hPτ hPh hμ hm hν hΓr hpr hΓ
  ext x
  constructor
  · -- A value of `P'` is a chain of `succChains`.
    rintro ⟨⟨τ', ⟨y, s⟩, v'⟩, ⟨hτ', ⟨hy, hs⟩, hv'⟩, rfl⟩
    have hτ'c := hIcc hτ'
    obtain ⟨u, hu, hσ, hΓu, hentr⟩ := hP'e τ' hτ'c y hy s hs v' hv'
    obtain ⟨hmem, hpar⟩ := hP'mem τ' hτ'c (y, s) ⟨hy, hs⟩ v' hv'
    have hq := hm (x := (τ', y, s)) ⟨hτ'c, hy, hs⟩
    have hinit : Fin.init τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Ioc 0 a) :=
      mapsTo_finInit_univ_pi (s := fun _ ↦ Ioc 0 a') (fun _ ↦ Ioc_subset_Ioc_right ha) hτ'
    have hνr : ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u ∈
        closedBall (0 : (D.B k).unstable) (D.r k) := (hν _ hq u hu).1
    obtain ⟨h1, h2, h3⟩ := hP' τ' ((y, s), v')
    rw [hσ] at h1 h3
    refine ⟨D.mem_pieceChains_of_forall_mem hmem fun j ↦ ?_,
      ⟨(Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u),
        ⟨hinit, hy, hνr⟩, ?_⟩, ?_⟩
    · rw [hpar]
      exact hτ' j (mem_univ j)
    · rw [h2, h1, h3]
      exact Prod.ext rfl (Prod.ext (hPτ _ (hIcc hinit) y hy _ hνr) rfl)
    · rw [hentr, NegGradientBoxChart.readStable_read _
        (hread' ⟨hΓu, closedBall_subset_closedBall hR hu⟩), hpr _ hq u hu]
      exact mem_closedBall_zero_iff.1 hs
  · -- A chain of `succChains` is a value of `P'`.
    rintro ⟨hx, ⟨⟨τ, y, v⟩, ⟨hτ, hy, hv⟩, hxP⟩, hs⟩
    obtain ⟨x₀, τ', ps⟩ := x
    have hτ' : τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Ioc 0 a') :=
      fun j _ ↦ (D.mem_pieceChains_iff.1 hx j).1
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
    have hq := hm (x := (τ', y, s)) ⟨hτ'c, hy, hsδ⟩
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
    obtain ⟨v', hv', hxv'⟩ := D.exists_eq_of_mem_paramChains_succ hΦ ha hT₁ he hR hread' hPh hm
      hν hΓr hh₁ htie hP' hP'mem hP'h hP'e τ' hτ'c y hy s hsδ u hu' (x₀, τ', ps)
      (D.pieceChains_mono hI _ hx) rfl (by rw [hvν]; exact hxP)
    exact ⟨_, ⟨hτ', ⟨hy, hsδ⟩, hv'⟩, hxv'.symm⟩

/-! ### Moving the passage between two boxes along its orbit -/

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
  rw [← D.readsFlow_def.1 hΦ j _ _ hs hseg₀, ← D.readsFlow_def.1 hΦ j _ _ hst (hseg w hw rfl),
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
  rw [← D.readsFlow_def.1 hΦ j _ _ hs hseg, ← D.readsFlow_def.1 hΦ j _ _ hst hseg',
    ← Flow.map_add, add_comm t]

/-- **Moving the entrance of a piece along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `q` be a piece of box `j` of box time `s ≥ 0`, with any exit
set. If `s - t ≥ 0` and the image of the entrance point `q.1` under the flow for the time `t` is
read from a point `(γ'' w, w)` of a disc `γ''`, `‖w‖ ≤ ρ₀ j`, whose orbit under `Φ j` stays in
the box over `[0, s - t]`, then that image followed by the exit point of `q` is a piece of box
`j` of box time `s - t` along `γ''`, with free exit. -/
theorem mk_negGradientFlow_fst_mem_segmentPieces_sub (hΦ : D.ReadsFlow) {j : ℕ}
    {γ' γ'' : (D.B j).unstable → (D.B j).stable} {X : Set ((D.B j).stable × (D.B j).unstable)}
    {s t : ℝ} (hs : 0 ≤ s) (hst : 0 ≤ s - t) {q : M × M} (hq : q ∈ D.segmentPieces j γ' X s)
    (he : ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
      (D.B j).read (γ'' w, w) = negGradientFlow g hf t q.1 ∧
        ∀ u ∈ Icc 0 (s - t),
          D.Φ j u (γ'' w, w) ∈ closedBall 0 (D.r j) ×ˢ closedBall 0 (D.r j)) :
    (negGradientFlow g hf t q.1, q.2) ∈ D.segmentPieces j γ'' univ (s - t) := by
  obtain ⟨w, hw, he, hseg⟩ := he
  refine D.mem_segmentPieces.2 ⟨w, hw, hseg, mem_univ _, ?_⟩
  rw [← D.readsFlow_def.1 hΦ j _ _ hst hseg, he, ← Flow.map_add, sub_add_cancel,
    D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hs hq]

/-- **Moving the last exit of a chain along its orbit.** Let each `Φ j` read the flow in box `j`
(`BoxChainData.ReadsFlow`), and let `(x₀, snoc τ a, snoc p q)` be a chain through the first
`k + 1` boxes with box parameters in `I` along the discs `Γ` (`BoxChainData.paramChains`), with
`0 < a ≤ 1`. Let `t` be a time with `a * Real.exp (-t) ∈ I` and `a * Real.exp (-t) ≤ 1`, such
that the disc of box `k` on the chain `(x₀, τ, p)` is the same at the parameters `a` and
`a * Real.exp (-t)`, and the orbit of `Φ k` from each point of that disc read as the entrance
point `q.1` stays in the box over the new box time `-Real.log (a * Real.exp (-t))`. Then moving
the exit point of box `k` by the flow for the time `t`, and the parameter of box `k` to
`a * Real.exp (-t)`, gives again a chain of `D.paramChains Γ I (k + 1)`. -/
theorem snoc_negGradientFlow_snd_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a t : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ a : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.paramChains Γ I (k + 1))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hat₁ : a * Real.exp (-t) ≤ 1) (hatI : a * Real.exp (-t) ∈ I)
    (hΓ : Γ k x₀ τ p (a * Real.exp (-t)) = Γ k x₀ τ p a)
    (hseg : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ p a w, w) = q.1 →
        ∀ u ∈ Icc 0 (-Real.log (a * Real.exp (-t))),
          D.Φ k u (Γ k x₀ τ p a w, w) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    (x₀, (Fin.snoc τ (a * Real.exp (-t)) : Fin (k + 1) → ℝ),
      (Fin.snoc p (q.1, negGradientFlow g hf t q.2) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  obtain ⟨hx, -, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  have hat : 0 < a * Real.exp (-t) := mul_pos ha (Real.exp_pos _)
  have hlog : -Real.log (a * Real.exp (-t)) = -Real.log a + t := by
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [D.boxPieces_of_pos ha] at hq
  rw [hlog] at hseg
  refine D.mem_pieceChains_snoc.2 ⟨hx, hatI, ?_, hfst⟩
  rw [D.boxPieces_of_pos hat, hΓ, hlog]
  exact D.mk_negGradientFlow_snd_mem_segmentPieces_add hΦ
    (neg_nonneg.2 (Real.log_nonpos ha.le ha₁))
    (hlog ▸ neg_nonneg.2 (Real.log_nonpos hat.le hat₁)) hq hseg

/-- **Moving the passage between two boxes along its orbit.** Let each `Φ j` read the flow in box
`j` (`BoxChainData.ReadsFlow`), and let `(x₀, snoc (snoc τ a) b, snoc (snoc p q₁) q₂)` be a chain
through the first `k + 2` boxes with box parameters in `I` along the discs `Γ`
(`BoxChainData.paramChains`), with `0 < a ≤ 1` and `0 < b ≤ 1`. Let `t` be a time with
`a * Real.exp (-t)` and `b * Real.exp t` in `I` and `≤ 1`, such that:
* the disc of box `k` on the chain `(x₀, τ, p)` is the same at the parameters `a` and
  `a * Real.exp (-t)`, and the orbit of `Φ k` from each point of that disc read as the entrance
  point `q₁.1` stays in the box over the new box time `-Real.log (a * Real.exp (-t))`;
* the image of the entrance point `q₂.1` of box `k + 1` under the flow for the time `t` is read
  from a point `(γ'' w, w)`, `‖w‖ ≤ ρ₀ (k + 1)`, of the disc `γ''` that `Γ (k + 1)` gives at the
  parameter `b * Real.exp t` on the moved chain through the first `k + 1` boxes, and the orbit of
  `Φ (k + 1)` from that point stays in the box over the new box time
  `-Real.log (b * Real.exp t)`.

Then the chain with the same first point and first `k` pieces, the exit point `q₁.2` of box `k`
and the entrance point `q₂.1` of box `k + 1` moved by the flow for the time `t`, the exit point
of box `k + 1` unchanged, and the parameters `a * Real.exp (-t)` and `b * Real.exp t` at boxes
`k` and `k + 1`, is again a chain of `D.paramChains Γ I (k + 2)`. -/
theorem snoc_snoc_negGradientFlow_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x₀ : M} {τ : Fin k → ℝ} {p : Fin k → M × M} {a b t : ℝ} {q₁ q₂ : M × M}
    (hx : (x₀, (Fin.snoc (Fin.snoc τ a) b : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p q₁) q₂ : Fin (k + 2) → M × M)) ∈ D.paramChains Γ I (k + 2))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hat₁ : a * Real.exp (-t) ≤ 1) (hatI : a * Real.exp (-t) ∈ I)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbt₁ : b * Real.exp t ≤ 1) (hbtI : b * Real.exp t ∈ I)
    (hΓ : Γ k x₀ τ p (a * Real.exp (-t)) = Γ k x₀ τ p a)
    (hseg : ∀ w ∈ closedBall (0 : (D.B k).unstable) (D.ρ₀ k),
      (D.B k).read (Γ k x₀ τ p a w, w) = q₁.1 →
        ∀ u ∈ Icc 0 (-Real.log (a * Real.exp (-t))),
          D.Φ k u (Γ k x₀ τ p a w, w) ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k))
    (he : ∃ w ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      (D.B (k + 1)).read (Γ (k + 1) x₀ (Fin.snoc τ (a * Real.exp (-t)))
          (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) =
        negGradientFlow g hf t q₂.1 ∧
      ∀ u ∈ Icc 0 (-Real.log (b * Real.exp t)),
        D.Φ (k + 1) u (Γ (k + 1) x₀ (Fin.snoc τ (a * Real.exp (-t)))
            (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2)) (b * Real.exp t) w, w) ∈
          closedBall 0 (D.r (k + 1)) ×ˢ closedBall 0 (D.r (k + 1))) :
    (x₀, (Fin.snoc (Fin.snoc τ (a * Real.exp (-t))) (b * Real.exp t) : Fin (k + 2) → ℝ),
      (Fin.snoc (Fin.snoc p (q₁.1, negGradientFlow g hf t q₁.2))
        (negGradientFlow g hf t q₂.1, q₂.2) : Fin (k + 2) → M × M)) ∈
        D.paramChains Γ I (k + 2) := by
  obtain ⟨hx, -, hq, hfst⟩ := D.mem_pieceChains_snoc.1 hx
  have hbt : 0 < b * Real.exp t := mul_pos hb (Real.exp_pos _)
  have hlog : -Real.log (b * Real.exp t) = -Real.log b - t := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [D.boxPieces_of_pos hb] at hq
  rw [hlog] at he
  refine D.mem_pieceChains_snoc.2 ⟨D.snoc_negGradientFlow_snd_mem_paramChains hΦ hx ha ha₁
    hat₁ hatI hΓ hseg, hbtI, ?_, ?_⟩
  · rw [D.boxPieces_of_pos hbt, hlog]
    exact D.mk_negGradientFlow_fst_mem_segmentPieces_sub hΦ
      (neg_nonneg.2 (Real.log_nonpos hb.le hb₁))
      (hlog ▸ neg_nonneg.2 (Real.log_nonpos hbt.le hbt₁)) hq he
  · simp only [chainEnd_succ, Fin.snoc_last] at hfst ⊢
    rw [hfst, ← Flow.map_add, ← Flow.map_add, add_comm]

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
  continuousOn : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)))
  injOn : InjOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)))
  mem_paramChains : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)),
    P q ∈ D.paramChains Γ (Icc 0 a) (k + 1)
  snd_fst : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)), (P q).2.1 = q.1
  image_eq : P '' ((univ.pi fun _ ↦ Ioc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))) = G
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
  fun τ hτ y hy v hv ↦ hP.snd_fst (τ, y, v) ⟨hτ, hy, hv⟩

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

/-- A parametrization `P` of a set `G` of chains by the corner cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) is a
homeomorphism from `K` onto the closure of `G`. -/
theorem IsParamChart.exists_homeomorph {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) :
    ∃ e : ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k)) : Set _) ≃ₜ closure G,
      ∀ q, (e q : Chains M (k + 1)) = P q.val := by
  rw [← hP.image_eq]
  refine hP.continuousOn.exists_homeomorph_closure_image_of_injOn hP.injOn
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (hP.isCompact.prod (isCompact_closedBall _ _)))
    (prod_mono (pi_mono fun _ _ ↦ Ioc_subset_Icc_self) subset_rfl) ?_
  rw [closure_prod_eq, closure_pi_set]
  refine prod_mono (pi_mono fun _ _ ↦ ?_) subset_closure
  rw [closure_Ioc hP.pos.ne]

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

/-- **Through one box, the first point is determined by the entrance point.** Every map `P`
whose values on the cube `[0, a] × S × closedBall 0 (r 0)` are chains through the first box
with box parameters in some set `I` (`BoxChainData.paramChains`) has the property
`BoxChainData.IsDeterminedByLastEntrance`: the entrance point of the piece of box `0` is the
image of the first point under the flow for the transition time `D.T 0`, and the flow is
injective. -/
theorem isDeterminedByLastEntrance_zero {Y : Type*} {a : ℝ} {S : Set Y} {I : Set ℝ}
    {P : (Fin 1 → ℝ) × Y × (D.B 0).unstable → Chains M 1}
    (hP : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r 0)),
      P q ∈ D.paramChains Γ I 1) :
    D.IsDeterminedByLastEntrance 0 a S P := by
  refine (D.isDeterminedByLastEntrance_def 0 a S P).2
    fun τ hτ τ' hτ' _ y hy v hv v' hv' he ↦ ⟨?_, Subsingleton.elim _ _⟩
  simpa only [chainEnd_zero] using D.chainEnd_init_eq_of_mem_pieceChains_succ
    (hP (τ, y, v) ⟨hτ, hy, hv⟩) (hP (τ', y, v') ⟨hτ', hy, hv'⟩) he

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

/-- **Exit graphs along a parametrization of chains.** Over the cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)` of a parametrization `P` of chains through the
first `k + 1` boxes, the last exit of the chain `P (τ, y, v)` is read in box `k` from
`(h (m (τ, y)) (τ k) v, v)`, where the member map `m` is continuous on `[0, a] ^ (k + 1) × S`
with values in a compact set `A` over which the maps `h` are exit graphs of box `k`
(`SymplecticGeometry.IsBoxExitGraphs`) for the discs `γ` and the bound `T₀ ≥ 0`, and where the
member map `μ` on chains gives back `m (τ, y)` on `P (τ, y, v)`. -/
structure HasChainExitGraphs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ)
    (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) (A : Set X)
    (m : (Fin (k + 1) → ℝ) × Y → X) (μ : Chains M (k + 1) → X)
    (γ : X → (D.B k).unstable → (D.B k).stable) (h : X → ℝ → (D.B k).unstable → (D.B k).stable)
    (T₀ : ℝ) : Prop where
  isCompact : IsCompact A
  nonneg : 0 ≤ T₀
  isBoxExitGraphs : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h
  continuousOn : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S)
  mapsTo : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A
  read_exit : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v)
  apply_eq : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y)

variable {D} in
/-- Exit graphs along a parametrization of chains through the first `k + 1` boxes
(`BoxChainData.HasChainExitGraphs`) are still exit graphs after the entrance radius, the radius
and the transition time of a later box `j > k` are updated. -/
theorem HasChainExitGraphs.updateBox {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {j : ℕ} (hkj : k < j)
    (ρ r T : ℝ) :
    (D.updateBox j ρ r T).HasChainExitGraphs k a S P A m μ γ h T₀ := by
  have hr : (D.updateBox j ρ r T).r k = D.r k := D.r_updateBox_of_ne hkj.ne _ _ _
  have hρ : (D.updateBox j ρ r T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hkj.ne _ _ _
  exact
    { isCompact := hE.isCompact
      nonneg := hE.nonneg
      isBoxExitGraphs := hr ▸ hρ ▸ hE.isBoxExitGraphs
      continuousOn := hE.continuousOn
      mapsTo := hE.mapsTo
      read_exit := hr ▸ hE.read_exit
      apply_eq := hr ▸ hE.apply_eq }

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: on the new family `P'` of the
step through box `k + 1`, the member map built from `μ`, the box parameter of box `k` and the slice
`pr` of the entrance of the last piece gives back the new member map
`(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)`. -/
private theorem succ_memberMap_apply_eq {X Y W : Type*} [SeminormedAddCommGroup W] {k : ℕ}
    {a a' δ₁' : ℝ} (ha : a' ≤ a)
    (hρr : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hPτ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    (hμ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y))
    {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'e : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
        ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ((P' (τ', x, v')).2.1 (Fin.last k).castSucc,
          μ ((P' (τ', x, v')).1, Fin.init (P' (τ', x, v')).2.1, Fin.init (P' (τ', x, v')).2.2),
          pr ((D.B (k + 1)).readStable ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).1)) =
          (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) := by
  rintro τ' hτ' ⟨y, s⟩ ⟨hy, hs⟩ v' hv'
  obtain ⟨u, hu, hσ, hentr⟩ := hP'e τ' hτ' y hy s hs v' hv'
  obtain ⟨h1, h2, h3⟩ := hP' τ' ((y, s), v')
  have hq := hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩
  have hinit : Fin.init τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ Icc_subset_Icc_right ha) hτ'
  have hνr := hν _ hq u hu
  have hx : ((P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u)).1,
      Fin.init τ',
        (P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u)).2.2) =
      P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) :=
    Prod.ext rfl (Prod.ext (hPτ _ hinit y hy _ hνr).symm rfl)
  rw [h2, h1, h3, hσ, hentr, NegGradientBoxChart.readStable_read _
    (hread' ⟨hΓr _ hq hu, closedBall_subset_closedBall hρr hu⟩), hpr _ hq u hu, hx,
    hμ _ hinit y hy _ hνr]

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: the new family `P'` of the
step through box `k + 1` has its first pieces determined by the entrance point of its last piece
(`BoxChainData.IsDeterminedByLastEntrance`). Two values with the same `Fin.init τ'` and `(y, s)`
whose last pieces enter at the same point have the same `u`, since box `k + 1` reads its box
injectively, so they continue the same value of `P`. -/
private theorem isDeterminedByLastEntrance_succ_of_discs {X Y W : Type*}
    [SeminormedAddCommGroup W] {k : ℕ} {a' δ₁' : ℝ}
    (hρr : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'e : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
        ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) :
    D.IsDeterminedByLastEntrance (k + 1) a' (S ×ˢ closedBall 0 δ₁') P' := by
  refine (D.isDeterminedByLastEntrance_def _ _ _ _).2 ?_
  rintro τ hτ τ' hτ' hinit ⟨y, s⟩ ⟨hy, hs⟩ v hv v' hv' he
  obtain ⟨u, hu, hσ, hentr⟩ := hP'e τ hτ y hy s hs v hv
  obtain ⟨u', hu', hσ', hentr'⟩ := hP'e τ' hτ' y hy s hs v' hv'
  have hlast : τ (Fin.last k).castSucc = τ' (Fin.last k).castSucc := by
    simpa only [Fin.init_def] using congrFun hinit (Fin.last k)
  rw [hentr, hentr', ← hinit, ← hlast] at he
  have hq := hm (x := (τ, y, s)) ⟨hτ, hy, hs⟩
  have huu : u = u' := (Prod.mk.inj ((D.B (k + 1)).injOn_read hread'
    ⟨hΓr _ hq hu, closedBall_subset_closedBall hρr hu⟩
    ⟨hΓr _ hq hu', closedBall_subset_closedBall hρr hu'⟩ he)).2
  obtain ⟨h1, -, h3⟩ := hP' τ ((y, s), v)
  obtain ⟨h1', -, h3'⟩ := hP' τ' ((y, s), v')
  rw [h1, h3, h1', h3', hσ, hσ', huu, hinit, hlast]
  exact ⟨rfl, rfl⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: when the last box parameter
of `τ'` vanishes, the map `σ` of the step through box `k + 1` sends `(τ', (y, s), v')` to
`(y, ν (τ' k) (m (Fin.init τ', y)) s 0)`, whatever `v'`. The last piece is broken, so it enters
at the centre `u = 0` of its disc (`BoxChainData.eq_zero_of_mem_paramChains_of_nonpos`). -/
private theorem sigma_eq_of_last_eq_zero_succ_of_discs {X Y W : Type*} [SeminormedAddCommGroup W]
    {k : ℕ} {a a' δ₁' : ℝ} (hρr : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (htie : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ t ∈ Icc 0 a', Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ (Icc 0 a) (k + 2) ∧ (P' (τ', x, v')).2.1 = τ')
    (hP'e : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
        ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), τ' (Fin.last (k + 1)) = 0 →
      ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s 0) := by
  intro τ' hτ' hb y hy s hs v' hv'
  obtain ⟨u, hu, hσ, hentr⟩ := hP'e τ' hτ' y hy s hs v' hv'
  obtain ⟨h1, h2, h3⟩ := hP' τ' ((y, s), v')
  have hq := hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩
  obtain ⟨hmem, hpar⟩ := hP'mem τ' hτ' (y, s) ⟨hy, hs⟩ v' hv'
  have hdisc : Γ (k + 1) (P' (τ', (y, s), v')).1 (Fin.init (P' (τ', (y, s), v')).2.1)
      (Fin.init (P' (τ', (y, s), v')).2.2) ((P' (τ', (y, s), v')).2.1 (Fin.last (k + 1))) =
      Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s := by
    rw [h1, h2, h3, hσ]
    exact htie (Fin.init τ') (mapsTo_finInit_univ_pi (fun _ ↦ subset_rfl) hτ') y hy s hs u hu _
      (hτ' _ (mem_univ _))
  have hu0 : u = 0 := D.eq_zero_of_mem_paramChains_of_nonpos hmem
    (by rw [hpar, hb]) hread' hρr (hdisc ▸ hΓr _ hq) hu (hdisc ▸ hentr)
  rw [hσ, hu0]

variable {D} in
/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: for `a' ≤ a` and `a' ≤ τ₁`,
the new member map `(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)` maps
`[0, a'] ^ (k + 2) × S × closedBall 0 δ₁'` into `[0, τ₁] × A × closedBall 0 δ₁'`, since the member
map `m` of the exit graphs maps `[0, a] ^ (k + 1) × S` into `A`. -/
private theorem HasChainExitGraphs.mapsTo_succ {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {a' τ₁ δ₁' : ℝ} (ha : a' ≤ a)
    (hτ₁ : a' ≤ τ₁) :
    MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
      (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') := by
  rintro ⟨τ', y, s⟩ ⟨hτ', hy, hs⟩
  exact ⟨⟨(hτ' _ (mem_univ _)).1, (hτ' _ (mem_univ _)).2.trans hτ₁⟩,
    hE.mapsTo ⟨mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a')
      (fun _ ↦ Icc_subset_Icc_right ha) hτ', hy⟩, hs⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: let `D'` be `D` with entrance
radius `ρ₂ ≤ r'`, radius `r'` and transition time `T` at box `k + 1`
(`BoxChainData.updateBox`). Then the disc `D'.succDisc μ Γ' pr`, put at box `k + 1` of `Γ`, is
`Γ' (τ k) (m (τ, y)) s` at every box parameter in `[0, a']` on the chain
`P (τ, y, ν (τ k) (m (τ, y)) s u)`, for `τ ∈ [0, a'] ^ (k + 1)`, `y ∈ S`, `‖s‖ ≤ δ₁'` and
`‖u‖ ≤ ρ₂`, as `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs` asks of the
discs. This is `BoxChainData.apply_eq_of_eq_succDisc` for `D'`, with the hypotheses stated for
`D`. -/
private theorem apply_eq_succDisc_updateBox {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] {k : ℕ} {a a' δ₁' ρ₂ r' T T₀ : ℝ}
    (ha : a' ≤ a) (hρr : ρ₂ ≤ r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X}
    {μ : Chains M (k + 1) → X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (closedBall 0 r'))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2) :
    ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        ∀ t ∈ Icc 0 a', Function.update Γ (k + 1)
            ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr) (k + 1)
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s := by
  have hP₁ := hP.updateBox k.lt_succ_self ρ₂ r' T
  have hE₁ := hE.updateBox k.lt_succ_self ρ₂ r' T
  set D' := D.updateBox (k + 1) ρ₂ r' T
  have hr : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hrk : D'.r k = D.r k := D.r_updateBox_of_ne (by omega) _ _ _
  have hTT : D'.T (k + 1) = T := D.T_updateBox_self _ _ _ _
  rw [← hrk, ← hTT] at hν
  rw [← hr] at hread' hΓr hρr
  exact D'.apply_eq_of_eq_succDisc ha hρr hread' hP₁.snd_fst_apply hE₁.read_exit hE₁.apply_eq hm
    hν hΓr hpr (Function.update_self _ _ _)

/-- The step through box `k + 1` once the data at the new box are given, in the form of the
conclusion of `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs`, for the data
`D'`, which is `D` with entrance radius `ρ₂`, radius `r'` and transition time `T` at box `k + 1`
(`BoxChainData.updateBox`), and for `Γ` with the disc `D'.succDisc μ Γ' pr` at box `k + 1`: the
new family `P'` is a parametrization of `succChains` (`BoxChainData.IsParamChart`), it has exit
graphs `h₁` along it (`BoxChainData.HasChainExitGraphs`), its first pieces are determined by the
entrance point of its last piece (`BoxChainData.IsDeterminedByLastEntrance`), they do not depend
on the exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), and at
`τ' = 0` it continues `P (0, y, z)`. -/
private theorem isParamChart_succ_aux (hΦ : D.ReadsFlow) {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] [ProperSpace W] {k : ℕ}
    {a a' δ₁' T₀ T₁ ρ₂ r' T : ℝ} (hr' : r' ≤ D.r (k + 1)) (ha' : 0 < a') (ha : a' ≤ a)
    (haT₀ : a' ≤ Real.exp (-T₀)) (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hδ₁' : 0 ≤ δ₁')
    (hρ₀ : 0 ≤ ρ₂) (hρr : ρ₂ ≤ r')
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hS : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hU : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X}
    {μ : Chains M (k + 1) → X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {A₁ : Set (ℝ × X × W)}
    (hA₁ : IsCompact A₁)
    (hmc : ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')))
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 r' \ {0}))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (hh₁ : IsBoxExitGraphs (D.Φ (k + 1)) r' ρ₂ T₁ (fun q ↦ Γ' q.1 q.2.1 q.2.2) A₁ h₁)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    (hσm : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')) (S ×ˢ closedBall 0 (D.r k)))
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'c : ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')))
    (hP'inj : InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')))
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        P' (τ', x, v') ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains (Function.update Γ (k + 1)
          ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (Icc 0 a) (k + 2) ∧
        (P' (τ', x, v')).2.1 = τ')
    (hP'h : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
          (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
            v'))
    (hP'e : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
        ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
          (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u))
    {z : (D.B k).unstable}
    (hνz : ∀ p ∈ A, ν 0 p 0 0 = z) :
    (D.updateBox (k + 1) ρ₂ r' T).IsParamChart
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') ((D.updateBox (k + 1) ρ₂ r' T).succChains G
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          a' δ₁' pr) P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).HasChainExitGraphs (k + 1) a' (S ×ˢ closedBall 0 δ₁') P' A₁
        (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        (fun x ↦ (x.2.1 (Fin.last k).castSucc, μ (x.1, Fin.init x.2.1, Fin.init x.2.2),
          pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)))
        (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁ ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsDeterminedByLastEntrance (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsIndependentOfExitAtBrokenLast (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') P' ∧
      ∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
          Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2 := by
  have ha₁ : a' ≤ 1 := haT₀.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hE.nonneg))
  have hΓr' : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (closedBall 0 r') :=
    fun q hq ↦ (hΓr q hq).mono_right (sdiff_subset.trans ball_subset_closedBall)
  have htie := D.apply_eq_succDisc_updateBox ha hρr hread' hP hE hm hν hΓr' hpr
  -- The radii and the transition time of box `k + 1` are those of the data `D'`.
  have hP₁ := (hP.updateBox k.lt_succ_self ρ₂ r' T).update_of_lt k.lt_succ_self
    ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)
  have hE₁ := hE.updateBox k.lt_succ_self ρ₂ r' T
  have hΦ₁ := hΦ.updateBox hr' ρ₂ T
  set D' := D.updateBox (k + 1) ρ₂ r' T
  have hD : D'.ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hr : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hrk : D'.r k = D.r k := D.r_updateBox_of_ne (by omega) _ _ _
  have hTT : D'.T (k + 1) = T := D.T_updateBox_self _ _ _ _
  rw [← hTT] at hν
  simp only [← hr, ← hrk, ← hD] at hread hread' hS hU hν hΓr hΓr' hpr hh₁ hσm hP'c hP'inj ⊢
  simp only [← hr, ← hD] at hP'mem hP'h hP'e htie hρ₀ hρr
  replace hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D'.ρ₀ (k + 1)))
      (closedBall 0 (D'.r (k + 1)) \ {0}) := fun q hq ↦
    (hΓr q hq).mono_right (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hσ0 := D'.sigma_eq_of_last_eq_zero_succ_of_discs hρr hread' hm hΓr' htie hP' hP'mem
    hP'e
  refine ⟨⟨hP₁.isCompact.prod (isCompact_closedBall _ _), ha', hP'c, hP'inj,
    fun ⟨τ', x, v'⟩ hq ↦ ?_, fun ⟨τ', x, v'⟩ hq ↦ (hP'mem τ' hq.1 x hq.2.1 v' hq.2.2).2, ?_,
    D'.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs hΦ₁ ha ha₁ hP₁.eq_zero_iff hσm
      (fun τ' x ↦ ⟨(hP' τ' x).1, (hP' τ' x).2.2⟩) hP'mem hS hU ((D.B (k + 1)).injOn_read hread')
      hρ₀ hρr (fun τ' hτ' y hy s hs ↦ hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) hΓr
      (fun τ' hτ' y hy s hs v' hv' ↦ (hP'e τ' hτ' y hy s hs v' hv').imp fun _ h ↦ ⟨h.1, h.2.1⟩)
      htie⟩, ⟨hA₁, hT₁, hh₁, hmc, hm, hP'h, ?_⟩, ?_, ?_, ?_⟩
  · -- The new chains have box parameters in `[0, a']`.
    obtain ⟨hmem, hpar⟩ := hP'mem τ' hq.1 x hq.2.1 v' hq.2.2
    exact D'.mem_pieceChains_of_forall_mem hmem fun j ↦ by rw [hpar]; exact hq.1 j (mem_univ j)
  · -- The positive part of the new cube parametrizes `succChains`.
    rw [← hP₁.image_eq]
    refine D'.image_eq_succChains hΦ₁ ha (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ha))
      hE₁.nonneg haT₀ hT₁ he le_rfl hρr hread hread' hE₁.isBoxExitGraphs hE₁.mapsTo
      hP₁.snd_fst_apply hE₁.read_exit hE₁.apply_eq hm hν hΓr' hpr hh₁
      (Function.update_self _ _ _) hP' hP'mem hP'h fun τ' hτ' y hy s hs v' hv' ↦ ?_
    obtain ⟨u, hu, hσ, hentr⟩ := hP'e τ' hτ' y hy s hs v' hv'
    exact ⟨u, hu, hσ, hΓr' _ (hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) hu, hentr⟩
  · -- The member map on the new chains gives back the new member map.
    exact D'.succ_memberMap_apply_eq ha hρr hread' hP₁.snd_fst_apply hE₁.apply_eq hm
      (fun q hq u hu ↦ (hν q hq u hu).1) hΓr' hpr hP' hP'e
  · exact D'.isDeterminedByLastEntrance_succ_of_discs hρr hread' hm hΓr' hP' hP'e
  · -- At a broken last box, `σ` does not depend on `v'`, so neither do the first pieces.
    rintro τ' hτ' hb ⟨y, s⟩ ⟨hy, hs⟩ v hv v' hv'
    obtain ⟨h1, -, h3⟩ := hP' τ' ((y, s), v)
    obtain ⟨h1', -, h3'⟩ := hP' τ' ((y, s), v')
    rw [h1, h3, h1', h3', hσ0 τ' hτ' hb y hy s hs v hv, hσ0 τ' hτ' hb y hy s hs v' hv']
    exact ⟨rfl, rfl⟩
  · -- At `τ' = 0` the new chains continue the chains of `P` at `τ = 0` and `v = z`.
    intro y hy v' hv'
    have h0 : (0 : Fin (k + 2) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a' := fun _ _ ↦ ⟨le_rfl, ha'.le⟩
    have hinit0 : Fin.init (0 : Fin (k + 2) → ℝ) = 0 := by ext; simp [Fin.init_def]
    obtain ⟨h1, -, h3⟩ := hP' 0 ((y, 0), v')
    rw [hσ0 0 h0 rfl y hy 0 (mem_closedBall_self hδ₁') v' hv', hinit0, Pi.zero_apply,
      hνz _ (hE.mapsTo ⟨fun _ _ ↦ ⟨le_rfl, hP.pos.le⟩, hy⟩)] at h1 h3
    exact ⟨h1, h3⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: if `‖v‖ ≤ r k` and the
transition of time `T` carries the exit point of box `k` read from `(h p 0 v, v)`, with `p` a
member of exit graphs `h`, to the point of box `k + 1` read from `(w, 0)`, where `w` is the
stable vector read as the entrance vector `z'` of the orbit of the exit vector `z`, then
`v = z`, since an exit graph vanishes at `τ = 0`. -/
private theorem eq_of_negGradientFlow_read_exitGraph_zero {X : Type*} [TopologicalSpace X]
    {k : ℕ} {A : Set X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable} {T₀ : ℝ}
    (hh : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) {z' : E} (hPz' : z' ∈ range (D.B (k + 1)).P)
    {T : ℝ} (hTz : negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) =
      (D.B (k + 1)).q.symm z')
    {p : X} (hp : p ∈ A) {w : (D.B (k + 1)).stable}
    (hw : w = (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩) {v : (D.B k).unstable}
    (hflow : v ∈ closedBall 0 (D.r k) ∧
      negGradientFlow g hf T ((D.B k).read (h p 0 v, v)) = (D.B (k + 1)).read (w, 0)) :
    v = z := by
  obtain ⟨hv, hflow⟩ := hflow
  rw [hh.apply_zero hp hv, hw] at hflow
  have h0 := mem_closedBall_self (x := (0 : (D.B k).stable)) ((norm_nonneg z).trans hzδ.le)
  exact (D.B k).eq_of_negGradientFlow_read_eq (D.B (k + 1))
    (hread ⟨h0, mem_closedBall_zero_iff.2 hzδ.le⟩) (hread ⟨h0, hv⟩) hPz' hTz hflow

/-- **The step of the gluing through one more box, as a parametrization of the next chains, with
the slope chosen first.** Let `P` parametrize a set `G` of chains through the first `k + 1` boxes
by the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`), with exit
graphs `h` of box `k` along it for the member maps `m` and `μ`
(`BoxChainData.HasChainExitGraphs`). Take the hypotheses of
`BoxChainData.exists_continuousOn_mem_paramChains_succ` at the boxes `k` and `k + 1`: in
particular `c (k + 2)` is nondegenerate of Morse index neither `0` nor `finrank ℝ E`, and the
orbit through the point `x` read from the exit vector `z` of box `k` tends to `c (k + 2)`.

Then there are a slope bound `L'` and a time `T₂` such that the entrance point
`(D.B (k + 1)).q (φ T x)` tends to `0` as `T → ∞`, and for every transition time `T ≥ T₂` the
point `φ T x` lies in the source of `(D.B (k + 1)).q` and is read there in the range of
`(D.B (k + 1)).P` with norm less than `ρ'`, and for the entrance vector `z'` and the tangent
space `V` that `T` gives, there are a complement `C` of the slice space `W = V.comap inl` and the
slice coordinate `pr`, the projection of `w - w₀` onto `W` along `C`, `w₀` the stable vector read
as `z'`, with the following property. For every radius `r' ≤ r (k + 1)` of box `k + 1` at which
the chart of box `k + 1` reads its box, `Φ (k + 1)` is a continuous box semiflow, the axes of box
`k + 1` lie in the stable and unstable sets of `c (k + 2)`, and `w₀ ≠ 0` lies in the open ball of
radius `r'`, there are `δ₁', δ₂' > 0` such that, for every entrance radius
`ρ₂ ∈ (0, min δ₂' r']` and all box estimates at box `k + 1` of radius `r'` with slope bound at
least `L'`, there are `τ₁ > 0`,
`a' ∈ (0, a]` with `a' ≤ τ₁`, `T₁` with `a' ≤ e ^ (-T₁)`, discs `Γ'`, exit graphs `h₁`, a map
`P'`, `ε' > 0` and an exit coordinate `ν` with the following properties, where `D'` is `D`
with entrance
radius `ρ₂`, radius `r'` and transition time `T` at box `k + 1` (`BoxChainData.updateBox`) and
`Γ₁` is `Γ` with disc
`D'.succDisc μ Γ' pr` at box `k + 1`:
* `P'` parametrizes the chains `D'.succChains G Γ₁ a' δ₁' pr` by the cube
  `[0, a'] ^ (k + 2) × (S × closedBall 0 δ₁') × closedBall 0 r'`;
* it has the exit graphs `h₁` of box `k + 1` along it, over the compact set
  `[0, τ₁] × A × closedBall 0 δ₁'` of members, for the member maps
  `(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)` and
  `x ↦ (x.2.1 k, μ (initial part of x), pr (readStable (entrance of the last piece of x)))`;
* two values `P' (τ, x, v)` and `P' (τ', x, v')` with `Fin.init τ = Fin.init τ'` whose last
  pieces enter box `k + 1` at the same point have the same first point and the same first
  `k + 1` pieces (`BoxChainData.IsDeterminedByLastEntrance`);
* for `τ` with `τ (k + 1) = 0`, the values `P' (τ, x, v)` and `P' (τ, x, v')` have the same
  first point and the same first `k + 1` pieces
  (`BoxChainData.IsIndependentOfExitAtBrokenLast`);
* at `τ' = 0`, for `y ∈ S`, `s = 0` and every `v'`, the chain `P' (0, (y, 0), v')` has the first
  point and the first `k + 1` pieces of the broken chain `P (0, y, z)`;
* for every member `q = (τ, p, s)` of `[0, τ₁] × A × closedBall 0 δ₁'` and `‖u‖ ≤ ρ₂`, the
  transition `negGradientFlow g hf T` carries the point read from `(h p τ (ν τ p s u), ν τ p s u)`
  in box `k`, with `‖ν τ p s u‖ ≤ r k`, to the point read from `(Γ' τ p s u, u)` in box `k + 1`,
  and the disc point `Γ' τ p s u` has slice coordinate `pr (Γ' τ p s u) = s`;
* for `τ ∈ [0, a']` and `p ∈ A`, every exit vector `v` with `‖v - z‖ ≤ ε'` is `ν τ p s u` for
  some `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`;
* every chain of `D'` along `Γ₁` with box parameters `τ' ∈ [0, a'] ^ (k + 2)` that continues a
  chain `P (Fin.init τ', y, v)` with `y ∈ S` and `‖v - z‖ ≤ ε'` is `P' (τ', (y, s), v')` for some
  `‖s‖ ≤ δ₁'` and `‖v'‖ ≤ r'`.

So `L'` comes before the radius and the transition time of box `k + 1`, and the conclusion has
the form of the hypothesis at the next box. By `BoxChainData.IsParamChart.exists_homeomorph` the
map `P'` is a homeomorphism from its cube onto the closure of the chains `succChains`, whose face
`τ' = 0` consists of chains broken at all `k + 2` boxes. -/
theorem IsParamChart.exists_succ (hMS : IsMorseSmaleGradient g f) {k : ℕ}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1)) = 0)
    (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1 + 1)) = 0)
    (hnd' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)) < Module.finrank ℝ E) {ρ ρ' : ℝ}
    (hρ' : 0 < ρ')
    (hρq : closedBall (0 : E) ρ ⊆ (D.B k).q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ (D.B (k + 1)).q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      ((D.B (k + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) ↔
        w ∈ range (D.B (k + 1)).P))
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1))))
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Y : Type*} [TopologicalSpace Y] {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {X : Type*} [TopologicalSpace X] {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) :
    ∃ L' : ℝ≥0, ∃ T₂ : ℝ,
    Tendsto (fun T ↦ (D.B (k + 1)).q
      (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) atTop (𝓝 0) ∧
    ∀ T ≥ T₂,
    negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) ∈
      (D.B (k + 1)).q.source ∧
    ‖(D.B (k + 1)).q (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))‖ <
      ρ' ∧
    (D.B (k + 1)).q (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))) ∈
      range (D.B (k + 1)).P ∧
    ∀ {z' : E}, ‖z'‖ < ρ' → ∀ hPz' : z' ∈ range (D.B (k + 1)).P,
    negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) =
      (D.B (k + 1)).q.symm z' →
    ∀ {V : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
      LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E))},
    V = (D.B k).transportedTangent (D.B (k + 1)) T ((D.B k).unstableEquivKer z) →
    ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C,
    ∃ pr : (D.B (k + 1)).stable → V.comap (LinearMap.inl ℝ _ _),
    (∀ w, pr w = Submodule.projectionOnto _ C hC
      ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩)) ∧
    ∀ r' ≤ D.r (k + 1),
    MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target →
    IsBoxSemiflow (D.Φ (k + 1)) r' →
    ContinuousOn
      (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')) →
    (∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1))) →
    (∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1))) →
    (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩ ∈ ball 0 r' \ {0} →
    ∃ δ₁' > (0 : ℝ), ∃ δ₂' > (0 : ℝ), ∀ ρ₂ ∈ Ioc 0 (min δ₂' r'),
      ∀ {S₁ : ℝ≥0}, L' ≤ S₁ → FlowBoxEstimates (D.Φ (k + 1)) r' S₁ →
      ∀ {κ ε : ℝ≥0} {L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable},
        SlabBoxEstimates (D.Φ (k + 1) 1) r' κ ε L → κ < 1 →
      ∀ {θ : ℝ≥0}, 1 < θ →
        θ + ε * (1 + S₁) ≤
          ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ →
        κ * S₁ + ε ≤ θ * S₁ →
      ∃ τ₁ > (0 : ℝ), ∃ a' ∈ Ioc 0 a, ∃ T₁ : ℝ,
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable →
        (D.B (k + 1)).stable,
      ∃ h₁ : ℝ × X × V.comap (LinearMap.inl ℝ _ _) → ℝ → (D.B (k + 1)).unstable →
        (D.B (k + 1)).stable,
      ∃ P' : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) × (D.B (k + 1)).unstable →
        Chains M (k + 2),
      ∃ ε' > (0 : ℝ),
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B k).unstable,
        a' ≤ Real.exp (-T₁) ∧
        a' ≤ τ₁ ∧
        (D.updateBox (k + 1) ρ₂ r' T).IsParamChart
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (k + 1)
          a' (S ×ˢ closedBall 0 δ₁')
          ((D.updateBox (k + 1) ρ₂ r' T).succChains G
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            a' δ₁' pr) P' ∧
        (D.updateBox (k + 1) ρ₂ r' T).HasChainExitGraphs
          (k + 1) a' (S ×ˢ closedBall 0 δ₁') P' (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
          (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
          (fun x ↦ (x.2.1 (Fin.last k).castSucc, μ (x.1, Fin.init x.2.1, Fin.init x.2.2),
            pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)))
          (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁ ∧
        (D.updateBox (k + 1) ρ₂ r' T).IsDeterminedByLastEntrance (k + 1) a'
          (S ×ˢ closedBall 0 δ₁') P' ∧
        (D.updateBox (k + 1) ρ₂ r' T).IsIndependentOfExitAtBrokenLast (k + 1) a'
          (S ×ˢ closedBall 0 δ₁') P' ∧
        (∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
          (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
            Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2) ∧
        (∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
          ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
          (ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
            negGradientFlow g hf T ((D.B k).read
              (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
              (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u)) ∧
          pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2) ∧
        (∀ τ ∈ Icc 0 a', ∀ p ∈ A, ∀ v ∈ closedBall z ε',
          ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ν τ p s u = v) ∧
        ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ closedBall z ε',
          ∀ x ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            (Icc 0 a') (k + 2),
          x.2.1 = τ' → P (Fin.init τ', y, v) = (x.1, Fin.init τ', Fin.init x.2.2) →
          ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
              x = P' (τ', (y, s), v') := by
  -- The slope `L'` and the time `T₂`, from the step with the slope chosen first.
  obtain ⟨L', T₂, hlim, H⟩ := D.exists_continuousOn_mem_paramChains_succ hMS hc hc' hnd' hind
    hind' hρ' hρq hU hρq' hS' hzδ hzρ hz hΦ hread hE.isCompact hE.nonneg hE.isBoxExitGraphs
    (I := Icc 0 a) hP.continuousOn hE.continuousOn hE.mapsTo hE.read_exit
  refine ⟨L', T₂, hlim, fun T hT ↦ ?_⟩
  obtain ⟨hsrc, hlt, hmem, H⟩ := H T hT
  refine ⟨hsrc, hlt, hmem, fun {z'} hz' hPz' hTz {V} hV ↦ ?_⟩
  obtain ⟨C, hC, τ₀, hτ₀, δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hslice, -, hΓ00, -, hν, H⟩ :=
    H hz' hPz' hTz (fun _ ↦ rfl) hV
  set pr : (D.B (k + 1)).stable → V.comap (LinearMap.inl ℝ _ _) := fun w ↦
    Submodule.projectionOnto _ C hC ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩)
  refine ⟨C, hC, pr, fun _ ↦ rfl, fun r' hr' hread' hΦ' hΦc' hSs hUu hR ↦ ?_⟩
  obtain ⟨τ₁, hτ₁, δ₁', hδ₁', δ₂', hδ₂', hρ⟩ := H r' hr' hread' hΦ' hΦc' hR
  refine ⟨δ₁', hδ₁'.1, δ₂', hδ₂'.1, fun ρ₂ hρ₂ {S₁} hLS hΦs {κ ε L} hΦ₁ hκ {θ} hθ hθS hS ↦ ?_⟩
  obtain ⟨τ₃, hτ₃, ε', hε', hcov, hrest⟩ := hρ ρ₂ hρ₂
  obtain ⟨T₁, hT₁, h₁, hA₁, hh₁, hball, hP'⟩ := hrest hLS hΦs hΦ₁ hκ hθ hθS hS
  have hρδ : ρ₂ ≤ δ₂ := (le_min_iff.1 hρ₂.2).1.trans hδ₂'.2
  -- The bound `a'` on the new box parameters.
  obtain ⟨a', ha', haa, ha3, haT₀, haT₁⟩ : ∃ a' > 0, a' ≤ a ∧ a' ≤ τ₃ ∧ a' ≤ Real.exp (-T₀) ∧
      a' ≤ Real.exp (-T₁) :=
    ⟨min (min a τ₃) (min (Real.exp (-T₀)) (Real.exp (-T₁))), by simp [hP.pos, hτ₃.1, Real.exp_pos],
      by simp, by simp, by simp, by simp⟩
  have hm := hE.mapsTo_succ (W := V.comap (LinearMap.inl ℝ _ _)) (δ₁' := δ₁') haa
    (ha3.trans hτ₃.2)
  -- The exit coordinate of the broken trajectory is `z`.
  have hνz : ∀ p ∈ A, ν 0 p 0 0 = z := fun p hp ↦
    D.eq_of_negGradientFlow_read_exitGraph_zero hE.isBoxExitGraphs hread hzδ hPz' hTz hp
      (hΓ00 p hp) (hν 0 ⟨le_rfl, hτ₀.le⟩ p hp 0 (mem_closedBall_self hδ₁.le) 0
        (mem_closedBall_self hδ₂.le))
  -- The transport and the slices over the new members, for the data `D` and the time `T`.
  have hνT : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      (ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u)) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2 := fun q hq u hu ↦ by
    have hq₁ := Icc_subset_Icc_right hτ₁.2 hq.1
    have hq₃ := closedBall_subset_closedBall hδ₁'.2 hq.2.2
    have hu' := closedBall_subset_closedBall hρδ hu
    exact ⟨hν q.1 hq₁ q.2.1 hq.2.1 q.2.2 hq₃ u hu',
      (hslice q.1 hq₁ q.2.1 hq.2.1 q.2.2 hq₃ u hu').2⟩
  have hρr : ρ₂ ≤ r' := (le_min_iff.1 hρ₂.2).2
  -- The step with the disc `D'.succDisc μ Γ' pr` at box `k + 1`, `D'` the updated data.
  obtain ⟨σ, P', hP'e, -, hσm, hP'eq, hP'c, hP'mem, hmc, -, hP'h, hinj, hreach⟩ :=
    hP' haa (Icc_subset_Icc_right haa) ha3 haT₁
      (Γ := Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
      (fun τ hτ y hy v hv ↦ ⟨(hP.update_of_lt k.lt_succ_self _).mem_paramChains _ ⟨hτ, hy, hv⟩,
        hP.snd_fst_apply τ hτ y hy v hv⟩)
      (D.apply_eq_succDisc_updateBox haa hρr hread' hP hE hm (fun q hq u hu ↦ (hνT q hq u hu).1)
        (fun q hq ↦ (hball q hq).mono_right (sdiff_subset.trans ball_subset_closedBall))
        (fun q hq u hu ↦ (hνT q hq u hu).2))
  refine ⟨τ₁, hτ₁.1, a', ⟨ha', haa⟩, T₁, Γ', h₁, P', ε', hε', ν, haT₁, ha3.trans hτ₃.2, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.isParamChart_succ_aux hΦ hr' ha' haa haT₀ hT₁ haT₁ hδ₁'.1.le
    hρ₂.1.le hρr hread hread' hSs hUu hP hE hA₁ hmc hm (fun q hq u hu ↦ (hνT q hq u hu).1) hball
    (fun q hq u hu ↦ (hνT q hq u hu).2) hh₁ hσm hP'eq hP'c (hinj hP.injOn) hP'mem hP'h hP'e hνz
  -- A chain with box parameters in `[0, a']` is one with box parameters in `[0, a]`.
  exact ⟨h1, h2, h3, h4, h5, hνT, fun τ hτ ↦ hcov τ (Icc_subset_Icc_right ha3 hτ),
    fun τ' hτ' y hy v hv x hx ↦ hreach τ' hτ' y hy v hv x
      ((D.updateBox (k + 1) ρ₂ r' T).pieceChains_mono (Icc_subset_Icc_right haa) _ hx)⟩

end BoxChainData

end SymplecticGeometry

end

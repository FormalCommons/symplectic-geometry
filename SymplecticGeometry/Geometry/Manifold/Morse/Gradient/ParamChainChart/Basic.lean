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
* `SymplecticGeometry.BoxChainData.snoc_negGradientFlow_snd_mem_paramChains`: moving the last
  exit point of a chain of `paramChains` with positive last box parameter `a` along its orbit by
  a time `t`, with `a` multiplied by `Real.exp (-t)`, gives again a chain of `paramChains`, when
  the disc of box `k` is the same at both parameters and the moved orbit segment stays in its
  box; and
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add`,
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos`,
  `SymplecticGeometry.BoxChainData.mk_negGradientFlow_fst_mem_segmentPieces_sub`: the same for
  the exit and the entrance of one piece. The moves of the passage between two boxes are in
  `ParamChainPassage.lean`, and the moves of the last exit point of a value of a
  parametrization along its orbit in `ParamChainMove.lean`.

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

/-! ### Moving exits and entrances along their orbits -/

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

end BoxChainData

end SymplecticGeometry

end

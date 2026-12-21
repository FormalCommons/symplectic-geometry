/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerStep
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStep
import SymplecticGeometry.Data.Fin.Tuple.Set

/-!
# Continuous families of chains with exit graphs, one box further

This file proves the step of the gluing through several boxes of `SymplecticGeometry.BoxChainData`
that goes from chains through the boxes `0, …, k` to chains through the boxes `0, …, k + 1`, when
the exit of the last box is described by exit graphs. Let `P` be a continuous family of chains
through the first `k + 1` boxes with box parameters `τ`, whose last exit point is read in box `k`
from `(h p (τ k) v, v)`, where `v` is a free coordinate of the parameter and `p` a member that
depends continuously on the rest of it. Let `Γ'` be entrance discs of box `k + 1`, together with a
map `ν` that reads off a point of a disc the unstable coordinate in box `k` of the exit that the
transition carries to it, as
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`
gives them. Let `F₁` be pieces of box `k + 1` along these discs with free exit, read from exit
graphs `h₁`, as `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ` gives
them, with a continuous entrance coordinate `w₁`.

Then replacing the free exit coordinate of the chains of `P` by the coordinate given by `ν` at the
entrance point of the new piece gives a continuous change of variables `σ`, and the chains of `P`
at `σ`, followed by the pieces `F₁`, form a continuous family `P'` of chains through the first
`k + 2` boxes, whose last exit point is read in box `k + 1` from the exit graphs `h₁` in the same
way. So the step can be repeated.

`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ` produces these data at
the new box: the discs `Γ'` and the map `ν` from the transition between the two boxes, and the
pieces `F₁` with their exit graphs from the gluing in the new box, over a compact set of
members. Its conclusion gives the exit graphs `h₁` the properties that it asks of `h`, so that
it can be applied again at the next box.

The proof of the first step is
`SymplecticGeometry.BoxChainData.continuousOn_snoc_and_mem_paramChains`: the entrance condition
of the new piece comes from the exit graph of the old chain and the transition clause of `ν`.

The change of variables `σ`, which reparametrizes the old chains by the entrance point of the
new piece and depends on the box parameter of the new box, follows the corner charts of Tau
Ceti's two-box model, `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`), here with continuity in place of
smoothness and with exit graphs in place of the exit disc.

## Main results

* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits`: the
  chains of `P` at `σ` followed by the pieces `F₁` form a continuous family of chains through
  one more box, with exit graphs at the new box.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ`: the same, with the
  discs, the map `ν` and the new pieces built from the exit graphs of the last box; the family
  through one more box is injective whenever `P` is, and it reaches every chain that continues
  a chain of `P` whose exit coordinate is near the broken trajectory.
* `SymplecticGeometry.BoxChainData.injOn_succ_of_injOn`: if `P` is injective, so is the family
  through one more box, since the entrance and exit points of its last piece, read in the chart
  of the new box, give back the slice and the exit coordinate.
* `SymplecticGeometry.BoxChainData.exists_eq_of_mem_paramChains_succ`: every chain through one
  more box that continues `P` at an exit coordinate `ν τ p s u` is a member of the family: its
  last piece is determined by its exit point (`BoxChainData.eq_of_mem_boxPieces_of_snd_eq`), which
  lies on an exit graph of the new box.
* `SymplecticGeometry.BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ`: if the
  box parameters of `P` vanish exactly at the boxes where its pieces are broken, the same holds
  for the family through one more box, provided the entrance discs of the new box miss the
  critical point.
* `SymplecticGeometry.BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs`:
  the same for the family of
  `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ`, from its discs.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set Topology TauCeti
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

/-- **Chains with exit graphs, one box further.** Fix `a' ≤ a` with `[0, a'] ⊆ I`.

*Old chains.* Let `P` be continuous on `[0, a] ^ (k + 1) × (S × closedBall 0 (r k))`, with
`P (τ, (y, v))` a chain through the first `k + 1` boxes along `Γ` with box parameters `τ` in `I`
(`BoxChainData.paramChains`), whose last exit point is read in box `k` from
`(h (m (τ, y)) (τ k) v, v)`, where the member map `m` is continuous with values in `A`.

*Discs at the new box.* Let `Γ' τ p s` be entrance discs of box `k + 1` and `ν` be continuous on
`([0, τ₀] × A) × (closedBall 0 δ₁ × closedBall 0 δ₂)`, with values in `closedBall 0 (r k)`, such
that the transition `negGradientFlow g hf (T (k + 1))` carries the exit read from
`(h p τ (ν τ p s u), ν τ p s u)` to the point read from `(Γ' τ p s u, u)`.

*New pieces.* Let `F₁` and `w₁` be continuous on `[0, e] × A₁ × closedBall 0 (r (k + 1))`, where
`A₁ = [0, τ₁] × A × closedBall 0 δ₁'`, with `F₁ (t, q, v)` a piece of box `k + 1` with parameter
`t` along the disc `Γ' q.1 q.2.1 q.2.2` with free exit, whose exit point is read from
`(h₁ q t v, v)` and whose entrance point is read from the point of the disc over
`w₁ (t, q, v) ∈ closedBall 0 δ₂`. Over `A₁`, the discs take the closed ball of radius `δ₂` into
the closed ball of radius `r (k + 1)`.

*Tie.* The entrance discs `Γ (k + 1)` of the chains that occur are the discs `Γ'`.

Then, if `a'` is at most `τ₀`, `τ₁` and `e`, and `δ₁' ≤ δ₁`, there are maps `σ` and `P'` on
`[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))` such that
`σ (τ', ((y, s), v'))` is `y` together with the coordinate `ν` at the entrance point of the new
piece, `σ` is continuous with values in `S × closedBall 0 (r k)`, `P' (τ', x')` is the chain
`P (Fin.init τ', σ (τ', x'))` followed by the new piece, and `P'` has the properties of `P` one box
further: it is continuous with values in the chains through the first `k + 2` boxes with box
parameters `τ'`, for the member map `(τ', (y, s)) ↦ (τ' k, m (Fin.init τ', y), s)`, continuous
with values in `A₁`, and with last exit points read from the exit graphs `h₁`. Moreover, the
entrance point of the new piece of `P' (τ', ((y, s), v'))` is read from `(Γ' (τ' k) p s u, u)`,
where `p = m (Fin.init τ', y)` and `u` is a point of the closed ball of radius `δ₂` such that
`σ (τ', ((y, s), v'))` is `(y, ν (τ' k) p s u)`, and `Γ' (τ' k) p s u` lies in the closed ball of
radius `r (k + 1)`. -/
theorem exists_continuousOn_mem_paramChains_succ_of_exits {Y X W : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [SeminormedAddCommGroup W] {I : Set ℝ} {k : ℕ} {a a' τ₀ τ₁ e δ₁ δ₁' δ₂ : ℝ}
    (ha : a' ≤ a) (hI : Icc 0 a' ⊆ I) (hτ₀ : a' ≤ τ₀) (hτ₁ : a' ≤ τ₁) (he : a' ≤ e)
    (hδ₁ : δ₁' ≤ δ₁) {S : Set Y} {A : Set X}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hPc : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))))
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        P (τ, y, v) ∈ D.paramChains Γ I (k + 1) ∧ (P (τ, y, v)).2.1 = τ)
    {m : (Fin (k + 1) → ℝ) × Y → X} (hmc : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S))
    (hm : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A)
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v))
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hνc : ContinuousOn (fun x : (ℝ × X) × W × (D.B (k + 1)).unstable ↦
        ν x.1.1 x.1.2 x.2.1 x.2.2) ((Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂))
    (hν : ∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : W) δ₁,
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        ν τ p s u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
          negGradientFlow g hf (D.T (k + 1)) ((D.B k).read (h p τ (ν τ p s u), ν τ p s u)) =
            (D.B (k + 1)).read (Γ' τ p s u, u))
    {F₁ : ℝ × (ℝ × X × W) × (D.B (k + 1)).unstable → M × M}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {w₁ : ℝ × (ℝ × X × W) × (D.B (k + 1)).unstable → (D.B (k + 1)).unstable}
    (hF₁c : ContinuousOn F₁
      (Icc 0 e ×ˢ (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1))))
    (hw₁c : ContinuousOn w₁
      (Icc 0 e ×ˢ (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1))))
    (hF₁ : ∀ t ∈ Icc 0 e, ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      ∀ v ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        F₁ (t, q, v) ∈ D.boxPieces (k + 1) (Γ' q.1 q.2.1 q.2.2) univ t ∧
          (F₁ (t, q, v)).1 =
            (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 (w₁ (t, q, v)), w₁ (t, q, v)) ∧
          w₁ (t, q, v) ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂ ∧
          (F₁ (t, q, v)).2 = (D.B (k + 1)).read (h₁ q t v, v))
    (hΓr : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 δ₂) (closedBall 0 (D.r (k + 1))))
    (hΓ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂, ∀ t ∈ Icc 0 a',
        Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s) :
    ∃ (σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable)
      (P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
        M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)),
      (∀ τ' y s v', σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s
        (w₁ (τ' (Fin.last (k + 1)), (τ' (Fin.last k).castSucc, m (Fin.init τ', y), s), v')))) ∧
      ContinuousOn σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
      MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) (S ×ˢ closedBall 0 (D.r k)) ∧
      (∀ τ' y s v', P' (τ', (y, s), v') =
        ((P (Fin.init τ', σ (τ', (y, s), v'))).1, τ',
          Fin.snoc (P (Fin.init τ', σ (τ', (y, s), v'))).2.2
            (F₁ (τ' (Fin.last (k + 1)), (τ' (Fin.last k).castSucc, m (Fin.init τ', y), s), v')))) ∧
      ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ') ∧
      ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
          (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) ∧
      MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
          (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
        (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
            (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
              v')) ∧
      ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
          σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
          Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u ∈ closedBall 0 (D.r (k + 1)) ∧
          ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 =
            (D.B (k + 1)).read (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u) := by
  set cube' := univ.pi fun _ : Fin (k + 2) ↦ Icc 0 a'
  set S' := (S ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))
  -- The cube `[0, a'] ^ (k + 2)` projects into the cube `[0, a] ^ (k + 1)` and into `[0, a']`.
  have hinit : MapsTo Fin.init cube' (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi fun _ ↦ Icc_subset_Icc_right ha
  have hcoord : ∀ τ' ∈ cube', ∀ i, τ' i ∈ Icc 0 a' := fun τ' hτ' i ↦ hτ' i (mem_univ _)
  -- The member map of the new box and its continuity.
  set m' : (Fin (k + 2) → ℝ) × Y × W → ℝ × X × W :=
    fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2)
  have hm'c : ContinuousOn m' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) :=
    ((continuous_apply _).comp continuous_fst).continuousOn.prodMk
      ((hmc.comp (continuous_fst.finInit.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q (hq : q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) ↦
          ⟨hinit hq.1, hq.2.1⟩).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hm'm : MapsTo m' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
      (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') := fun q hq ↦
    ⟨Icc_subset_Icc_right hτ₁ (hcoord q.1 hq.1 _), hm ⟨hinit hq.1, hq.2.1⟩, hq.2.2⟩
  -- The argument of the new piece.
  set z : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
      ℝ × (ℝ × X × W) × (D.B (k + 1)).unstable :=
    fun q ↦ (q.1 (Fin.last (k + 1)), m' (q.1, q.2.1), q.2.2)
  have hzc : ContinuousOn z (cube' ×ˢ S') :=
    ((continuous_apply _).comp continuous_fst).continuousOn.prodMk
      ((hm'c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q (hq : q ∈ cube' ×ˢ S') ↦ ⟨hq.1, hq.2.1⟩).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hzm : ∀ q ∈ cube' ×ˢ S',
      z q ∈ Icc 0 e ×ˢ (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)) :=
    fun q hq ↦ ⟨Icc_subset_Icc_right he (hcoord q.1 hq.1 _), hm'm ⟨hq.1, hq.2.1⟩, hq.2.2⟩
  -- The change of variables `σ`.
  set σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable :=
    fun q ↦ (q.2.1.1, ν (q.1 (Fin.last k).castSucc) (m (Fin.init q.1, q.2.1.1)) q.2.1.2 (w₁ (z q)))
  have hνarg : ∀ q ∈ cube' ×ˢ S', ((q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1.1)),
      q.2.1.2, w₁ (z q)) ∈ (Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂ :=
    fun q hq ↦ ⟨⟨Icc_subset_Icc_right hτ₀ (hcoord q.1 hq.1 _), hm ⟨hinit hq.1, hq.2.1.1⟩⟩,
      closedBall_subset_closedBall hδ₁ hq.2.1.2,
      (hF₁ _ (hzm q hq).1 _ (hzm q hq).2.1 _ hq.2.2).2.2.1⟩
  have hσc : ContinuousOn σ (cube' ×ˢ S') :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
      (hνc.comp ((((continuous_apply _).comp continuous_fst).continuousOn.prodMk
        (hmc.comp (continuous_fst.finInit.prodMk
          (continuous_fst.comp (continuous_fst.comp continuous_snd))).continuousOn
          fun q (hq : q ∈ cube' ×ˢ S') ↦ ⟨hinit hq.1, hq.2.1.1⟩)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
          (hw₁c.comp hzc hzm))) hνarg)
  have hσm : MapsTo σ (cube' ×ˢ S') (S ×ˢ closedBall 0 (D.r k)) := fun q hq ↦
    ⟨hq.2.1.1, (hν _ (hνarg q hq).1.1 _ (hνarg q hq).1.2 _ (hνarg q hq).2.1 _
      (hνarg q hq).2.2).1⟩
  -- The bookkeeping step gives the continuity and the membership.
  have key := D.continuousOn_snoc_and_mem_paramChains (Γ := Γ) ha hI hPc
    (fun τ hτ x hx ↦ hP τ hτ x.1 hx.1 x.2 hx.2) hσc hσm (hF₁c.comp hzc hzm) ?hF
  case hF =>
    -- The new piece lies along the disc `Γ'`, which is `Γ (k + 1)` there, and enters the new box
    -- at the image under the transition of the exit of the old chain, read from its exit graph.
    rintro τ' hτ' ⟨⟨y, s⟩, v'⟩ ⟨⟨hy, hs⟩, hv'⟩
    have hq : (τ', (y, s), v') ∈ cube' ×ˢ S' := ⟨hτ', ⟨hy, hs⟩, hv'⟩
    obtain ⟨hpiece, hentr, -, -⟩ := hF₁ _ (hzm _ hq).1 _ (hzm _ hq).2.1 _ (hzm _ hq).2.2
    simp only [Prod.mk.eta] at hpiece hentr
    obtain ⟨⟨hτ₀', hA⟩, hs₁, hw⟩ := hνarg _ hq
    set u := w₁ (z (τ', (y, s), v'))
    have hσq : σ (τ', (y, s), v') = (y, ν (Fin.init τ' (Fin.last k)) (m (Fin.init τ', y)) s u) :=
      rfl
    set p := m (Fin.init τ', y)
    set t := Fin.init τ' (Fin.last k)
    have hinit' : Fin.init τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a') :=
      mapsTo_finInit_univ_pi (fun _ ↦ subset_rfl) hτ'
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, hσq, hΓ _ hinit' y hy s hs u hw _ (hcoord τ' hτ' _)]
      exact hpiece
    · rw [Function.comp_apply, hentr, hσq, chainEnd_succ,
        hPh _ (hinit hτ') y hy _ (hν t hτ₀' p hA s hs₁ u hw).1]
      exact (hν t hτ₀' p hA s hs₁ u hw).2.symm
  obtain ⟨hc, hmem⟩ := key
  refine ⟨σ, _, fun _ _ _ _ ↦ rfl, hσc, hσm, fun _ _ _ _ ↦ rfl, hc,
    fun τ' hτ' x hx v' hv' ↦ ⟨hmem τ' hτ' (x, v') ⟨hx, hv'⟩, rfl⟩, hm'c, hm'm,
    fun τ' hτ' x hx v' hv' ↦ ?_, fun τ' hτ' y hy s hs v' hv' ↦ ?_⟩
  · simp only [Fin.snoc_last]
    exact (hF₁ _ (hzm (τ', x, v') ⟨hτ', hx, hv'⟩).1 _ (hzm (τ', x, v') ⟨hτ', hx, hv'⟩).2.1 _
      hv').2.2.2
  · have hz := hzm (τ', (y, s), v') ⟨hτ', ⟨hy, hs⟩, hv'⟩
    obtain ⟨-, hentr, hu, -⟩ := hF₁ _ hz.1 _ hz.2.1 _ hv'
    exact ⟨_, hu, rfl, hΓr _ hz.2.1 hu, by simp only [Fin.snoc_last]; exact hentr⟩

/-- **The chains through one more box are injective.** Let `P` be injective on
`[0, a] ^ (k + 1) × (S × closedBall 0 (r k))`, with box parameters `τ` at `(τ, y, v)`, and let
`σ` map `[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))` into
`S × closedBall 0 (r k)`, for some `a' ≤ a`. Let `P' (τ', x')` have box parameters `τ'`, and the
first point and the first `k + 1` pieces of the chain `P (Fin.init τ', σ (τ', x'))`. Its last
piece, in box `k + 1`, has the following properties at `x' = ((y, s), v')`:

* `σ` keeps `y`, and the entrance point of the last piece is read from `(w, u)` for some `u` and
  `w` in the closed balls of radius `r (k + 1)`, where a map `pr` sends `w` to `s`;
* the exit point of the last piece is read from `(w, v')` for some `w` in the closed ball of
  radius `r (k + 1)`.

If the chart of box `k + 1` reads the closed balls of radius `r (k + 1)` within its target, then
`P'` is injective on `[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))`.

Two equal values of `P'` have the same box parameters `τ'`, and the old chains at their values of
`σ` agree, so these values agree and give the same `y`. The chart reads the box injectively
(`NegGradientBoxChart.injOn_read`), so the entrance points give the same `u` and the same `w`,
which `pr` sends to the same `s`, and the exit points give the same `v'`. -/
theorem injOn_succ_of_injOn {Y W : Type*} {k : ℕ} {a a' δ₁' : ℝ} [SeminormedAddCommGroup W]
    (ha : a' ≤ a) {S : Set Y}
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hinj : InjOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))))
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    (hσm : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) (S ×ˢ closedBall 0 (D.r k)))
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
      M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    {pr : (D.B (k + 1)).stable → W}
    (hentr : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ w ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        (σ (τ', (y, s), v')).1 = y ∧ pr w = s ∧
          ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 = (D.B (k + 1)).read (w, u))
    (hexit : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ w ∈ closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)),
        ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read (w, v')) :
    InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) := by
  have hrd := (D.B (k + 1)).injOn_read hread'
  have hcube : MapsTo Fin.init (univ.pi fun _ : Fin (k + 2) ↦ Icc 0 a')
      (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi fun _ ↦ Icc_subset_Icc_right ha
  rintro ⟨τ', ⟨y, s⟩, v'⟩ ⟨hτ', ⟨hy, hs⟩, hv'⟩ ⟨τ'', ⟨y', s'⟩, v''⟩ ⟨hτ'', ⟨hy', hs'⟩, hv''⟩ heq
  -- The box parameters agree.
  obtain rfl : τ' = τ'' := by rw [← (hP' τ' _).2.1, ← (hP' τ'' _).2.1, heq]
  -- The old chains at the values of `σ` agree, so these values agree.
  have hPτ : ∀ x ∈ (S ×ˢ closedBall (0 : W) δ₁') ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      (P (Fin.init τ', σ (τ', x))).2.1 = Fin.init τ' := fun x hx ↦ by
    simpa only [Prod.mk.eta] using
      hP _ (hcube hτ') _ (hσm (x := (τ', x)) ⟨hτ', hx⟩).1 _ (hσm (x := (τ', x)) ⟨hτ', hx⟩).2
  have hσeq := hinj (x₁ := (Fin.init τ', σ (τ', (y, s), v')))
    (x₂ := (Fin.init τ', σ (τ', (y', s'), v'')))
    ⟨hcube hτ', hσm (x := (τ', (y, s), v')) ⟨hτ', ⟨hy, hs⟩, hv'⟩⟩
    ⟨hcube hτ', hσm (x := (τ', (y', s'), v'')) ⟨hτ', ⟨hy', hs'⟩, hv''⟩⟩
    (Prod.ext (by rw [← (hP' τ' ((y, s), v')).1, ← (hP' τ' ((y', s'), v'')).1, heq])
      (Prod.ext (by rw [hPτ _ ⟨⟨hy, hs⟩, hv'⟩, hPτ _ ⟨⟨hy', hs'⟩, hv''⟩])
        (by rw [← (hP' τ' ((y, s), v')).2.2, ← (hP' τ' ((y', s'), v'')).2.2, heq])))
  obtain ⟨u₁, hu₁, w₁, hw₁, hσy₁, hπ₁, he₁⟩ := hentr τ' hτ' y hy s hs v' hv'
  obtain ⟨u₂, hu₂, w₂, hw₂, hσy₂, hπ₂, he₂⟩ := hentr τ' hτ' y' hy' s' hs' v'' hv''
  obtain rfl : y = y' :=
    hσy₁.symm.trans ((congrArg Prod.fst (Prod.mk.inj hσeq).2).trans hσy₂)
  -- The entrance points of the last pieces agree, hence the disc points and the slices.
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hrd ⟨hw₁, hu₁⟩ ⟨hw₂, hu₂⟩ (by rw [← he₁, ← he₂, heq]))
  obtain rfl : s = s' := hπ₁.symm.trans hπ₂
  -- The exit points of the last pieces agree, hence the exit coordinates.
  obtain ⟨w₃, hh₁, hx₁⟩ := hexit τ' hτ' (y, s) ⟨hy, hs⟩ v' hv'
  obtain ⟨w₄, hh₂, hx₂⟩ := hexit τ' hτ' (y, s) ⟨hy, hs⟩ v'' hv''
  obtain ⟨-, rfl⟩ := Prod.mk.inj (hrd ⟨hh₁, hv'⟩ ⟨hh₂, hv''⟩ (by rw [← hx₁, ← hx₂, heq]))
  rfl

/-- **The chains through one more box reach every chain that continues an old one.** Let each
`Φ j` read the flow in its box (`BoxChainData.ReadsFlow`), let the chart of box `k + 1` read its
whole box, and let `a' ≤ a`, `a' ≤ e ^ (-T₁)` with `T₁ ≥ 0`, and `R ≤ r (k + 1)`.

Let `P`, `m`, `h` be as in `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits`: the
last exit point of `P (τ, y, v)` is read from `(h (m (τ, y)) (τ k) v, v)`. Let `A₁` be a set of
members `(τ, p, s)` that contains `(τ' k, m (Fin.init τ', y), s)` for `τ' ∈ [0, a'] ^ (k + 2)`,
`y ∈ S` and `‖s‖ ≤ δ₁'`. Let `ν` and the discs `Γ' τ p s`, for `(τ, p, s) ∈ A₁`, be such that
`Γ' τ p s` maps the closed ball of radius `R` into the box, and the transition carries the exit
read from `(h p τ (ν τ p s u), ν τ p s u)` to the point read from `(Γ' τ p s u, u)` for
`‖u‖ ≤ R`. Let `h₁` be exit graphs of box `k + 1` along the discs `Γ'` over `A₁`
(`SymplecticGeometry.IsBoxExitGraphs`), and let the discs `Γ (k + 1)` of the chains
`P (τ, y, ν (τ k) (m (τ, y)) s u)` be the discs `Γ' (τ k) (m (τ, y)) s`.

Let `P' (τ', x')` be chains through the first `k + 2` boxes along `Γ` with box parameters `τ'`,
with the first point and the first `k + 1` pieces of `P (Fin.init τ', σ (τ', x'))`, whose last
piece at `x' = ((y, s), v')` exits at the point read from `(h₁ (τ' k, p, s) (τ' (k + 1)) v', v')`
and enters at the point read from `(Γ' (τ' k) p s u, u)` for some `‖u‖ ≤ R` with
`σ (τ', x') = (y, ν (τ' k) p s u)` and `Γ' (τ' k) p s u` in the box, where
`p = m (Fin.init τ', y)`.

Then every chain `x` through the first `k + 2` boxes along `Γ` with box parameters `τ'` whose first
point and first `k + 1` pieces are those of `P (Fin.init τ', y, ν (τ' k) p s u)`, for `y ∈ S`,
`‖s‖ ≤ δ₁'` and `‖u‖ ≤ R`, is `P' (τ', ((y, s), v'))` for some `‖v'‖ ≤ r (k + 1)`.

The last piece of `x` runs along the disc `Γ' (τ' k) p s`, so its exit point lies on the graph of
`h₁` over some `v'`. The last pieces of `x` and of `P' (τ', ((y, s), v'))` then have the same
disc, parameter and exit point, so they are equal
(`BoxChainData.eq_of_mem_boxPieces_of_snd_eq`). Their entrance points, read in the chart of box
`k + 1`, give the same `u`, so `σ (τ', ((y, s), v'))` is `(y, ν (τ' k) p s u)` and the first
`k + 1` pieces agree too. -/
theorem exists_eq_of_mem_paramChains_succ (hΦ : D.ReadsFlow) {X Y W : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup W] {I : Set ℝ} {k : ℕ} {a a' δ₁' R T₁ : ℝ}
    (ha : a' ≤ a) (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hR : R ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v))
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
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (hh₁ : IsBoxExitGraphs (D.Φ (k + 1)) (D.r (k + 1)) (D.ρ₀ (k + 1)) T₁
      (fun q ↦ Γ' q.1 q.2.1 q.2.2) A₁ h₁)
    (hΓ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R, ∀ t ∈ Icc 0 a',
        Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
      M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)}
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
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) R, ∀ x ∈ D.paramChains Γ I (k + 2),
        x.2.1 = τ' →
        P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) =
          (x.1, Fin.init τ', Fin.init x.2.2) →
        ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          x = P' (τ', (y, s), v') := by
  rintro τ' hτ' y hy s hs u hu ⟨x₀, τ'', ps⟩ hx (rfl : τ'' = τ') hxP
  have hinit : Fin.init τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a') :=
    mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ subset_rfl) hτ'
  have hinita : Fin.init τ'' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ Icc_subset_Icc_right ha) hτ'
  have hτk : Fin.init τ'' (Fin.last k) = τ'' (Fin.last k).castSucc := by rw [Fin.init_def]
  have ht : τ'' (Fin.last (k + 1)) ∈ Icc 0 (Real.exp (-T₁)) :=
    ⟨(hτ' _ (mem_univ _)).1, (hτ' _ (mem_univ _)).2.trans he⟩
  have ht1 : τ'' (Fin.last (k + 1)) ≤ 1 :=
    ht.2.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hT₁))
  have hq : (τ'' (Fin.last k).castSucc, m (Fin.init τ'', y), s) ∈ A₁ :=
    hm (x := (τ'', y, s)) ⟨hτ', hy, hs⟩
  have hν' := hν _ hq u hu
  have hps : Fin.init ps = (P (Fin.init τ'', y,
      ν (τ'' (Fin.last k).castSucc) (m (Fin.init τ'', y)) s u)).2.2 := by rw [hxP]
  obtain ⟨-, -, hlast, hentr⟩ := D.mem_pieceChains_succ.1 hx
  dsimp only at hlast hentr
  -- The last piece of `x` runs along the disc `Γ' (τ' k) p s`.
  have hdisc := hΓ _ hinit y hy s hs u hu (τ'' (Fin.last (k + 1))) (hτ' _ (mem_univ _))
  rw [hτk, hxP] at hdisc
  rw [hdisc] at hlast
  -- Its exit point lies on the graph of `h₁` over some `v'`.
  obtain ⟨v', hv', hexit⟩ : ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      (ps (Fin.last (k + 1))).2 = (D.B (k + 1)).read
        (h₁ (τ'' (Fin.last k).castSucc, m (Fin.init τ'', y), s) (τ'' (Fin.last (k + 1))) v',
          v') := by
    rcases ht.1.eq_or_lt with ht0 | ht0
    · rw [D.boxPieces_of_nonpos ht0.ge] at hlast
      obtain ⟨y', hy', -, hpsl⟩ := hlast
      refine ⟨y', hy', ?_⟩
      rw [hpsl, ← ht0, hh₁.apply_zero hq hy']
    · rw [D.boxPieces_of_pos ht0] at hlast
      obtain ⟨w, hw, hseg, -, hpsl⟩ := D.mem_segmentPieces.1 hlast
      have hmem : D.Φ (k + 1) (-Real.log (τ'' (Fin.last (k + 1))))
          (Γ' (τ'' (Fin.last k).castSucc) (m (Fin.init τ'', y)) s w, w) ∈
          boxExits (D.Φ (k + 1)) (D.r (k + 1)) (D.ρ₀ (k + 1)) (-Real.log (τ'' (Fin.last (k + 1))))
            ((fun q : ℝ × X × W ↦ Γ' q.1 q.2.1 q.2.2)
              (τ'' (Fin.last k).castSucc, m (Fin.init τ'', y), s)) :=
        mem_boxExits.2 ⟨w, hw, hseg, rfl⟩
      rw [← hh₁.image_eq _ ⟨ht0, ht.2⟩ _ hq] at hmem
      obtain ⟨v', hv', hv'eq⟩ := hmem
      exact ⟨v', hv', by rw [hpsl, ← hv'eq]⟩
  -- The last piece of `P' (τ', ((y, s), v'))` runs along the same disc.
  obtain ⟨u', hu', hσ, hΓu', hentr'⟩ := hP'e τ'' hτ' y hy s hs v' hv'
  obtain ⟨-, -, hlast', -⟩ := D.mem_pieceChains_succ.1 (hP'mem τ'' hτ' (y, s) ⟨hy, hs⟩ v' hv').1
  have hdisc' := hΓ _ hinit y hy s hs u' hu' (τ'' (Fin.last (k + 1))) (hτ' _ (mem_univ _))
  rw [hτk] at hdisc'
  rw [(hP' τ'' _).2.1, (hP' τ'' _).1, (hP' τ'' _).2.2, hσ, hdisc'] at hlast'
  -- The two last pieces have the same exit point, so they are equal.
  have hpiece : ps (Fin.last (k + 1)) = (P' (τ'', (y, s), v')).2.2 (Fin.last (k + 1)) :=
    D.eq_of_mem_boxPieces_of_snd_eq hΦ ht1 hlast hlast'
      (by rw [hexit, hP'h τ'' hτ' (y, s) ⟨hy, hs⟩ v' hv'])
  -- Their entrance points give the same disc coordinate `u`.
  have hentrx : (ps (Fin.last (k + 1))).1 = (D.B (k + 1)).read
      (Γ' (τ'' (Fin.last k).castSucc) (m (Fin.init τ'', y)) s u, u) := by
    rw [hentr, chainEnd_succ, hps, hPh _ hinita y hy _ hν'.1, hτk]
    exact hν'.2
  rw [hpiece, hentr'] at hentrx
  obtain ⟨-, rfl⟩ := Prod.mk.inj ((D.B (k + 1)).injOn_read hread'
    ⟨hΓu', closedBall_subset_closedBall hR hu'⟩
    ⟨hΓr _ hq hu, closedBall_subset_closedBall hR hu⟩ hentrx)
  -- So `σ` gives back the old chain, and the first `k + 1` pieces agree too.
  obtain ⟨h1, h2, h3⟩ := hP' τ'' ((y, s), v')
  rw [hσ, hxP] at h1 h3
  refine ⟨v', hv', Prod.ext h1.symm (Prod.ext h2.symm ?_)⟩
  rw [← Fin.snoc_init_self (P' (τ'', (y, s), v')).2.2, h3, ← hpiece]
  exact (Fin.snoc_init_self ps).symm

/-- **The faces of the chains through one more box.** Let `P` be defined on
`[0, a] ^ (k + 1) × (S × closedBall 0 (r k))` such that, at each box `j ≤ k`, the box parameter
`τ j` vanishes exactly when the piece of box `j` of `P (τ, y, v)` is broken at `c (j + 1)`: its
entrance point lies in the stable set and its exit point in the unstable set of `c (j + 1)`. Let
`σ` map `[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))` into
`S × closedBall 0 (r k)`, for some `a' ≤ min a 1`, and let `P' (τ', x')` be a chain through the
first `k + 2` boxes with box parameters `τ'` (`BoxChainData.paramChains`) whose first `k + 1`
pieces are those of `P (Fin.init τ', σ (τ', x'))`.

At box `k + 1`, suppose that the points that the box reads in its box of radius `r (k + 1)` on
the stable factor lie in the stable set of `c (k + 2)` and those on the unstable factor in its
unstable set, that the box reads this box injectively, and that for each `P' (τ', x')` the
entrance disc that `Γ (k + 1)` gives for its chain through the first `k + 1` boxes maps the
closed ball of radius `0 ≤ ρ₀ (k + 1) ≤ r (k + 1)` into the box of radius `r (k + 1)` and misses
the critical point at `0`. Then `P'` has the same property at each box `j ≤ k + 1`.

At the boxes `j ≤ k` this is the property of `P`. At box `k + 1` it is
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ (hΦ : D.ReadsFlow) {Y W : Type*}
    {k : ℕ} {a a' δ₁' : ℝ} [SeminormedAddCommGroup W] {I : Set ℝ} (ha : a' ≤ a) (ha₁ : a' ≤ 1)
    {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ∀ j : Fin (k + 1),
        τ j = 0 ↔ ((P (τ, y, v)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
          ((P (τ, y, v)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    (hσm : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) (S ×ˢ closedBall 0 (D.r k)))
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
      M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)}
    (hP' : ∀ τ' x, Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ')
    (hS : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hU : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    (hread : InjOn (D.B (k + 1)).read
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))))
    (hρ₀ : 0 ≤ D.ρ₀ (k + 1)) (hρ₀r : D.ρ₀ (k + 1) ≤ D.r (k + 1))
    (hΓ : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        MapsTo (Γ (k + 1) (P' (τ', x, v')).1 (Fin.init τ') (Fin.init (P' (τ', x, v')).2.2)
          (τ' (Fin.last (k + 1)))) (closedBall 0 (D.ρ₀ (k + 1))) (closedBall 0 (D.r (k + 1))) ∧
        Γ (k + 1) (P' (τ', x, v')).1 (Fin.init τ') (Fin.init (P' (τ', x, v')).2.2)
          (τ' (Fin.last (k + 1))) 0 ≠ 0) :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)), ∀ j : Fin (k + 2),
        τ' j = 0 ↔ ((P' (τ', x, v')).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
          ((P' (τ', x, v')).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  intro τ' hτ' x hx v' hv' j
  obtain ⟨hmem, hpar⟩ := hP'mem τ' hτ' x hx v' hv'
  induction j using Fin.lastCases with
  | last =>
    -- The last piece is broken exactly when its parameter vanishes.
    obtain ⟨hΓr, hΓ0⟩ := hΓ τ' hτ' x hx v' hv'
    have hτl := hτ' (Fin.last (k + 1)) (mem_univ _)
    have h := D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last hΦ hmem
      (by rw [hpar]; exact ⟨hτl.1, hτl.2.trans ha₁⟩) hS hU hread hρ₀ hρ₀r
      (by simp only [hpar]; exact hΓr) (by simp only [hpar]; exact hΓ0)
    rw [hpar] at h
    rwa [Fin.val_last]
  | cast i =>
    -- The first `k + 1` pieces are those of the old chain at `σ`.
    have hσ := hσm (x := (τ', x, v')) ⟨hτ', hx, hv'⟩
    have hpiece := congrFun (hP' τ' (x, v')) i
    have hold := hP (Fin.init τ')
      (mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ Icc_subset_Icc_right ha) hτ') _
      hσ.1 _ hσ.2 i
    simp only [Fin.init, Prod.mk.eta] at hpiece hold
    rw [Fin.val_castSucc, hpiece]
    exact hold

/-- **The faces of the chains through one more box, from the discs of the new box.** This is
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ` for the chains `P'` of
`BoxChainData.exists_continuousOn_mem_paramChains_succ`, whose hypothesis on the entrance discs
of box `k + 1` it takes in the form that this theorem gives.

Let `P`, `σ` and `P'` be as there, except that `P' (τ', x')` is now asked to have the same
first point as `P (Fin.init τ', σ (τ', x'))` too. Let `Γ' q`, for `q` in a set `A₁`, map the
closed ball of radius `ρ₀ (k + 1)` into the closed ball of radius `r (k + 1)` with `0` removed.
Suppose that `(τ' k, m (Fin.init τ', y), s)` lies in `A₁`, that `σ (τ', ((y, s), v'))` is
`(y, ν (τ' k) (m (Fin.init τ', y)) s u)` for some `u` in the closed ball of radius `ρ₀ (k + 1)`,
and that the entrance discs `Γ (k + 1)` of the chains `P (τ, y, ν (τ k) (m (τ, y)) s u)` are the
discs `Γ' (τ k) (m (τ, y)) s`, as in `BoxChainData.exists_continuousOn_mem_paramChains_succ`.
Then, at each box `j ≤ k + 1`, the box parameter `τ' j` vanishes exactly when the piece of
box `j` of `P' (τ', x')` is broken at `c (j + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs (hΦ : D.ReadsFlow)
    {X Y W : Type*} {k : ℕ} {a a' δ₁' : ℝ} [SeminormedAddCommGroup W] {I : Set ℝ} (ha : a' ≤ a)
    (ha₁ : a' ≤ 1) {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ∀ j : Fin (k + 1),
        τ j = 0 ↔ ((P (τ, y, v)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
          ((P (τ, y, v)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    (hσm : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) (S ×ˢ closedBall 0 (D.r k)))
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
      M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)}
    (hP' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2)
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ')
    (hS : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hU : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    (hread : InjOn (D.B (k + 1)).read
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))))
    (hρ₀ : 0 ≤ D.ρ₀ (k + 1)) (hρ₀r : D.ρ₀ (k + 1) ≤ D.r (k + 1)) {A₁ : Set (ℝ × X × W)}
    {m : (Fin (k + 1) → ℝ) × Y → X}
    (hm : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      (τ' (Fin.last k).castSucc, m (Fin.init τ', y), s) ∈ A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (hΓ'r : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1)) \ {0}))
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hσ : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
      ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u))
    (hΓ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)), ∀ t ∈ Icc 0 a',
        Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s) :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)), ∀ j : Fin (k + 2),
        τ' j = 0 ↔ ((P' (τ', x, v')).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
          ((P' (τ', x, v')).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) := by
  refine D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ hΦ ha ha₁ hP hσm
    (fun τ' x ↦ (hP' τ' x).2) hP'mem hS hU hread hρ₀ hρ₀r ?_
  rintro τ' hτ' ⟨y, s⟩ ⟨hy, hs⟩ v' hv'
  obtain ⟨u, hu, hσu⟩ := hσ τ' hτ' y hy s hs v' hv'
  -- The disc of the chain at box `k + 1` is `Γ'` by the tie.
  have hdisc : Γ (k + 1) (P' (τ', (y, s), v')).1 (Fin.init τ')
      (Fin.init (P' (τ', (y, s), v')).2.2) (τ' (Fin.last (k + 1))) =
      Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s := by
    rw [(hP' τ' _).1, (hP' τ' _).2, hσu]
    -- `Fin.init τ' (Fin.last k)` is `τ' (Fin.last k).castSucc` by definition.
    exact hΓ (Fin.init τ') (mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ subset_rfl) hτ')
      y hy s hs u hu _ (hτ' _ (mem_univ _))
  have hmaps := hΓ'r _ (hm τ' hτ' y hy s hs)
  rw [hdisc]
  exact ⟨hmaps.mono_right sdiff_subset, (hmaps (mem_closedBall_self hρ₀)).2⟩

/-- A step of the proof of `BoxChainData.exists_continuousOn_mem_paramChains_succ`, once the data
at the new box are given: `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits` for
pieces `F₁` whose exit graphs `h₁` are those of `SymplecticGeometry.IsBoxExitGraphs`, together with
injectivity (`BoxChainData.injOn_succ_of_injOn`), where a map `pr` reads `s` off the points of
the discs `Γ' τ p s`, and with every chain over `P (Fin.init τ', y, v)`, `v ∈ V₀`, reached
(`BoxChainData.exists_eq_of_mem_paramChains_succ`), where `ν τ p` covers `V₀`. -/
private theorem exists_continuousOn_mem_paramChains_succ_aux (hΦ : D.ReadsFlow) {Y X W : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] [SeminormedAddCommGroup W] {I : Set ℝ} {k : ℕ}
    {a a' τ₀ τ₁ δ₁ δ₁' δ₂ T₁ : ℝ} (ha : a' ≤ a) (hI : Icc 0 a' ⊆ I) (hτ₁ : a' ≤ τ₁)
    (hτ₀ : τ₁ ≤ τ₀) (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hδ₁ : δ₁' ≤ δ₁)
    (hδ₂ : δ₂ ≤ D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    {S : Set Y} {A : Set X}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hPc : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))))
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        P (τ, y, v) ∈ D.paramChains Γ I (k + 1) ∧ (P (τ, y, v)).2.1 = τ)
    {m : (Fin (k + 1) → ℝ) × Y → X} (hmc : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S))
    (hm : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A)
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v))
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hνc : ContinuousOn (fun x : (ℝ × X) × W × (D.B (k + 1)).unstable ↦
        ν x.1.1 x.1.2 x.2.1 x.2.2) ((Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂))
    (hν : ∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : W) δ₁,
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        ν τ p s u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
          negGradientFlow g hf (D.T (k + 1)) ((D.B k).read (h p τ (ν τ p s u), ν τ p s u)) =
            (D.B (k + 1)).read (Γ' τ p s u, u))
    {F₁ : ℝ × (ℝ × X × W) × (D.B (k + 1)).unstable → M × M}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {w₁ : ℝ × (ℝ × X × W) × (D.B (k + 1)).unstable → (D.B (k + 1)).unstable}
    (hF₁c : ContinuousOn F₁ (Icc 0 (Real.exp (-T₁)) ×ˢ (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ×ˢ
      closedBall 0 (D.r (k + 1))))
    (hw₁c : ContinuousOn w₁ (Icc 0 (Real.exp (-T₁)) ×ˢ (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ×ˢ
      closedBall 0 (D.r (k + 1))))
    (hF₁ : ∀ t ∈ Icc 0 (Real.exp (-T₁)), ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      ∀ v ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        F₁ (t, q, v) ∈ D.boxPieces (k + 1) (Γ' q.1 q.2.1 q.2.2) univ t ∧
          (F₁ (t, q, v)).1 =
            (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 (w₁ (t, q, v)), w₁ (t, q, v)) ∧
          w₁ (t, q, v) ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂ ∧
          (F₁ (t, q, v)).2 = (D.B (k + 1)).read (h₁ q t v, v))
    (hΓr : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 δ₂) (closedBall 0 (D.r (k + 1))))
    (hh₁ : IsBoxExitGraphs (D.Φ (k + 1)) (D.r (k + 1)) (D.ρ₀ (k + 1)) T₁
      (fun q ↦ Γ' q.1 q.2.1 q.2.2) (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') h₁)
    {pr : (D.B (k + 1)).stable → W} (hpr : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂, pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {V₀ : Set (D.B k).unstable} (hcov : ∀ τ ∈ Icc 0 a', ∀ p ∈ A, ∀ v ∈ V₀,
      ∃ s ∈ closedBall (0 : W) δ₁', ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂, ν τ p s u = v)
    (hΓ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂, ∀ t ∈ Icc 0 a',
        Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s) :
    ∃ (σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable)
      (P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable →
        M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)),
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
          σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
          ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 = (D.B (k + 1)).read
            (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) ∧
      ContinuousOn σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
      MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) (S ×ˢ closedBall 0 (D.r k)) ∧
      (∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
        Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2) ∧
      ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
        ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          P' (τ', x, v') ∈ D.paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ') ∧
      ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
          (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) ∧
      MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
          (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
        (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
            (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
              v')) ∧
      (InjOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))) →
        InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
          ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1))))) ∧
      ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ V₀,
        ∀ x ∈ D.paramChains Γ I (k + 2), x.2.1 = τ' →
        P (Fin.init τ', y, v) = (x.1, Fin.init τ', Fin.init x.2.2) →
        ∃ s ∈ closedBall (0 : W) δ₁', ∃ v' ∈ closedBall 0 (D.r (k + 1)),
          x = P' (τ', (y, s), v') := by
  have hτ₀' := hτ₁.trans hτ₀
  obtain ⟨σ, P', -, hσc, hσm, hP', hP'c, hP'mem, hm'c, hm'm, hP'h, hP'e⟩ :=
    D.exists_continuousOn_mem_paramChains_succ_of_exits (Γ := Γ) ha hI hτ₀' hτ₁ he hδ₁ hPc hP hmc
      hm hPh hνc hν hF₁c hw₁c hF₁ hΓr hΓ
  have hP'' : ∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
      Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2 := fun τ' x ↦ by
    rw [hP']; exact ⟨rfl, rfl, Fin.init_snoc _ _⟩
  refine ⟨σ, P', fun τ' hτ' y hy s hs v' hv' ↦ (hP'e τ' hτ' y hy s hs v' hv').imp
    fun _ ⟨hu, hσ, _, hent⟩ ↦ ⟨hu, hσ, hent⟩, hσc, hσm, hP'', hP'c, hP'mem, hm'c, hm'm, hP'h,
    fun hinj ↦ ?_, fun τ' hτ' y hy v hv x hx hxτ hxP ↦ ?_⟩
  · -- Injectivity: `pr` reads the slice off a disc point, and the exit graphs `h₁` take their
    -- values in the box.
    refine D.injOn_succ_of_injOn ha hread' hinj (fun τ hτ y hy v hv ↦ (hP τ hτ y hy v hv).2) hσm
      hP'' (pr := pr) (fun τ' hτ' y hy s hs v' hv' ↦ ?_) (fun τ' hτ' x hx v' hv' ↦ ?_)
    · obtain ⟨u, hu, hσ, hΓu, hent⟩ := hP'e τ' hτ' y hy s hs v' hv'
      exact ⟨u, closedBall_subset_closedBall hδ₂ hu, _, hΓu, by rw [hσ],
        hpr _ (hm'm (mk_mem_prod hτ' (mk_mem_prod hy hs))) u hu, hent⟩
    · exact ⟨_, hh₁.mapsTo_closedBall hT₁ ⟨(hτ' _ (mem_univ _)).1,
        (hτ' _ (mem_univ _)).2.trans he⟩ (hm'm (mk_mem_prod hτ' hx)) hv', hP'h τ' hτ' x hx v' hv'⟩
  · -- Reachability: `v` is a value of `ν` at some `s` and `u`.
    obtain ⟨s, hs, u, hu, rfl⟩ := hcov (τ' (Fin.last k).castSucc) (hτ' _ (mem_univ _)) _
      (hm (x := (Fin.init τ', y)) ⟨mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a')
        (fun _ ↦ Icc_subset_Icc_right ha) hτ', hy⟩) v hv
    exact ⟨s, hs, D.exists_eq_of_mem_paramChains_succ hΦ ha hT₁ he hδ₂ hread' hPh hm'm
      (fun q hq u hu ↦ hν _ (Icc_subset_Icc_right hτ₀ hq.1) _ hq.2.1 _
        (closedBall_subset_closedBall hδ₁ hq.2.2) u hu) hΓr hh₁ hΓ hP'' hP'mem hP'h hP'e τ' hτ' y
      hy s hs u hu x hx hxτ hxP⟩

/-- **Chains with exit graphs, one box further, from the discs of the transition.** Let the
negative gradient of `f` be Morse–Smale, let `D.c (k + 1)` and `D.c (k + 2)` be critical points,
and let the box charts `D.B k`, `D.B (k + 1)`, the transition time `D.T (k + 1)` and the data `ρ`,
`ρ'`, `z`, `z'`, `Ψ`, `V`, `C` satisfy the hypotheses of
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` for these two
boxes, with `δ = D.r k`, `ρ₀ = D.ρ₀ k` and `Φ = D.Φ k`. Let each `Φ j` read the flow in its box
(`BoxChainData.ReadsFlow`) and the charts of boxes `k` and `k + 1` read their whole boxes.

*Old chains.* Let `γ p`, for `p` in a compact set `A`, be entrance discs of box `k` and `h p τ` be
exit graphs of box `k` along them (`SymplecticGeometry.IsBoxExitGraphs`), as
`BoxChainData.exists_continuousOn_mem_boxPieces_univ` gives them for some `T₀ ≥ 0`: flat near
`τ = 0`, jointly continuous, with graphs the exits of `γ p` for `0 < τ ≤ e ^ (-T₀)`. Let `P`, `m`
be as in
`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits`: a continuous family of chains
through the first `k + 1` boxes whose last exit point is read from `h (m (τ, y)) (τ k) v`.

Then there are `τ₀, δ₁, δ₂ > 0`, a constant `L'` and discs `Γ' τ p s` of box `k + 1`, for `s` in
the closed ball of radius `δ₁` of the slice space `W = V.comap (LinearMap.inl ℝ _ _)`, each lying
in the slice of its `s`, such that at `τ = 0` the discs do not depend on `p ∈ A` and the disc of
`s = 0` passes over `0` through the point `(D.B (k + 1)).stableEquivRange.symm z'` at which the
orbit through `z` enters box `k + 1`, and a continuous map `ν` with values in the closed ball of
radius `D.r k` such that `negGradientFlow g hf (D.T (k + 1))` carries the point read from
`(h p τ (ν τ p s u), ν τ p s u)` to the point read from `(Γ' τ p s u, u)`, with this property.
If `(D.B (k + 1)).stableEquivRange.symm z'` is not `0` and has norm `< D.r (k + 1)`, there are
`τ₁ ∈ (0, τ₀]`, `δ₁' ∈ (0, δ₁]` and `δ₂' ∈ (0, δ₂]` such that, for every entrance radius
`ρ₂ ∈ (0, min δ₂' (D.r (k + 1))]` of box `k + 1`, written `D'` for `D` with `ρ₀ (k + 1) = ρ₂`,
there are `τ₃ ∈ (0, τ₁]` and `ε' > 0` such that, whenever the box estimates of
`BoxChainData.exists_continuousOn_mem_boxPieces_univ` hold at box
`k + 1` for a slope bound `S₁ ≥ L'`, there are `T₁ ≥ 0` and exit graphs `h₁` of box `k + 1` for
the entrance radius `ρ₂` along the discs `Γ'`, over the compact set of members
`A₁ = [0, τ₁] × A × closedBall 0 δ₁'`, with the properties that the step asks of `h` (so that it
can be repeated, with `D'` in place of `D`), the discs `Γ' q`, `q ∈ A₁`, mapping the closed ball
of radius `ρ₂` into the open ball of radius `D.r (k + 1)` with `0` removed, such that for every
`a' ≤ min a (min τ₃ (e ^ (-T₁)))` with `[0, a'] ⊆ I` and every family of discs `Γ` along which
the chains of `P` run and whose disc at box `k + 1` is `Γ'` on the chains that occur, there are
maps `σ` and `P'` as in
`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits`: `σ` keeps `y` and puts in place
of the exit coordinate the value of `ν` at a point `u` of the closed ball of radius `ρ₂`, the new
piece of `P' (τ', ((y, s), v'))` enters box `k + 1` at the point read from `(Γ' (τ' k) p s u, u)`,
`p = m (Fin.init τ', y)`, the first `k + 1` pieces of `P' (τ', x')` are those of
`P (Fin.init τ', σ (τ', x'))`, and `P'` has, with the member map
`(τ', (y, s)) ↦ (τ' k, m (Fin.init τ', y), s)` into `A₁` and the exit graphs `h₁`, the
properties asked of `P` for the chains of `D'`, one box further. Moreover, if `P` is
injective on `[0, a] ^ (k + 1) × (S × closedBall 0 (D.r k))`, then `P'` is injective on
`[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (D.r (k + 1)))`
(`BoxChainData.injOn_succ_of_injOn`). Finally, `P'` reaches every chain near the broken
trajectory that continues a chain of `P`: if a chain `x` of `D'` through the first `k + 2` boxes
with box parameters `τ'` has the first point and the first `k + 1` pieces of
`P (Fin.init τ', y, v)`, with `y ∈ S` and `‖v - z‖ ≤ ε'`, then `x = P' (τ', ((y, s), v'))` for
some `‖s‖ ≤ δ₁'` and `‖v'‖ ≤ D.r (k + 1)`
(`BoxChainData.exists_eq_of_mem_paramChains_succ`, as `ν` takes every value near `z`). The faces
of `P'` then follow from those of `P` by
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs`, as the discs `Γ'`
miss `0`.

The order of the choices lets the caller take the entrance radius `ρ₂`, then `ε'`, the slope bound
`S₁`, the bound `a'` and the disc `Γ (k + 1)` after the discs `Γ'`. The chains of `P` through the
first `k + 1` boxes are the same for `D` and `D'` (`BoxChainData.paramChains_update_ρ₀`).
The discs come from
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`, whose hypothesis
on the exits is `BoxChainData.exists_negGradientFlow_eq_read_of_image_eq_boxExits`, their bounds
over `A₁` from `SymplecticGeometry.exists_lipschitzOnWith_mapsTo_of_isCompact`, and the new
pieces from `BoxChainData.exists_continuousOn_mem_boxPieces_univ`. -/
theorem exists_continuousOn_mem_paramChains_succ (hMS : IsMorseSmaleGradient g f) {k : ℕ}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1)) = 0)
    (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1 + 1)) = 0) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ (D.B k).q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ (D.B (k + 1)).q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      ((D.B (k + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) ↔
        w ∈ range (D.B (k + 1)).P))
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    {z' : E} (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range (D.B (k + 1)).P)
    (hT : negGradientFlow g hf (D.T (k + 1)) ((D.B k).q.symm ((D.B k).unstableEquivKer z)) =
      (D.B (k + 1)).q.symm z')
    {Ψ : LinearMap.range ((D.B k).P : E →ₗ[ℝ] E) × LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E) →
      LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
        LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = (Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl (D.B (k + 1)).isIdempotentElem_P)).symm
        (((D.B (k + 1)).q ∘ negGradientFlow g hf (D.T (k + 1)) ∘ (D.B k).q.symm)
          (Submodule.prodEquivOfIsCompl _ _
            (ContinuousLinearMap.IsIdempotentElem.isCompl (D.B k).isIdempotentElem_P) x)))
    {V : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
      LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E))}
    (hV : V = ((LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E)).map
        (fderiv ℝ ((D.B (k + 1)).q ∘ negGradientFlow g hf (D.T (k + 1)) ∘ (D.B k).q.symm)
          ((D.B k).unstableEquivKer z) : E →ₗ[ℝ] E)).map
        ((Submodule.prodEquivOfIsCompl _ _
          (ContinuousLinearMap.IsIdempotentElem.isCompl (D.B (k + 1)).isIdempotentElem_P)).symm :
          E →ₗ[ℝ] LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
            LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E)))
    {C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E))}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C)
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    (hΦ' : IsBoxSemiflow (D.Φ (k + 1)) (D.r (k + 1)))
    (hΦc' : ContinuousOn
      (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)))))
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCompact A)
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hh : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h)
    {Y : Type*} [TopologicalSpace Y] {I : Set ℝ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → M × (Fin (k + 1) → ℝ) × (Fin (k + 1) → M × M)}
    (hPc : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))))
    {m : (Fin (k + 1) → ℝ) × Y → X} (hmc : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S))
    (hm : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A)
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v)) :
    ∃ τ₀ > (0 : ℝ), ∃ L' : ℝ≥0, ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B (k + 1)).stable,
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B k).unstable,
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        (D.B (k + 1)).stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩ - s ∈ C ∧
          Submodule.projectionOnto _ C hC
            ((D.B (k + 1)).stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩) = s) ∧
      (∀ p ∈ A, ∀ p' ∈ A, Γ' 0 p = Γ' 0 p') ∧
      (∀ p ∈ A, Γ' 0 p 0 0 = (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × (D.B (k + 1)).unstable ↦
          ν x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        ν τ p s u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
          negGradientFlow g hf (D.T (k + 1)) ((D.B k).read (h p τ (ν τ p s u), ν τ p s u)) =
            (D.B (k + 1)).read (Γ' τ p s u, u)) ∧
      ((D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩ ∈ ball 0 (D.r (k + 1)) \ {0} →
      ∃ τ₁ ∈ Ioc 0 τ₀, ∃ δ₁' ∈ Ioc 0 δ₁, ∃ δ₂' ∈ Ioc 0 δ₂, ∀ ρ₂ ∈ Ioc 0 (min δ₂' (D.r (k + 1))),
        ∃ τ₃ ∈ Ioc 0 τ₁, ∃ ε' > (0 : ℝ),
        ∀ {S₁ : ℝ≥0}, L' ≤ S₁ → FlowBoxEstimates (D.Φ (k + 1)) (D.r (k + 1)) S₁ →
        ∀ {κ ε : ℝ≥0} {L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable},
          SlabBoxEstimates (D.Φ (k + 1) 1) (D.r (k + 1)) κ ε L → κ < 1 →
        ∀ {μ : ℝ≥0}, 1 < μ →
          μ + ε * (1 + S₁) ≤
            ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ →
          κ * S₁ + ε ≤ μ * S₁ →
        ∃ T₁ : ℝ, 0 ≤ T₁ ∧
        ∃ h₁ : ℝ × X × V.comap (LinearMap.inl ℝ _ _) → ℝ → (D.B (k + 1)).unstable →
          (D.B (k + 1)).stable,
          IsCompact (Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁') ∧
          IsBoxExitGraphs (D.Φ (k + 1)) (D.r (k + 1)) ρ₂ T₁ (fun q ↦ Γ' q.1 q.2.1 q.2.2)
            (Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁') h₁ ∧
          (∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 (D.r (k + 1)) \ {0})) ∧
          ∀ {a' : ℝ}, a' ≤ a → Icc 0 a' ⊆ I → a' ≤ τ₃ → a' ≤ Real.exp (-T₁) →
          ∀ {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
            (D.B j).stable},
          (∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
            ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
              P (τ, y, v) ∈ D.paramChains Γ I (k + 1) ∧ (P (τ, y, v)).2.1 = τ) →
          (∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
            ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ∀ t ∈ Icc 0 a',
              Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
                  (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
                Γ' (τ (Fin.last k)) (m (τ, y)) s) →
          ∃ (σ : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) ×
              (D.B (k + 1)).unstable → Y × (D.B k).unstable)
            (P' : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) ×
              (D.B (k + 1)).unstable → M × (Fin (k + 2) → ℝ) × (Fin (k + 2) → M × M)),
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
              ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
              ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
                σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
                ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 = (D.B (k + 1)).read
                  (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) ∧
            ContinuousOn σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
            MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1))))
              (S ×ˢ closedBall 0 (D.r k)) ∧
            (∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
              Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2) ∧
            ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1)))) ∧
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'),
              ∀ x ∈ S ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
                P' (τ', x, v') ∈ ({ D with ρ₀ := Function.update D.ρ₀ (k + 1) ρ₂ } :
                    BoxChainData g hf).paramChains Γ I (k + 2) ∧ (P' (τ', x, v')).2.1 = τ') ∧
            ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × V.comap (LinearMap.inl ℝ _ _) ↦
                (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
              ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) ∧
            MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × V.comap (LinearMap.inl ℝ _ _) ↦
                (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
              ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
              (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ∧
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'),
              ∀ x ∈ S ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
                ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
                  (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2)
                    (τ' (Fin.last (k + 1))) v', v')) ∧
            (InjOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))) →
              InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
                ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 (D.r (k + 1))))) ∧
            ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ closedBall z ε',
              ∀ x ∈ ({ D with ρ₀ := Function.update D.ρ₀ (k + 1) ρ₂ } :
                BoxChainData g hf).paramChains Γ I (k + 2), x.2.1 = τ' →
              P (Fin.init τ', y, v) = (x.1, Fin.init τ', Fin.init x.2.2) →
              ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
                ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
                  x = P' (τ', (y, s), v')) := by
  obtain ⟨τ₀, hτ₀, L', -, -, δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hΓL, hΓc, hslice, -, hΓ0, -, -, hΓ00,
      hνc, hν, hcover⟩ :=
    exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow g hMS hf hc hc' (D.B k)
      (D.B (k + 1)) hρq hU hρq' hS' hh.eventuallyFlatOn hh.continuousOn
      (D.exists_negGradientFlow_eq_read_of_image_eq_boxExits hΦ hread hT₀ hh.image_eq) hzδ hzρ hz'
      hPz' hT hΨ hV hC
  refine ⟨τ₀, hτ₀, L', δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hslice, hΓ0, hΓ00, hνc, hν, fun hR ↦ ?_⟩
  -- The discs over the compact set of members are entrance discs of box `k + 1` that miss the
  -- critical point, since the disc of `s = 0` at `τ = 0` passes over `0` through a point `≠ 0`.
  obtain ⟨τ₁, hτ₁, δ₁', hδ₁', δ₂', hδ₂', hball⟩ :=
    exists_lipschitzOnWith_mapsTo_of_isCompact hτ₀ hδ₁ hδ₂ hΓL hΓc hA subset_rfl
      (isOpen_ball.sdiff isClosed_singleton) fun p hp ↦ by rw [hΓ00 p hp]; exact hR
  refine ⟨τ₁, hτ₁, δ₁', hδ₁', δ₂', hδ₂', fun ρ₂ hρ₂ ↦ ?_⟩
  -- The exit coordinate `ν` covers the exits near `z` with `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`.
  obtain ⟨τ₃, hτ₃, ε', hε', hcov⟩ := hcover δ₁' hδ₁'.1 ρ₂ hρ₂.1
  refine ⟨min τ₁ τ₃, ⟨lt_min hτ₁.1 hτ₃.1, min_le_left _ _⟩, ε', hε',
    fun {S₁} hLS hΦs {κ ε L} hΦ₁ hκ {μ} hμ hμS hS ↦ ?_⟩
  -- Box `k + 1` gets the entrance radius `ρ₂`, which the chains through `k + 1` boxes do not see.
  have hD : ({ D with ρ₀ := Function.update D.ρ₀ (k + 1) ρ₂ } : BoxChainData g hf).ρ₀ (k + 1) =
      ρ₂ := Function.update_self _ _ _
  obtain ⟨hγL, hγr, hγc⟩ := hball _ (le_min_iff.1 hρ₂.2).1
  rw [← hD] at hγL hγr hγc
  -- The pieces of box `k + 1` along these discs, with free exit.
  obtain ⟨T₁, hT₁, F₁, h₁, w₁, hF₁c, hw₁c, hF₁, -, -, -, hh₁⟩ :=
    ({ D with ρ₀ := Function.update D.ρ₀ (k + 1) ρ₂ } :
      BoxChainData g hf).exists_continuousOn_mem_boxPieces_univ (j := k + 1) hread' hΦ' hΦc' hΦs
      hΦ₁ hκ hμ hμS hS (hρ₂.1.trans_eq hD.symm) (hD.le.trans (le_min_iff.1 hρ₂.2).2)
      (A := Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') (γ' := fun q ↦ Γ' q.1 q.2.1 q.2.2)
      (fun q hq ↦ (hγL q hq).weaken hLS) (fun q hq ↦ (hγr q hq).mono_right
        (sdiff_subset.trans ball_subset_closedBall))
      hγc
  rw [hD] at hF₁ hh₁
  refine ⟨T₁, hT₁, h₁, isCompact_Icc.prod (hA.prod (isCompact_closedBall _ _)), hh₁,
    (hball _ (le_min_iff.1 hρ₂.2).1).2.1, fun {a'} ha hI hτ₃' he {Γ} hP hΓ ↦ ?_⟩
  have hρδ : closedBall (0 : (D.B (k + 1)).unstable) ρ₂ ⊆ closedBall 0 δ₂ :=
    closedBall_subset_closedBall ((le_min_iff.1 hρ₂.2).1.trans hδ₂'.2)
  -- The step with the data at the new box given; the slice of a disc point is its projection
  -- onto the slice space along `C`.
  exact ({ D with ρ₀ := Function.update D.ρ₀ (k + 1) ρ₂ } :
    BoxChainData g hf).exists_continuousOn_mem_paramChains_succ_aux
    ((readsFlow_def _).2 ((readsFlow_def D).1 hΦ)) ha hI (hτ₃'.trans (min_le_left _ _)) hτ₁.2 hT₁
    he hδ₁'.2 (le_min_iff.1 hρ₂.2).2 hread' hPc (by rwa [paramChains_update_ρ₀ D ρ₂ le_rfl]) hmc
    hm hPh (hνc.mono (prod_mono subset_rfl (prod_mono subset_rfl hρδ)))
    (fun τ hτ p hp s hs u hu ↦ hν τ hτ p hp s hs u (hρδ hu)) hF₁c hw₁c hF₁
    (fun q hq ↦ ((hball _ (le_min_iff.1 hρ₂.2).1).2.1 q hq).mono_right
      (sdiff_subset.trans ball_subset_closedBall)) (by rw [hD]; exact hh₁)
    (pr := fun w ↦ Submodule.projectionOnto _ C hC ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩))
    (fun q hq u hu ↦ (hslice _ (Icc_subset_Icc_right hτ₁.2 hq.1) _ hq.2.1 _
      (closedBall_subset_closedBall hδ₁'.2 hq.2.2) u (hρδ hu)).2)
    (fun τ hτ p hp v hv ↦ (hcov τ ⟨hτ.1, hτ.2.trans (hτ₃'.trans (min_le_right _ _))⟩ p hp v
      hv).imp fun _ ⟨hs, u, hu, h⟩ ↦ ⟨closedBall_subset_closedBall (min_le_right _ _) hs, u,
        closedBall_subset_closedBall (min_le_right _ _) hu, h⟩) hΓ

end BoxChainData

end SymplecticGeometry

end

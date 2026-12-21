/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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

The proof is `SymplecticGeometry.BoxChainData.continuousOn_snoc_and_mem_paramChains`: the
entrance condition of the new piece comes from the exit graph of the old chain and the
transition clause of `ν`.

The change of variables `σ`, which reparametrizes the old chains by the entrance point of the
new piece and depends on the box parameter of the new box, follows the corner charts of Tau
Ceti's two-box model, `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`), here with continuity in place of
smoothness and with exit graphs in place of the exit disc.

## Main results

* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ_of_exits`: the
  chains of `P` at `σ` followed by the pieces `F₁` form a continuous family of chains through
  one more box, with exit graphs at the new box.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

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
`w₁ (t, q, v) ∈ closedBall 0 δ₂`.

*Tie.* The entrance discs `Γ (k + 1)` of the chains that occur are the discs `Γ'`.

Then, if `a'` is at most `τ₀`, `τ₁` and `e`, and `δ₁' ≤ δ₁`, there are maps `σ` and `P'` on
`[0, a'] ^ (k + 2) × ((S × closedBall 0 δ₁') × closedBall 0 (r (k + 1)))` such that
`σ (τ', ((y, s), v'))` is `y` together with the coordinate `ν` at the entrance point of the new
piece, `σ` is continuous with values in `S × closedBall 0 (r k)`, `P' (τ', x')` is the chain
`P (Fin.init τ', σ (τ', x'))` followed by the new piece, and `P'` has the properties of `P` one box
further: it is continuous with values in the chains through the first `k + 2` boxes with box
parameters `τ'`, for the member map `(τ', (y, s)) ↦ (τ' k, m (Fin.init τ', y), s)`, continuous
with values in `A₁`, and with last exit points read from the exit graphs `h₁`. -/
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
          (F₁ (t, q, v)).2 = (D.B (k + 1)).read (h₁ q t v, v) ∧
          w₁ (t, q, v) ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂ ∧
          (F₁ (t, q, v)).1 =
            (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 (w₁ (t, q, v)), w₁ (t, q, v)))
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
      ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
            (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
              v') := by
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
    obtain ⟨hpiece, -, -, hentr⟩ := hF₁ _ (hzm _ hq).1 _ (hzm _ hq).2.1 _ (hzm _ hq).2.2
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
    fun τ' hτ' x hx v' hv' ↦ ?_⟩
  simp only [Fin.snoc_last]
  exact (hF₁ _ (hzm (τ', x, v') ⟨hτ', hx, hv'⟩).1 _ (hzm (τ', x, v') ⟨hτ', hx, hv'⟩).2.1 _
    hv').2.1

end BoxChainData

end SymplecticGeometry

end

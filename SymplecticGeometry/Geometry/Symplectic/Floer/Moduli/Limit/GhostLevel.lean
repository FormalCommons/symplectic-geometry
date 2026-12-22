/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy

/-!
# Ghost levels of a bubble tree

A level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`) is a *ghost* when its map `v` is constant. The soft
rescaling of Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree` normalises each level by the energy
`a > 0` of the maps `uₙ` on its unit disc, not by the area of `v`, so it does not exclude ghost
levels. This file shows that a ghost level of a tree with a positive mass gap `η` has at least two
bubbling points. With the point at infinity, at which it is attached to its parent level (or, at
the root, to the limit of the maps), its sphere then has at least three special points, so it is a
stable component of the limit domain and no ghost level needs to be contracted.

The argument is the identity of
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeEnergy.lean`: when no energy
is lost on the neck below a level of mass `m`, then `m` is the area of `v` plus the masses `m' z`
of the bubbling points `z ∈ Z`. A constant map has zero area, so `m = ∑ z ∈ Z, m' z`. Since
`m > 0` and every `m' z ≤ m - η < m`, the set `Z` has neither zero nor one element.

## Main results

* `Finset.two_le_card_of_eq_sum_of_lt`: a positive element that is the sum over a finite set of
  terms each smaller than it is a sum over at least two elements.

In the namespace `TauCeti.SmoothTwoForm`:

* `floerEnergyDensity_zero_of_forall_eq`: a constant map has zero area density.
* `IsBubbleLevel.two_le_card_of_forall_eq`: a ghost level of positive mass whose bubbling points
  carry masses at most the mass minus `η > 0`, and with no energy lost on the neck below it, has at
  least two bubbling points.
* `IsBubbleTree.exists_two_le_card_of_tendsto`: under the hypotheses of
  `IsBubbleTree.exists_eq_sum_integral_of_tendsto`, for a tree of positive mass with mass gap
  `η > 0`, there are finitely many levels of the data, listed with the place of each in the tree
  and its mass, such that the mass of each is the area of its map plus the masses of its bubbling
  points, and each ghost level among them has at least two bubbling points.

## Proof

The tree statement is an induction on the tree, which follows the proof of
`TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeEnergy.lean`), recording at
each level its mass and the identity of `IsBubbleLevel.eq_integral_add_sum_of_tendsto` in place of
the sum of the areas over the tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold
open Complex (equivRealProdCLM)

/-- If a positive element `m` of an ordered additive monoid is the sum of `f` over a finite set
`Z`, and `f z < m` for every `z ∈ Z`, then `Z` has at least two elements. -/
theorem Finset.two_le_card_of_eq_sum_of_lt {α β : Type*} [AddCommMonoid β] [Preorder β]
    {Z : Finset α} {f : α → β} {m : β} (hm : m = ∑ z ∈ Z, f z) (hpos : 0 < m)
    (hlt : ∀ z ∈ Z, f z < m) : 2 ≤ Z.card := by
  by_contra! hZ
  rcases Nat.lt_succ_iff.1 hZ |>.lt_or_eq with h0 | h1
  · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at hm
    exact hpos.ne' hm
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton] at hm
    exact (hlt z (Finset.mem_singleton_self z)).ne' hm

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- A constant map of the plane has zero area density: its Floer energy density for the zero
perturbation vanishes everywhere. -/
theorem floerEnergyDensity_zero_of_forall_eq (ω : SmoothTwoForm I M) {v : ℝ × ℝ → M}
    (hv : ∀ y y', v y = v y') (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z = 0 := by
  rw [show v = fun _ ↦ v 0 from funext fun y ↦ hv y 0, floerEnergyDensity_zero, mfderiv_const]
  -- `exact` rather than `rw`: `stdComplexLineReal` is typed in `ℝ × ℝ`, not `TangentSpace`.
  exact (congrArg₂ _ (zero_apply _) (zero_apply _)).trans (SmoothBundleForm.eval₂_zero_left _ _ _)

/-- **A ghost level has at least two bubbling points.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q
m' a` be a level whose map `v` is constant, found in a rescaling `(s, ε)` with eventually positive
scales, at a root where a mass `m > 0` concentrates, and whose bubbling points carry masses
`m' z ≤ m - η` for some `η > 0`, as at every level of a bubble tree with mass gap `η` (the field
`mass` of `IsBubbleTree.intro`). Under the hypotheses of
`IsBubbleLevel.eq_integral_add_sum_of_tendsto`, by which no energy is lost on the neck below the
level, the level has at least two bubbling points.

Like `IsBubbleLevel.eq_integral_add_sum_of_tendsto`, the statement takes the vanishing of the neck
energy (`hneck`) in place of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`. -/
theorem IsBubbleLevel.two_le_card_of_forall_eq
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hv : ∀ y y', v y = v y')
    {η m : ℝ} (hη : 0 < η) (hm₀ : 0 < m) (hmass : ∀ z ∈ Z, m' z + η ≤ m)
    (hε : ∀ᶠ n in atTop, 0 < ε n) {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck : ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η)
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    2 ≤ Z.card := by
  have hm := h.eq_integral_add_sum_of_tendsto hε hg hconc hloc hneck hdens
  simp only [floerEnergyDensity_zero_of_forall_eq ω hv, integral_zero, zero_add] at hm
  exact Finset.two_le_card_of_eq_sum_of_lt hm hm₀ fun z hz ↦ by linarith [hmass z hz]

/-- **The ghost levels of a bubble tree are stable.** Under the hypotheses of
`IsBubbleTree.exists_eq_sum_integral_of_tendsto`, for a bubble tree of mass `m > 0` with mass gap
`η > 0`, there are finitely many levels of the data, indexed by a finite type `ι`, each with a root
that has `P` and a mass `mᵢ i`, with the place of each in the tree recorded as there: the index
`i₀` is a level at the root `(s, ε, w₀)` of mass `m`, and every other index `i` has a parent `j`
such that `wᵢ i ∈ Zᵢ j` is a bubbling point of `j`, the rescaling of `i` has the composed centres
and scales of `j`, and the mass of `i` is the mass `mᵢ' j (wᵢ i)` of that bubbling point. Moreover:

* no energy is lost on the neck below each level: its mass is the area of its map plus the masses
  of its bubbling points;
* each level whose map is constant has at least two bubbling points, so that its sphere, with the
  point at infinity, has at least three special points.

The statement takes the soft-rescaling hypotheses that
`IsBubbleTree.exists_eq_sum_integral_of_tendsto` takes. -/
theorem IsBubbleTree.exists_two_le_card_of_tendsto {η m : ℝ}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} (hP : IsNeckRootProperty ω Ks Kt J₀ e η u P)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hPr : P s ε w₀) (hη : 0 < η) (hm₀ : 0 < m)
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc₀ : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck₀ : IsNegligibleNeck ω Ks Kt J₀ e η u s ε w₀ m) :
    ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
      (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
      (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ) (mᵢ : ι → ℝ),
      (∀ i, IsBubbleLevel ω Ks Kt J₀ e u (sᵢ i) (εᵢ i) (wᵢ i) (εᵢ' i) (sᵢ' i) (Zᵢ i) (vᵢ i)
          (qᵢ i) (mᵢ' i) (aᵢ i) ∧ P (sᵢ i) (εᵢ i) (wᵢ i)) ∧
      (sᵢ i₀ = s ∧ εᵢ i₀ = ε ∧ wᵢ i₀ = w₀ ∧ mᵢ i₀ = m) ∧
      (∀ i ≠ i₀, ∃ j, wᵢ i ∈ Zᵢ j ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
        εᵢ i = (fun n ↦ εᵢ j n * εᵢ' j n) ∧ mᵢ i = mᵢ' j (wᵢ i)) ∧
      (∀ i, mᵢ i =
        (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y) + ∑ z ∈ Zᵢ i, mᵢ' i z) ∧
      ∀ i, (∀ y y', vᵢ i y = vᵢ i y') → 2 ≤ (Zᵢ i).card := by
  induction h generalizing g with
  | @intro s ε w₀ m ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    -- The identity at the top level, whose unit disc keeps the mass up to `η`.
    have hm := hlevel.eq_integral_add_sum_of_tendsto (hP.pos hPr) hg hconc hloc₀
      (hneck₀.eventually_lt hlevel hunit.2) (hP.dens hlevel hPr)
    -- The statement at each child tree, with the concentration given by the level.
    have hsub (z : Z) := ih z.val z.prop (hP.child hlevel hPr z.val z.prop)
      (hη.trans_le (hmass z.val z.prop).1)
      (tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos hlevel.integrable.integrableOn)
      (hlevel.tendsto_setIntegral_ball_sdiff z.prop) (hP.loc hlevel hPr z.val z.prop)
      (hP.neck hlevel hPr z.val z.prop)
    choose ι _ I₀ S E W E' S' ZZ V Q M' A MM hlev hroot hpar hid hghost using hsub
    -- The levels of the tree: the top level, and those of the child trees.
    refine ⟨Option (Σ z : Z, ι z), inferInstance, none, fun i ↦ i.elim s fun j ↦ S j.fst j.snd,
      fun i ↦ i.elim ε fun j ↦ E j.fst j.snd, fun i ↦ i.elim w₀ fun j ↦ W j.fst j.snd,
      fun i ↦ i.elim ε' fun j ↦ E' j.fst j.snd, fun i ↦ i.elim s' fun j ↦ S' j.fst j.snd,
      fun i ↦ i.elim Z fun j ↦ ZZ j.fst j.snd, fun i ↦ i.elim v fun j ↦ V j.fst j.snd,
      fun i ↦ i.elim q fun j ↦ Q j.fst j.snd, fun i ↦ i.elim m' fun j ↦ M' j.fst j.snd,
      fun i ↦ i.elim a fun j ↦ A j.fst j.snd, fun i ↦ i.elim m fun j ↦ MM j.fst j.snd, ?_,
      ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact ⟨hlevel, hPr⟩
      · exact hlev z j
    · -- The parent of the top level of a child tree is the top level, and the parent of another
      -- level of a child tree is its parent in that child tree.
      rintro (_ | ⟨z, j⟩) hj
      · exact absurd rfl hj
      by_cases hj₀ : j = I₀ z
      · subst hj₀
        obtain ⟨hs, hε, hw, hmm⟩ := hroot z
        refine ⟨none, ?_⟩
        simpa only [Option.elim_none, Option.elim_some, hs, hε, hw, hmm, and_true] using z.prop
      · obtain ⟨k, hk⟩ := hpar z j hj₀
        refine ⟨Option.some ⟨z, k⟩, ?_⟩
        simpa only [Option.elim_some] using hk
    · rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact hm
      · exact hid z j
    · rintro (_ | ⟨z, j⟩) hv <;> simp only [Option.elim_none, Option.elim_some] at hv ⊢
      · simp only [floerEnergyDensity_zero_of_forall_eq ω hv, integral_zero, zero_add] at hm
        exact Finset.two_le_card_of_eq_sum_of_lt hm hm₀ fun z hz ↦ by
          linarith [(hmass z hz).2]
      · exact hghost z j hv

end TauCeti.SmoothTwoForm

end

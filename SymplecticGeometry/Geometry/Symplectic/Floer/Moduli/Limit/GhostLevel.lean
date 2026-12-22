/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
import SymplecticGeometry.Algebra.Order.BigOperators.Group.Finset
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation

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
of the bubbling points `z ∈ Z`. A constant map has zero area
(`TauCeti.SmoothTwoForm.floerEnergyDensity_zero_fun_const`), so `m = ∑ z ∈ Z, m' z`. Since
`m > 0` and every `m' z ≤ m - η < m`, the set `Z` has neither zero nor one element
(`Finset.two_le_card_of_sum_ne_zero_of_forall_ne`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `two_le_card_of_forall_eq_of_eq_integral_add_sum`: if a positive mass is the area of a constant
  map plus masses each smaller than it, there are at least two of these masses.
* `IsBubbleLevel.two_le_card_of_forall_eq`: a ghost level of positive mass whose bubbling points
  carry masses at most the mass minus `η > 0`, and with no energy lost on the neck below it, has at
  least two bubbling points.
* `IsBubbleTree.exists_two_le_card_of_tendsto`: under the hypotheses of
  `IsBubbleTree.exists_eq_sum_integral_of_tendsto`, for a tree of positive mass with mass gap
  `η > 0`, the family of levels that that theorem gives, closed under taking the child at each
  bubbling point, has at least two bubbling points at each ghost level.
* `IsNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric`: the same for
  trees of solutions for Floer data at parameters in a compact window, about a point `c₀`, with a
  mass gap below a threshold that depends only on the data; it asks only for the hypotheses at the
  root, the level hypotheses being
  `IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold
open Complex (equivRealProdCLM)

namespace TauCeti.SmoothTwoForm

section Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- If `m > 0` is the area of a constant map `v` of the plane plus the sum of masses `m' z` over
a finite set `Z`, and `m' z < m` for every `z ∈ Z`, then `Z` has at least two elements. -/
theorem two_le_card_of_forall_eq_of_eq_integral_add_sum (ω : SmoothTwoForm I M)
    (hv : ∀ y y', v y = v y') {m : ℝ}
    (hm : m = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z)
    (hm₀ : 0 < m) (hlt : ∀ z ∈ Z, m' z < m) : 2 ≤ Z.card := by
  rw [show v = fun _ ↦ v 0 from funext fun y ↦ hv y 0] at hm
  simp only [floerEnergyDensity_zero_fun_const, integral_zero, zero_add] at hm
  exact Finset.two_le_card_of_sum_ne_zero_of_forall_ne (hm ▸ hm₀.ne')
    fun z hz ↦ hm ▸ (hlt z hz).ne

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
    (hneck : ∀ δ > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ)
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    2 ≤ Z.card :=
  two_le_card_of_forall_eq_of_eq_integral_add_sum ω hv
    (h.eq_integral_add_sum_of_tendsto hε hg hconc hloc hneck hdens) hm₀
    fun z hz ↦ by linarith [hmass z hz]

/-- **The ghost levels of a bubble tree are stable.** Under the hypotheses of
`IsBubbleTree.exists_eq_sum_integral_of_tendsto`, for a bubble tree of mass `m > 0` with mass gap
`η > 0`, the conclusion of that theorem holds together with a bound at the ghost levels. That is,
there are finitely many levels of the data, indexed by a finite type `ι`, each with a root that has
`P` and a mass `mᵢ i`, such that:

* the index `i₀` is a level at the root `(s, ε, w₀)` of mass `m`, and every other index `i` has a
  parent `j` such that `wᵢ i ∈ Zᵢ j` is a bubbling point of `j`, the rescaling of `i` has the
  composed centres and scales of `j`, and the mass of `i` is the mass `mᵢ' j (wᵢ i)` of that
  bubbling point;
* every bubbling point `z ∈ Zᵢ j` of a listed level has such a child `i ≠ i₀` with `wᵢ i = z`;
* the masses of the bubbling points of each level lie between `η` and its mass minus `η`;
* the mass of each level is the area of its map plus the masses of its bubbling points, and `m`
  is the sum of the areas of the maps of all of them;
* each level whose map is constant has at least two bubbling points, so that its sphere, with the
  point at infinity, has at least three special points. -/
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
      (∀ j, ∀ z ∈ Zᵢ j, ∃ i ≠ i₀, wᵢ i = z ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
        εᵢ i = (fun n ↦ εᵢ j n * εᵢ' j n) ∧ mᵢ i = mᵢ' j z) ∧
      (∀ i, ∀ z ∈ Zᵢ i, η ≤ mᵢ' i z ∧ mᵢ' i z + η ≤ mᵢ i) ∧
      (∀ i, mᵢ i =
        (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y) + ∑ z ∈ Zᵢ i, mᵢ' i z) ∧
      (m = ∑ i, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y) ∧
      ∀ i, (∀ y y', vᵢ i y = vᵢ i y') → 2 ≤ (Zᵢ i).card := by
  obtain ⟨ι, _, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, mᵢ, hlev, hroot, hpar, hclos,
    hgap, hid, hsum⟩ := h.exists_eq_sum_integral_of_tendsto hP hPr hg hconc hloc₀ hneck₀
  -- Every listed level has positive mass: the root has mass `m`, and every other level has the
  -- mass of a bubbling point of its parent, which is at least `η`.
  have hpos (i : ι) : 0 < mᵢ i := by
    by_cases hi : i = i₀
    · exact hi ▸ hroot.2.2.2 ▸ hm₀
    · obtain ⟨j, hj, -, -, hmj⟩ := hpar i hi
      exact hmj ▸ hη.trans_le (hgap j _ hj).1
  refine ⟨ι, inferInstance, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, mᵢ, hlev, hroot, hpar,
    hclos, hgap, hid, hsum, fun i hv ↦ ?_⟩
  exact two_le_card_of_forall_eq_of_eq_integral_add_sum ω hv (hid i) (hpos i)
    fun z hz ↦ by linarith [(hgap i z hz).2]

end Tree

section Parametric

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The ghost levels of a bubble tree of solutions for data at parameters in a compact window
are stable.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame over a window
`C × D` of parameters and domain points, with `C` and `D` compact
(`IsNondegenerate.IsUniformFloerData`). Then there is `δ₀ > 0`, depending only on the data, such
that, under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric` for a bubble
tree of mass `m > 0` with mass gap `0 < η < δ₀`, the conclusion of
`IsBubbleTree.exists_two_le_card_of_tendsto` holds for the property of the roots of
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`: eventually positive converging
scales, and centres whose point at the root tends to `c₀`.

That is, there are finitely many levels of the data, each with such a root and a mass, with their
places in the tree and the child at each bubbling point recorded, whose bubbling points carry
masses between `η` and the mass of their level minus `η`, such that the mass of each level is the
area of its map plus the masses of its bubbling points, `m` is the sum of the areas of their
maps, and each level whose map is constant has at least two bubbling points. -/
theorem IsNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Function.Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hD : IsCompact D) {c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃η m ε₀ : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄,
      IsBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m → 0 < η →
      η < δ₀ → 0 < m →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀) →
      Tendsto g (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop (𝓝 (m + g r))) →
      IsNegligibleNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m →
      ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
        (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
        (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ) (mᵢ : ι → ℝ),
        (∀ i, IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (sᵢ i) (εᵢ i) (wᵢ i)
            (εᵢ' i) (sᵢ' i) (Zᵢ i) (vᵢ i) (qᵢ i) (mᵢ' i) (aᵢ i) ∧
          ((∀ᶠ n in atTop, 0 < εᵢ i n) ∧ (∃ ε₀, Tendsto (εᵢ i) atTop (𝓝 ε₀)) ∧
            Tendsto (fun n ↦ sᵢ i n + εᵢ i n • wᵢ i) atTop (𝓝 c₀))) ∧
        (sᵢ i₀ = s ∧ εᵢ i₀ = ε ∧ wᵢ i₀ = w₀ ∧ mᵢ i₀ = m) ∧
        (∀ i ≠ i₀, ∃ j, wᵢ i ∈ Zᵢ j ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
          εᵢ i = (fun n ↦ εᵢ j n * εᵢ' j n) ∧ mᵢ i = mᵢ' j (wᵢ i)) ∧
        (∀ j, ∀ z ∈ Zᵢ j, ∃ i ≠ i₀, wᵢ i = z ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
          εᵢ i = (fun n ↦ εᵢ j n * εᵢ' j n) ∧ mᵢ i = mᵢ' j z) ∧
        (∀ i, ∀ z ∈ Zᵢ i, η ≤ mᵢ' i z ∧ mᵢ' i z + η ≤ mᵢ i) ∧
        (∀ i, mᵢ i =
          (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y) + ∑ z ∈ Zᵢ i, mᵢ' i z) ∧
        (m = ∑ i, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y) ∧
        ∀ i, (∀ y y', vᵢ i y = vᵢ i y') → 2 ≤ (Zᵢ i).card := by
  obtain ⟨δ₀, hδ₀, hP⟩ := hω.exists_pos_forall_isNeckRootProperty_parametric he he_inj hC hD hF
  refine ⟨δ₀, hδ₀, fun J₀ p p₀ u Ω s ε w₀ η m ε₀ c₀ g h hη₀ hη hm₀ hp hpC hΩ hΩD hc₀ hu hfl hint
    hε hε₀ hsw hg hconc hneck₀ ↦ ?_⟩
  -- At the root, the concentration squares of small radius eventually lie in `Ω`, where the
  -- energy densities are integrable and nonnegative.
  have hloc₀ := eventually_eventually_integrableOn_floerEnergyDensity_ball_mul_and_ae_nonneg
    (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω (hΩ.mem_nhds hc₀)
    (hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x) hfl hint hsw hε₀
  exact h.exists_two_le_card_of_tendsto (hP hη hp hpC hΩ hΩD hc₀ hu hfl hint)
    ⟨hε, ⟨ε₀, hε₀⟩, hsw⟩ hη₀ hm₀ hg hconc hloc₀ hneck₀

end Parametric

end TauCeti.SmoothTwoForm

end

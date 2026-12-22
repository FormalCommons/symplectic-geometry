/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Order.Field
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleLevelEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSphere

/-!
# No energy is lost on the necks of a bubble level or a bubble tree

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`), found in the rescaling `(s, ε)`, with composed scales
`κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`. Suppose that a mass `m` concentrates at
`w₀` in that rescaling, and that the necks between the rescaling and the level, the annuli
`R κₙ ≤ |w - cₙ| ≤ r εₙ` of `ℂ`, carry vanishing energy for large `R` and then small `r > 0`.
This file shows that `m` is then the area of the map `v` of the level plus the masses `m' z` of
its bubbling points `z ∈ Z`.

Over a whole bubble tree (Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree`), the identity holds at
the top level and at the top level of every child tree, where the parent level gives the
concentration of the mass. So the mass of the tree is the sum of the areas of the maps of all its
levels, and so of the energies `TauCeti.SmoothTwoForm.energy` of their spheres.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eq_integral_add_sum_of_tendsto`: that identity.
* `IsBubbleTree.exists_eq_sum_integral_of_tendsto`: the mass of a tree is the sum of the areas
  of the maps of its levels, listed with the place of each in the tree.
* `IsBubbleTree.exists_eq_sum_energy_of_tendsto`: it is the sum of the energies of their
  spheres.
* `IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric`: the same
  for trees of solutions for Floer data at parameters in a compact window, about a point `c₀`,
  with a mass gap below a threshold that depends only on the data; it asks only for the
  hypotheses at the root.

## Proof

For large `R`, the energy of `uₙ` over the square `ball cₙ (κₙ R)` of `ℝ × ℝ` is eventually close
to the area of `v` plus the masses of `Z`
(`IsBubbleLevel.eventually_abs_setIntegral_ball_mul_sub_lt`
in `SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleLevelEnergy.lean`). For small
`r > 0`, the energy of `uₙ` over the concentration square `ball (sₙ + εₙ w₀) (εₙ r)` tends to
`m` up to a small error. Since `s'ₙ → w₀` and `ε'ₙ → 0`, the square of the level eventually lies
in the concentration square, which bounds `m` from below. The rest of the concentration square
lies in the neck `R κₙ ≤ |w - cₙ| ≤ 3 r εₙ`
(`Complex.ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le`), which
lies in turn in the concentration square of radius `4 r`
(`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`), where the energy density
is integrable and nonnegative; this bounds `m` from above.

This way of fitting an annulus of `ℂ` between squares of `ℝ × ℝ` follows the proof of
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`), itself
adapted from Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt`.

The statement for trees is an induction on the tree, with a property of the roots handed from a
level to its children, as in `TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_imp`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`). At a
child tree at `z`, the mass `m' z` concentrates with the error `g r`, the area of the parent's
map over `B_r(z) \ {z}`, which tends to `0` by Tau Ceti's
`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`. The levels of a tree are indexed
by `Option (Σ z : Z, ιz)`: the top level, and the levels `ιz` of the child trees.

For the parametric statement, the property of the roots is that of
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_tendsto`, and the integrability and the
convergence of the energy densities at the levels below the root come as in the proof of
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_parametric` (both in
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`). The
vanishing of the neck energy between a level and a child level is
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`), with the
three bounds of `TauCeti.SmoothTwoForm.IsSmallNeck` proved as in
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_imp`. The annuli of the bound `annulus`
eventually lie in the domain `Ω` of the maps since the composed centres tend to `c₀ ∈ Ω` and the
composed scales tend to `0`, as in the proof of
`IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeAttachment.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where no energy is lost on the necks.
-/

public section

open Filter MeasureTheory Metric OnePoint Set Topology
open scoped Manifold TauCeti.ComplexManifold

open Complex (equivRealProdCLM
  ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le
  preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset
  setIntegral_preimage_equivRealProdCLM_symm)

namespace TauCeti.SmoothTwoForm

section Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- For `r > 0` and any `R`, eventually the composed centres `sₙ + εₙ s'ₙ` lie within `εₙ r / 2`
of `sₙ + εₙ w₀`, and `κₙ R < εₙ r / 2`. -/
private theorem IsBubbleLevel.eventually_norm_sub_lt_and_mul_lt
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop,
      ‖s n + ε n • s' n - (s n + ε n • w₀)‖ < ε n * r / 2 ∧ ε n * ε' n * R < ε n * r / 2 := by
  have hε'R : Tendsto (fun n ↦ ε' n * R) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const R
  filter_upwards [hε, h.tendsto_center (ball_mem_nhds w₀ (half_pos hr)),
    hε'R.eventually (gt_mem_nhds (half_pos hr))]
    with n hεn (hs'n : dist _ _ < _) (hRn : ε' n * R < r / 2)
  refine ⟨?_, ?_⟩
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hεn.le,
      ← dist_eq_norm, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hs'n hεn
  · rw [mul_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hRn hεn

/-- **No energy is lost on the necks of a level.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`
be a level, found in the rescaling `(s, ε)` with eventually positive scales `εₙ`, and write
`κₙ = εₙ ε'ₙ` and `cₙ = sₙ + εₙ s'ₙ` for its composed scales and centres. Suppose that:

* a mass `m` concentrates at `w₀`: for small `r > 0`, the energies of the `uₙ` over the squares
  `ball (sₙ + εₙ w₀) (εₙ r)` of `ℝ × ℝ` converge to `m + g r`, where `g r → 0` as `r → 0⁺`, and
  on these squares the energy densities are eventually integrable and almost everywhere
  nonnegative;
* the necks carry vanishing energy: for every `η > 0`, for large `R` and then small `r > 0`, the
  energy of `uₙ` over the annulus `R κₙ ≤ |w - cₙ| ≤ r εₙ` of `ℂ` is eventually less than `η`;
* off the bubbling points `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for
  the rescaled data `κₙ K(cₙ + κₙ w)`, converge locally uniformly to the area density of `v`.

Then `m` is the area of `v` plus the masses `∑ z ∈ Z, m' z`.

For a child level at a bubbling point `z` of a parent level, the concentration is the field
`tendsto_setIntegral_ball` of the parent, with `g r` the area of the parent's map over the
punctured ball about `z` (`IsBubbleLevel.tendsto_setIntegral_ball_sdiff`). The statement takes
none of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` directly:
it takes the vanishing of the neck energy in the form that
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
derives from them. -/
theorem IsBubbleLevel.eq_integral_add_sum_of_tendsto
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    {m : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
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
    m = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z := by
  set L := (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z
  set f := fun n ↦ ω.floerEnergyDensity (Ks n) (Kt n) (u n)
  have hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n := by
    filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin] with n h₁ h₂ using mul_pos h₁ h₂
  -- The squares of the level eventually lie in a concentration square, where the energy
  -- densities are integrable.
  obtain ⟨r₀, hr₀loc, hr₀ : 0 < r₀⟩ := (hloc.and self_mem_nhdsWithin).exists
  have hlocR : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (f n) (ball (s n + ε n • s' n) (ε n * ε' n * R)) :=
    Eventually.of_forall fun R ↦ by
      filter_upwards [hr₀loc, h.eventually_norm_sub_lt_and_mul_lt hε R hr₀]
        with n hn ⟨hc, hR⟩
      exact hn.1.mono_set (ball_subset_ball' (by rw [dist_eq_norm]; linarith))
  have hlevel := h.eventually_abs_setIntegral_ball_mul_sub_lt hκ hlocR hdens
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  have h4 := tendsto_const_mul_nhdsGT_zero (four_pos : (0 : ℝ) < 4)
  -- The main estimate: `m` lies within a few `η` of `L`.
  have key (η : ℝ) (hη : 0 < η) : L - 3 * η < m ∧ m < L + 4 * η := by
    obtain ⟨R, hRlev, hRneck⟩ := (hlevel η hη |>.and (hneck η hη)).exists
    obtain ⟨r, (hr : 0 < r), hrconc, hrloc, hrneck, (hgr : |g r - 0| < η)⟩ :=
      (eventually_mem_nhdsWithin.and <| hconc.and <| (h4.eventually hloc).and <|
        (h3.eventually hRneck).and (hg.eventually (Metric.ball_mem_nhds 0 hη))).exists
    rw [sub_zero, abs_lt] at hgr
    obtain ⟨n, hnconc, hnlev, hnloc, hnneck, hεn, hc, hR⟩ :=
      ((hrconc.eventually (Metric.ball_mem_nhds _ hη)).and <| hRlev.and <| hrloc.and <|
        hrneck.and <| hε.and (h.eventually_norm_sub_lt_and_mul_lt hε R hr)).exists
    simp only [Real.dist_eq, abs_lt] at hnconc hnlev
    obtain ⟨hint, hnn⟩ := hnloc
    -- Abbreviations for the squares and the neck.
    set c := s n + ε n • s' n
    set C := ball (s n + ε n • w₀) (ε n * r)
    set D := ball c (ε n * ε' n * R)
    set N := equivRealProdCLM.symm ⁻¹' {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm c‖ ∧
      ‖w - equivRealProdCLM.symm c‖ ≤ (3 * r) * ε n}
    have hC4 : C ⊆ ball (s n + ε n • w₀) (ε n * (4 * r)) :=
      ball_subset_ball (by nlinarith)
    have hDC : D ⊆ C := ball_subset_ball' (by rw [dist_eq_norm]; nlinarith)
    have hNC : N ⊆ ball (s n + ε n • w₀) (ε n * (4 * r)) :=
      (preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hc).trans
        (sdiff_subset.trans (ball_subset_ball (by nlinarith)))
    have hCDN : C \ D ⊆ N := fun y hy ↦ by
      obtain ⟨h₁, h₂⟩ := ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le
        hc.le hy
      exact ⟨by linarith, by nlinarith⟩
    have hintC := hint.mono_set hC4
    have hnnC := ae_restrict_of_ae_restrict_of_subset hC4 hnn
    -- The energy over the square of the level is at most that over the concentration square.
    have hDle : ∫ y in D, f n y ≤ ∫ y in C, f n y :=
      setIntegral_mono_set hintC hnnC (Eventually.of_forall hDC)
    -- The rest of the concentration square lies in the neck.
    have hCD : ∫ y in C \ D, f n y ≤ ∫ y in N, f n y :=
      setIntegral_mono_set (hint.mono_set hNC) (ae_restrict_of_ae_restrict_of_subset hNC hnn)
        (Eventually.of_forall hCDN)
    rw [setIntegral_sdiff measurableSet_ball hintC hDC] at hCD
    have hNlt : ∫ y in N, f n y < η := by
      rw [setIntegral_preimage_equivRealProdCLM_symm]
      exact hnneck
    constructor <;> linarith [hnconc.1, hnconc.2, hnlev.1, hnlev.2]
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_)
    (le_of_forall_pos_lt_add fun η hη ↦ ?_)
  · linarith [(key (η / 4) (by positivity)).2]
  · linarith [(key (η / 3) (by positivity)).1]

/-- **No energy is lost on the necks of a bubble tree.** Let `P` be a property of the roots
`(sₙ, εₙ, w₀)` of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀` such that, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, the composed scales
`κₙ = εₙ ε'ₙ` are eventually positive and the root `(cₙ, κₙ, z)` of the child at every `z ∈ Z`,
with `cₙ = sₙ + εₙ s'ₙ`, has `P`. Let a bubble tree of mass `m` have a root with `P` and
eventually positive scales `εₙ`, and suppose that:

* at the root, the mass `m` concentrates at `w₀` (`hg`, `hconc`, `hloc₀`), and the neck between
  the rescaling and every level at the root whose normalisation `a` has `m ≤ a + η` carries
  vanishing energy, as in `IsBubbleLevel.eq_integral_add_sum_of_tendsto` (`hneck₀`);
* at every level of the data whose root has `P`: `hloc`, at every `z ∈ Z` the energy densities
  are eventually integrable and almost everywhere nonnegative on the balls of radius `κₙ r` about
  `cₙ + κₙ z`, for small `r > 0`; `hneck`, the neck between the level and every child level at
  `z ∈ Z`, of scales `ε''ₙ`, centres `s''ₙ` and normalisation `a''` with `m' z ≤ a'' + η`, the
  annulus `R κₙ ε''ₙ ≤ |w - (cₙ + κₙ s''ₙ)| ≤ r κₙ` of `ℂ`, carries vanishing energy for large
  `R` and then small `r > 0`; and `hdens`, off `Z`, the energy densities of the rescaled maps
  `w ↦ uₙ(cₙ + κₙ w)` converge locally uniformly to the area density of the map `v` of the level.

Then there are finitely many levels of the data, indexed by a finite type `ι`, each with a root
that has `P`, such that `m` is the sum of the areas of their maps. The family records
the place of each level in the tree: the index `i₀` is a level at the root `(s, ε, w₀)`, and
every other index `i` has a parent `j` such that `wᵢ i ∈ Zᵢ j` is a bubbling point of `j` and the
rescaling of `i` has the composed centres and scales of `j`.

At a child tree, the concentration of the mass is the field `tendsto_setIntegral_ball` of the
parent level (`IsBubbleLevel.tendsto_setIntegral_ball_sdiff`). The hypotheses `hchild`, `hloc` and
`hdens` are those of `IsBubbleTree.isBubbleTreeNeck_of_imp`. None of the soft-rescaling hypotheses
of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` is taken
directly: `hneck₀` and `hneck` are the vanishing of the neck energy in the form that
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
derives from them. Like the bound `IsSmallNeck.annulus` that theorem uses, they are asked only
of levels whose unit disc keeps the mass up to `η`, as every level of a bubble tree does (the
field `unit` of `IsBubbleTree.intro`): for a level that misses a bubble of the tree, the neck
contains that bubble, and its energy does not vanish. -/
theorem IsBubbleTree.exists_eq_sum_integral_of_tendsto {η m : ℝ}
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hP : P s ε w₀) (hε : ∀ᶠ n in atTop, 0 < ε n)
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc₀ : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck₀ : ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄, IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a →
      m ≤ a + η → ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η')
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      (∀ᶠ n in atTop, 0 < ε n * ε' n) ∧
        ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄
        ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
        Z'' v'' q'' m'' a'' → m' z ≤ a'' + η →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              r * (ε n * ε' n)},
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η')
    (hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
      (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
      (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ),
      (∀ i, IsBubbleLevel ω Ks Kt J₀ e u (sᵢ i) (εᵢ i) (wᵢ i) (εᵢ' i) (sᵢ' i) (Zᵢ i) (vᵢ i)
          (qᵢ i) (mᵢ' i) (aᵢ i) ∧ P (sᵢ i) (εᵢ i) (wᵢ i)) ∧
      (sᵢ i₀ = s ∧ εᵢ i₀ = ε ∧ wᵢ i₀ = w₀) ∧
      (∀ i ≠ i₀, ∃ j, wᵢ i ∈ Zᵢ j ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
        εᵢ i = fun n ↦ εᵢ j n * εᵢ' j n) ∧
      m = ∑ i, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ i) y := by
  induction h generalizing g with
  | @intro s ε w₀ m ε' s' Z v q m' a hlevel hunit _ _ ih =>
    -- The identity at the top level, whose unit disc keeps the mass up to `η`.
    have hm := hlevel.eq_integral_add_sum_of_tendsto hε hg hconc hloc₀ (hneck₀ hlevel hunit.2)
      (hdens hlevel hP)
    obtain ⟨hκ, hPc⟩ := hchild hlevel hP
    -- The identity at each child tree, with the concentration given by the level.
    have hsub (z : Z) := ih z.val z.prop (hPc z.val z.prop) hκ
      (tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos hlevel.integrable.integrableOn)
      (hlevel.tendsto_setIntegral_ball_sdiff z.prop) (hloc hlevel hP z.val z.prop)
      (fun _ _ _ _ _ _ _ hc ↦ hneck hlevel hP z.val z.prop hc)
    choose ι _ I₀ S E W E' S' ZZ V Q M' A hlev hroot hpar hsum using hsub
    -- The levels of the tree: the top level, and those of the child trees.
    refine ⟨Option (Σ z : Z, ι z), inferInstance, none, fun i ↦ i.elim s fun j ↦ S j.fst j.snd,
      fun i ↦ i.elim ε fun j ↦ E j.fst j.snd, fun i ↦ i.elim w₀ fun j ↦ W j.fst j.snd,
      fun i ↦ i.elim ε' fun j ↦ E' j.fst j.snd, fun i ↦ i.elim s' fun j ↦ S' j.fst j.snd,
      fun i ↦ i.elim Z fun j ↦ ZZ j.fst j.snd, fun i ↦ i.elim v fun j ↦ V j.fst j.snd,
      fun i ↦ i.elim q fun j ↦ Q j.fst j.snd, fun i ↦ i.elim m' fun j ↦ M' j.fst j.snd,
      fun i ↦ i.elim a fun j ↦ A j.fst j.snd, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact ⟨hlevel, hP⟩
      · exact hlev z j
    · -- The parent of the top level of a child tree is the top level, and the parent of another
      -- level of a child tree is its parent in that child tree.
      rintro (_ | ⟨z, j⟩) hj
      · exact absurd rfl hj
      by_cases hj₀ : j = I₀ z
      · subst hj₀
        obtain ⟨hs, hε, hw⟩ := hroot z
        refine ⟨none, ?_⟩
        simpa only [Option.elim_none, Option.elim_some, hs, hε, hw, and_true] using z.prop
      · obtain ⟨k, hk⟩ := hpar z j hj₀
        refine ⟨Option.some ⟨z, k⟩, ?_⟩
        simpa only [Option.elim_some] using hk
    · rw [Fintype.sum_option, Fintype.sum_sigma, hm]
      simp only [Option.elim_none, Option.elim_some]
      rw [← Finset.sum_coe_sort Z]
      exact congrArg _ (Finset.sum_congr rfl fun z _ ↦ hsum z)

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **No energy is lost on the necks of a bubble tree, with the spheres of its levels.** Under
the hypotheses of `IsBubbleTree.exists_eq_sum_integral_of_tendsto`, there are finitely many
levels of the data, indexed by a finite type `ι`, each with a root that has `P` and with its
place in the tree recorded as there, whose spheres `Vᵢ` have energies
`TauCeti.SmoothTwoForm.energy` summing to the mass `m` of the tree. The
sphere `Vᵢ` of a level of map `vᵢ` and limit `qᵢ` at infinity is the smooth pseudoholomorphic
map of the Riemann sphere `OnePoint ℂ` that is `vᵢ` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and `qᵢ` at `∞`
(`IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`).

The statement takes the soft-rescaling hypotheses that
`IsBubbleTree.exists_eq_sum_integral_of_tendsto` takes. -/
theorem IsBubbleTree.exists_eq_sum_energy_of_tendsto [FiniteDimensional ℝ E] [I.Boundaryless]
    {η m : ℝ}
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hP : P s ε w₀) (hε : ∀ᶠ n in atTop, 0 < ε n)
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc₀ : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck₀ : ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄, IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a →
      m ≤ a + η → ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η')
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      (∀ᶠ n in atTop, 0 < ε n * ε' n) ∧
        ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄
        ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
        Z'' v'' q'' m'' a'' → m' z ≤ a'' + η →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              r * (ε n * ε' n)},
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η')
    (hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
      (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
      (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ)
      (Vᵢ : ι → OnePoint ℂ → M),
      (∀ i, IsBubbleLevel ω Ks Kt J₀ e u (sᵢ i) (εᵢ i) (wᵢ i) (εᵢ' i) (sᵢ' i) (Zᵢ i) (vᵢ i)
          (qᵢ i) (mᵢ' i) (aᵢ i) ∧ P (sᵢ i) (εᵢ i) (wᵢ i)) ∧
      (sᵢ i₀ = s ∧ εᵢ i₀ = ε ∧ wᵢ i₀ = w₀) ∧
      (∀ i ≠ i₀, ∃ j, wᵢ i ∈ Zᵢ j ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
        εᵢ i = fun n ↦ εᵢ j n * εᵢ' j n) ∧
      (∀ i, (∀ z : ℂ, Vᵢ i z = vᵢ i (equivRealProdCLM z)) ∧ Vᵢ i ∞ = qᵢ i ∧
        ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (Vᵢ i) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀
          (Vᵢ i)) ∧
      m = ∑ i, ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
            (finCongr ((finrank_real_of_complex ℂ).symm.trans
              Complex.finrank_real_complex))) (Vᵢ i) := by
  obtain ⟨ι, _, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, hlev, hroot, hpar, hm⟩ :=
    h.exists_eq_sum_integral_of_tendsto P hP hε hg hconc hloc₀ hneck₀ hchild hloc hneck hdens
  choose Vᵢ hVv hVq hV hVh hE using fun i ↦
    (hlev i).1.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq
  refine ⟨ι, inferInstance, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, Vᵢ, hlev, hroot,
    hpar, fun i ↦ ⟨hVv i, hVq i, hV i, hVh i⟩, ?_⟩
  rw [hm]
  exact Finset.sum_congr rfl fun i _ ↦ (hE i).symm

end Tree

section Parametric

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **No energy is lost on the necks of a bubble tree of solutions for data at parameters in a
compact window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame over a window
`C × D` of parameters and domain points, with `C` and `D` compact
(`IsNondegenerate.IsUniformFloerData`). Then there is `δ₀ > 0`, depending only on the data, with
the following property.

Let `uₙ` be `C³` maps on an open set `Ω ⊆ D` that eventually solve the Floer equation there for
the data at parameters `pₙ → p₀`, eventually in `C`, with energy densities eventually integrable
on `Ω`. Let a bubble tree of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀`, of mass `m` and with mass gap
`η < δ₀`, have eventually positive root scales `εₙ → ε₀` and root centres with
`sₙ + εₙ w₀ → c₀ ∈ Ω`. Suppose that at the root the mass `m` concentrates at `w₀` (`hg`, `hconc`,
`hloc₀`) and the neck between the rescaling and every level at the root whose normalisation `a`
has `m ≤ a + η` carries vanishing energy (`hneck₀`), as in
`IsBubbleTree.exists_eq_sum_energy_of_tendsto`.

Then the conclusion of `IsBubbleTree.exists_eq_sum_energy_of_tendsto` holds for the property of
the roots of `IsBubbleTree.isBubbleTreeNeck_of_tendsto`: eventually positive converging scales,
and centres whose point at the root tends to `c₀`. That is, there are finitely many levels of the
data, each with such a root and with its place in the tree recorded, whose spheres have energies
`TauCeti.SmoothTwoForm.energy` summing to `m`.

The hypotheses of `IsBubbleTree.exists_eq_sum_energy_of_tendsto` at the levels below the root are
derived. Of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`, the
statement takes none directly: at the root it takes the vanishing of the neck energy `hneck₀`;
below the root that vanishing comes from
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`, for
the threshold `δ₀`, with the bounds `outer`, `annulus` and `inner` of `IsSmallNeck` proved at each
pair of levels, and the annuli of the bound `annulus` eventually in `Ω`. -/
theorem IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Function.Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hD : IsCompact D) {c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃η m ε₀ : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄,
      IsBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m → η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀) →
      Tendsto g (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop (𝓝 (m + g r))) →
      (∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (s n + ε n • w₀) (ε n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) →
      (∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
        ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
        m ≤ a + η → ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
          ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
            ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
        (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
        (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ)
        (Vᵢ : ι → OnePoint ℂ → M),
        (∀ i, IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (sᵢ i) (εᵢ i) (wᵢ i)
            (εᵢ' i) (sᵢ' i) (Zᵢ i) (vᵢ i) (qᵢ i) (mᵢ' i) (aᵢ i) ∧
          ((∀ᶠ n in atTop, 0 < εᵢ i n) ∧ (∃ ε₀, Tendsto (εᵢ i) atTop (𝓝 ε₀)) ∧
            Tendsto (fun n ↦ sᵢ i n + εᵢ i n • wᵢ i) atTop (𝓝 c₀))) ∧
        (sᵢ i₀ = s ∧ εᵢ i₀ = ε ∧ wᵢ i₀ = w₀) ∧
        (∀ i ≠ i₀, ∃ j, wᵢ i ∈ Zᵢ j ∧ sᵢ i = (fun n ↦ sᵢ j n + εᵢ j n • sᵢ' j n) ∧
          εᵢ i = fun n ↦ εᵢ j n * εᵢ' j n) ∧
        (∀ i, (∀ z : ℂ, Vᵢ i z = vᵢ i (equivRealProdCLM z)) ∧ Vᵢ i ∞ = qᵢ i ∧
          ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (Vᵢ i) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀
            (Vᵢ i)) ∧
        m = ∑ i, ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
              (finCongr ((finrank_real_of_complex ℂ).symm.trans
                Complex.finrank_real_complex))) (Vᵢ i) := by
  obtain ⟨δ₀, hδ₀, hneckF⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric he he_inj hC hD
      hF
  refine ⟨δ₀, hδ₀, fun J₀ p p₀ u Ω s ε w₀ η m ε₀ c₀ g h hη hp hpC hΩ hΩD hc₀ hu hfl hint hε hε₀
    hsw hg hconc hloc₀ hneck₀ ↦ ?_⟩
  have hU : Ω ∈ 𝓝 c₀ := hΩ.mem_nhds hc₀
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.1 hΩ c₀ hc₀
  have hW : W ∈ 𝓝 (p₀, c₀) :=
    hF.isOpen.mem_nhds (hF.prod_subset ⟨hC.isClosed.mem_of_tendsto hp hpC, hΩD hc₀⟩)
  have hJt : ∀ᶠ n in atTop, ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J (p n) y x) :=
    hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x
  -- The roots that the induction keeps: eventually positive converging scales, and centres
  -- whose point at the root tends to `c₀`.
  set P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop := fun s ε w₀ ↦
    (∀ᶠ n in atTop, 0 < ε n) ∧ (∃ ε₀, Tendsto ε atTop (𝓝 ε₀)) ∧
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀)
  -- At a level whose root is in `P`, the composed scales tend to `0⁺`, the composed centres tend
  -- to `c₀`, and the root of the child at every point is in `P`.
  have hlev : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      P s ε w₀ → Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝[>] 0) ∧
        Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) ∧
        ∀ z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z := by
    rintro _ _ _ _ _ _ _ _ _ _ hl ⟨hε, ⟨_, hε₀⟩, hsw⟩
    have hκ := hl.tendsto_mul_scale hε hε₀
    exact ⟨hκ, tendsto_add_smul_of_tendsto_add_smul hε₀ hsw hl.tendsto_center, fun z ↦
      ⟨hκ.eventually self_mem_nhdsWithin, ⟨0, tendsto_nhds_of_tendsto_nhdsWithin hκ⟩,
        hl.tendsto_add_smul hε₀ hsw z⟩⟩
  -- The hypotheses at the levels below the root, as in `IsBubbleTree.isBubbleTreeNeck_of_tendsto`
  -- and `IsBubbleTree.isBubbleTreeNeck_of_parametric`.
  have hball ⦃c : ℕ → ℝ × ℝ⦄ ⦃κ : ℕ → ℝ⦄ (hc : Tendsto c atTop (𝓝 c₀))
      (hκ : Tendsto κ atTop (𝓝 0)) (z : ℝ × ℝ) (r : ℝ) :=
    eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hU hJt hfl hint hc hκ z r
  have hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      P s ε w₀ → (∀ᶠ n in atTop, 0 < ε n * ε' n) ∧
        ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
      ⟨(hlev hl hP).1.eventually self_mem_nhdsWithin, fun z _ ↦ (hlev hl hP).2.2 z⟩
  have hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      P s ε w₀ → ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP z _ ↦ .of_forall fun r ↦
      hball (hlev hl hP).2.1 (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1) z r
  have hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      P s ε w₀ → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)) :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ .of_forall fun R ↦ by
      simpa using (hball (hlev hl hP).2.1 (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1)
        0 R).mono fun _ hn ↦ hn.1
  have hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      P s ε w₀ → TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
      hl.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp (hlev hl hP).2.1
        (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1) isCompact_univ hW
        (fun x _ ↦ (hF.contDiffOn_hamiltonianVectorField_s x).continuousOn)
        (fun x _ ↦ (hF.contDiffOn_hamiltonianVectorField_t x).continuousOn)
        (MDifferentiable.continuous he).continuousOn he_inj.injOn hU
        (fun n ↦ (hu n).mdifferentiableOn (by norm_num)) (fun _ ↦ mapsTo_univ _ _)
        (mapsTo_univ _ _)
  refine h.exists_eq_sum_energy_of_tendsto P ⟨hε, ⟨ε₀, hε₀⟩, hsw⟩ hε hg hconc hloc₀ hneck₀ hchild
    hloc (fun s ε w₀ ε' s' Z v q m' a hl hP z hz ε'' s'' Z'' v'' q'' m'' a'' hc hmη ↦ ?_) hdens
  -- The neck between a level and a child level whose unit disc keeps the mass up to `η`.
  obtain ⟨hκ, -, hPc⟩ := hlev hl hP
  have hκpos : ∀ᶠ n in atTop, 0 < ε n * ε' n := hκ.eventually self_mem_nhdsWithin
  have hκ0 := tendsto_nhds_of_tendsto_nhdsWithin hκ
  -- The composed centres `σₙ = cₙ + κₙ s''ₙ` of the child tend to `c₀`, so the annuli about them
  -- of radii at most `2 ρ κₙ` eventually lie in `Ω`.
  have hσ := (hlev hc (hPc z)).2.1
  have hAΩ : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ w ∈ {w : ℂ |
      2 * (ε n * ε' n * ε'' n) ≤
        ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
        2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    filter_upwards [TauCeti.eventually_ball_add_smul_subset_ball hr₀ hκ0 hσ 0 (3 * ρ), hκpos]
      with n hn hκn w hw
    refine hr₀Ω (hn ?_)
    rw [smul_zero, add_zero, mem_ball, dist_eq_norm]
    have : 2 * (ρ * (ε n * ε' n)) < ε n * ε' n * (3 * ρ) := by nlinarith
    exact ((TauCeti.norm_equivRealProdCLM_sub_le w _).trans hw.2).trans_lt this
  exact hneckF (Ω := fun _ ↦ Ω) hc hκpos le_rfl hpC (.of_forall fun _ ↦ hΩ)
    (.of_forall fun _ ↦ hΩD) (.of_forall hu) hfl
    (hl.eventually_setIntegral_annulus_lt_of_tendsto hz hκpos hc.tendsto_center
      (hloc hl hP z hz)) hAΩ
    (hl.eventually_setIntegral_annulus_lt_of_isBubbleLevel hz hκpos hc hmη hη (hloc hl hP z hz))
    (hc.eventually_setIntegral_annulus_lt_atTop (hchild hc (hPc z)).1 (hlocR hc (hPc z))
      (hdens hc (hPc z)))

end Parametric

end TauCeti.SmoothTwoForm

end

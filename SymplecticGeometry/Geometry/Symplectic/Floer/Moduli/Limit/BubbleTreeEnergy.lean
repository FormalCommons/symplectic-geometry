/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Order.Field
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleLevelEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSphere
import SymplecticGeometry.Geometry.Symplectic.Manifold.Energy.Sphere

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
* `BubbleTreeLevels`: a finite family of levels of the data, each with its mass and its parent
  in a tree, with exactly one child at each bubbling point of a level, so that each node of the
  tree is listed once. Its tree is a `SymplecticGeometry.Floer.BubbleLevelTree w₀`, which it
  extends, so that it has the tree of spheres
  `SymplecticGeometry.Floer.BubbleLevelTree.treeCurve` of its levels.
* `BubbleTreeLevels.exists_parent`, `BubbleTreeLevels.exists_child`: the parent of each level
  other than the root, and the child at each bubbling point.
* `BubbleTreeLevels.natCard_subtype_parent_eq_some`: a level has as many children as bubbling
  points.
* `BubbleTreeLevels.IsBalanced`: the masses of the bubbling points of each level of such a family
  lie between `η` and the mass of the level minus `η`, the mass of each level is the area of
  its map plus the masses of its bubbling points, and the normalisation of each level is
  positive and at least its mass minus `η`.
* `BubbleTreeLevels.IsStable`: each level of such a family whose map is constant, a ghost level,
  has at least two bubbling points.
* `IsBubbleTree.exists_eq_sum_integral_of_tendsto`: the mass of a tree is the sum of the areas
  of the maps of its levels, listed as a `BubbleTreeLevels` that is `BubbleTreeLevels.IsBalanced`
  for the mass gap; so the identity holds at each listed level.
* `BubbleTreeSpheres`: a `BubbleTreeLevels` with the sphere of each level, whose spheres have
  energies summing to a given mass.
* `BubbleTreeSpheres.energy_sphere`: the energy of the sphere of each level is the area of its
  map.
* `BubbleTreeSpheres.two_le_natCard_of_sphere_eq`: a level with a constant sphere has at least
  two children, if its map, when constant, has at least two bubbling points.
* `BubbleTreeSpheres.isStable_sphere`: if its ghost levels are stable
  (`BubbleTreeLevels.IsStable`), the spheres of a `BubbleTreeSpheres` are stable on its tree
  (`SymplecticGeometry.Floer.BubbleLevelTree.IsStable`). With the tree pinned at `0`
  (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), and the attachment of the spheres
  carried over by `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_recenter_iff`, the
  levels, spheres and mass of a `BubbleTreeSpheres` then give the tree, the spheres and the
  energy of a point of attachment of a bubbling limit `SymplecticGeometry.Floer.BubblingLimit`.
* `BubbleTreeSpheres.IsBalancedStableAttached`: a `BubbleTreeSpheres` is balanced for a gap `η`,
  its ghost levels are stable, and its spheres are attached; the two predicates below extend it.
* `BubbleTreeSpheres.IsBubblingTree`: a `BubbleTreeSpheres` is a bubbling tree of a map `v` for
  a gap `η` when it is balanced for `η`, its ghost levels are stable, its spheres are attached,
  and `v` tends at the root point to the value at `∞` of its root sphere;
  by `BubbleTreeSpheres.IsBubblingTree.isAttachedTree` it is an attached tree, as below.
* `BubbleTreeSpheres.IsAttachedTree`: a `BubbleTreeSpheres` is an attached tree with root value
  `p` for a gap `η` when it is balanced for `η`, its ghost levels are stable, its spheres are
  attached, and its root sphere takes the value `p` at `∞`.
* `BubbleTreeLevels.exists_bubbleTreeSpheres`: a `BubbleTreeLevels` whose mass is the sum of the
  areas of the maps of its levels extends to a `BubbleTreeSpheres`.
* `IsBubbleTree.exists_eq_sum_energy_of_tendsto`: the mass of a tree is the sum of the energies
  of the spheres of its levels, as a `BubbleTreeSpheres` that is `BubbleTreeLevels.IsBalanced`
  for the mass gap.
* `IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric`: the same
  for trees of solutions for Floer data at parameters in a compact window, about a point `c₀`,
  with a mass gap below a threshold that depends only on the data; it asks only for the
  hypotheses at the root.
* `IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`: the level hypotheses
  `IsNeckRootProperty` for such data and a mass gap below that threshold, for the roots that are
  `IsConvergentRoot c₀`: eventually positive converging scales and centres tending to `c₀`; the
  previous theorem is proved from it.
* `IsNondegenerate.exists_pos_forall_isSmallNeck_parametric`: for such data, a mass gap `η` and
  a threshold `δ`, with `η` below both `δ` and the threshold of the previous theorem, the bounds of
  `IsSmallNeck` with threshold `δ` at each bubbling point of a level whose root is an
  `IsConvergentRoot` for `c₀`.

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
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_tendsto`, handed to the children by
`TauCeti.SmoothTwoForm.IsBubbleLevel.isConvergentRoot`, and the integrability and the
convergence of the energy densities at the levels below the root come as in the proof of
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_parametric` (both in
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`). The
vanishing of the neck energy between a level and a child level is
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`), with the
three bounds of `TauCeti.SmoothTwoForm.IsSmallNeck` from
`TauCeti.SmoothTwoForm.IsBubbleLevel.isSmallNeck_of_tendstoLocallyUniformlyOn`. The annuli of the
bound `annulus` eventually lie in the domain `Ω` of the maps since the composed centres tend to
`c₀ ∈ Ω` and the composed scales tend to `0`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_forall_mem_of_isConvergentRoot`, in
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`).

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

open SymplecticGeometry (IsConvergentRoot complexCurveOrientation)

namespace TauCeti.SmoothTwoForm

section Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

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
  have hκ := h.eventually_mul_pos hε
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

/-- **A finite family of levels of a bubble tree, with their places in the tree.** For maps `uₙ`
with the energies of the data `Ks`, `Kt`, the almost complex structure `J₀` and the embedding
`e`, a property `P` of roots, a root `(s₀, ε₀, w₀)` and a mass `m`, this is:

* a finite type `ι` of levels with an index `root`, and for each `i : ι` the parameters
  `s i`, `ε i`, `w i`, `ε' i`, `s' i`, `Z i`, `v i`, `q i`, `m' i`, `a i` of a level
  `IsBubbleLevel … u (s i) (ε i) (w i) …` whose root `(s i, ε i, w i)` has `P`, and a mass
  `mass i`;
* the level `root` is at the root `(s₀, ε₀, w₀)` and has mass `m`;
* a parent map `parent : ι → Option ι`, which is `none` exactly at `root`: a level `i` with
  `parent i = some j` is a child of `j`, its rescaling has the composed centres
  `s j + ε j • s' j` and scales `ε j * ε' j` of `j`, and its mass is `m' j (w i)`;
* the map `w` is a bijection from the children of each level `j` onto its bubbling points
  `Z j`, and no level is its own ancestor, so that every level of the tree is listed exactly
  once.

The finite type of levels, the root, the parent map and the points `w` form the rooted tree of
levels `SymplecticGeometry.Floer.BubbleLevelTree w₀` that this structure extends.

`BubbleTreeLevels.exists_parent` and `BubbleTreeLevels.exists_child` restate this as the parent of
each level other than `root` and the child at each bubbling point.

The theorem `IsBubbleTree.exists_eq_sum_integral_of_tendsto` gives such a family for a bubble
tree of mass `m`, and `BubbleTreeSpheres` adds the spheres of the levels. -/
structure BubbleTreeLevels (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (u : ℕ → ℝ × ℝ → M)
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop) (s₀ : ℕ → ℝ × ℝ) (ε₀ : ℕ → ℝ) (w₀ : ℝ × ℝ)
    (m : ℝ) extends SymplecticGeometry.Floer.BubbleLevelTree w₀ where
  /-- The centres of the rescaling in which a level is found. -/
  s : ι → ℕ → ℝ × ℝ
  /-- The scales of the rescaling in which a level is found. -/
  ε : ι → ℕ → ℝ
  /-- The scales of a level, relative to its rescaling. -/
  ε' : ι → ℕ → ℝ
  /-- The centres of a level, relative to its rescaling. -/
  s' : ι → ℕ → ℝ × ℝ
  /-- The bubbling points of a level. -/
  Z : ι → Finset (ℝ × ℝ)
  /-- The map of a level. -/
  v : ι → ℝ × ℝ → M
  /-- The limit at infinity of the map of a level. -/
  q : ι → M
  /-- The masses at the bubbling points of a level. -/
  m' : ι → ℝ × ℝ → ℝ
  /-- The normalisation of a level. -/
  a : ι → ℝ
  /-- The mass of a level. -/
  mass : ι → ℝ
  /-- Each index is a level of a bubble tree of the maps `u`. -/
  isBubbleLevel (i : ι) : IsBubbleLevel ω Ks Kt J₀ e u (s i) (ε i) (w i) (ε' i) (s' i) (Z i)
    (v i) (q i) (m' i) (a i)
  /-- The root of each level has the property `P`. -/
  prop (i : ι) : P (s i) (ε i) (w i)
  /-- The level `root` has the centres of the root of the tree. -/
  s_root : s root = s₀
  /-- The level `root` has the scales of the root of the tree. -/
  ε_root : ε root = ε₀
  /-- The level `root` has the mass of the tree. -/
  mass_root : mass root = m
  /-- A child is found at one of the bubbling points of its parent. -/
  mapsTo_w (j : ι) : MapsTo w {i | parent i = Option.some j} (Z j)
  /-- Each bubbling point of a level has a child found at it. -/
  surjOn_w (j : ι) : SurjOn w {i | parent i = Option.some j} (Z j)
  /-- A child has the composed centres of its parent. -/
  s_eq_of_parent_eq_some {i j : ι} : parent i = Option.some j →
    s i = fun n ↦ s j n + ε j n • s' j n
  /-- A child has the composed scales of its parent. -/
  ε_eq_of_parent_eq_some {i j : ι} : parent i = Option.some j → ε i = fun n ↦ ε j n * ε' j n
  /-- A child has the mass of the bubbling point of its parent at which it is found. -/
  mass_eq_of_parent_eq_some {i j : ι} : parent i = Option.some j → mass i = m' j (w i)

attribute [simp] BubbleTreeLevels.s_root BubbleTreeLevels.ε_root BubbleTreeLevels.mass_root

namespace BubbleTreeLevels

variable {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
  (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- The children of a level are its bubbling points, each once: `w` maps the levels whose parent
is `j` bijectively onto `Z j`. -/
theorem bijOn_w (j : L.ι) : BijOn L.w {i | L.parent i = Option.some j} (L.Z j) :=
  ⟨L.mapsTo_w j, L.injOn_w j, L.surjOn_w j⟩

/-- Every level other than `root` is the child of a level at one of its bubbling points, in the
composed rescaling of that level and with the mass of that bubbling point. -/
theorem exists_parent (i : L.ι) (hi : i ≠ L.root) : ∃ j, L.w i ∈ L.Z j ∧
    L.s i = (fun n ↦ L.s j n + L.ε j n • L.s' j n) ∧ L.ε i = (fun n ↦ L.ε j n * L.ε' j n) ∧
    L.mass i = L.m' j (L.w i) := by
  obtain ⟨j, hj⟩ := L.exists_parent_eq_some hi
  exact ⟨j, L.mapsTo_w j hj, L.s_eq_of_parent_eq_some hj, L.ε_eq_of_parent_eq_some hj,
    L.mass_eq_of_parent_eq_some hj⟩

/-- Every bubbling point of a level has a child among the levels: a level other than `root`
found at that point, in the composed rescaling of the parent, with the mass of that point. -/
theorem exists_child (j : L.ι) (z : ℝ × ℝ) (hz : z ∈ L.Z j) : ∃ i ≠ L.root, L.w i = z ∧
    L.s i = (fun n ↦ L.s j n + L.ε j n • L.s' j n) ∧ L.ε i = (fun n ↦ L.ε j n * L.ε' j n) ∧
    L.mass i = L.m' j z := by
  obtain ⟨i, hi, rfl⟩ := L.surjOn_w j hz
  refine ⟨i, fun h ↦ ?_, rfl, L.s_eq_of_parent_eq_some hi, L.ε_eq_of_parent_eq_some hi,
    L.mass_eq_of_parent_eq_some hi⟩
  simp [h] at hi

/-- A level has as many children as bubbling points: `w` maps its children bijectively onto
`Z j` (`bijOn_w`). -/
theorem natCard_subtype_parent_eq_some (j : L.ι) :
    Nat.card {i // L.parent i = Option.some j} = (L.Z j).card :=
  (Nat.card_congr (L.bijOn_w j).equiv).trans (by simp)

/-- **The root level.** The level `root` is a level of the rescaling of the tree, with centres
`s₀` and scales `ε₀`, at the point `w₀`. -/
theorem isBubbleLevel_root : IsBubbleLevel ω Ks Kt J₀ e u s₀ ε₀ w₀ (L.ε' L.root) (L.s' L.root)
    (L.Z L.root) (L.v L.root) (L.q L.root) (L.m' L.root) (L.a L.root) := by
  have h := L.isBubbleLevel L.root
  rwa [L.s_root, L.ε_root, L.w_root] at h

/-- **The scales of every level are eventually positive** when those of the root are: the scales
of a child are those of its parent times its relative scales, which tend to `0` from above
(`IsBubbleLevel.eventually_mul_pos`), so this follows by induction from the root, an ancestor of
every level (`SymplecticGeometry.Floer.BubbleLevelTree.isAncestor_root`). -/
theorem eventually_ε_pos (h₀ : ∀ᶠ k in atTop, 0 < ε₀ k) (i : L.ι) :
    ∀ᶠ k in atTop, 0 < L.ε i k := by
  induction L.isAncestor_root i using TauCeti.IsAncestor.tail_induction_on with
  | refl => simpa using h₀
  | tail _ hc ih =>
    rw [L.ε_eq_of_parent_eq_some hc]
    exact (L.isBubbleLevel _).eventually_mul_pos ih

end BubbleTreeLevels

/-- **The masses of a family of levels for a mass gap `η`.** For each level of `L`, the masses of
its bubbling points lie between `η` and the mass of the level minus `η`, the mass of the level is
the area of its map plus the masses of its bubbling points, and its normalisation `L.a i` is
positive and at least the mass of the level minus `η`. -/
structure BubbleTreeLevels.IsBalanced {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    (η : ℝ) : Prop where
  /-- The mass of each bubbling point of a level is at least `η`, and at most the mass of the
  level minus `η`. -/
  gap (i : L.ι) : ∀ z ∈ L.Z i, η ≤ L.m' i z ∧ L.m' i z + η ≤ L.mass i
  /-- The mass of each level is the area of its map plus the masses of its bubbling points. -/
  mass_eq (i : L.ι) : L.mass i =
    (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (L.v i) y) + ∑ z ∈ L.Z i, L.m' i z
  /-- The normalisation of each level is positive, and keeps the mass of the level up to `η`. -/
  unit (i : L.ι) : 0 < L.a i ∧ L.mass i ≤ L.a i + η

/-- **The stability of the ghost levels of a family of levels.** Each level of `L` whose map is
constant, a ghost level, has at least two bubbling points, so that its sphere, with the point at
infinity, has at least three special points. -/
def BubbleTreeLevels.IsStable {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) :
    Prop :=
  ∀ i, (∀ y y', L.v i y = L.v i y') → 2 ≤ (L.Z i).card

/-- The ghost levels of a family of levels are stable when each of its levels with a constant map
has at least two bubbling points. -/
theorem BubbleTreeLevels.isStable_iff {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} {L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} :
    L.IsStable ↔ ∀ i, (∀ y y', L.v i y = L.v i y') → 2 ≤ (L.Z i).card :=
  (Iff.rfl)

/-- A ghost level of a family of levels with stable ghost levels has at least two bubbling
points. -/
theorem BubbleTreeLevels.IsStable.two_le_card {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} {L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m}
    (hL : L.IsStable) (i : L.ι) (hv : ∀ y y', L.v i y = L.v i y') : 2 ≤ (L.Z i).card :=
  isStable_iff.1 hL i hv

/-- **No energy is lost on the necks of a bubble tree.** Let `P` be a property of the roots
`(sₙ, εₙ, w₀)` of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀` with the level hypotheses `hP` of
`IsNeckRootProperty`: the scales of a root with `P` are eventually positive, and at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, with composed scales
`κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`, the root `(cₙ, κₙ, z)` of the child at
every `z ∈ Z` has `P`, the energy densities are eventually integrable and almost everywhere
nonnegative on the balls of radius `κₙ r` about `cₙ + κₙ z` for small `r > 0`, the rescaled
energy densities converge off `Z` to the area density of the map `v` of the level, and the neck
between the level and every child level at `z ∈ Z` that keeps the mass `m' z` up to `η` carries
vanishing energy (`IsNegligibleNeck`). Let a bubble tree of mass `m` have a root with `P`, at
which the mass `m` concentrates at `w₀` (`hg`, `hconc`, `hloc₀`), and such that the neck between
the rescaling and every level at the root that keeps the mass `m` up to `η` carries vanishing
energy, as in `IsBubbleLevel.eq_integral_add_sum_of_tendsto` (`hneck₀`).

Then there is a `BubbleTreeLevels` `L` for `P`, the root `(s, ε, w₀)` and the mass `m`:
finitely many levels of the data, each with a root that has `P`, a mass `L.mass i` and its place
in the tree, the level `L.root` at the root `(s, ε, w₀)` with mass `m`, every other level `i`
a child of the level `j` with `L.parent i = some j` at one of its bubbling points, with the mass
of that point, and exactly one child listed at each bubbling point of each level.
Moreover, `m` is the sum of the areas of the maps of the levels, and `L` is
`BubbleTreeLevels.IsBalanced` for `η`: the masses `L.m' i z` of the bubbling points of each level
lie between `η` and `L.mass i - η`, the mass of each level is the area of its map plus the
masses of its bubbling points, and the normalisation `L.a i` of each level is positive with
`L.mass i ≤ L.a i + η`, as the field `unit` of `IsBubbleTree.intro` gives at every level.

At a child tree, the concentration of the mass is the field `tendsto_setIntegral_ball` of the
parent level (`IsBubbleLevel.tendsto_setIntegral_ball_sdiff`). The hypotheses of
`IsBubbleRootProperty` that `hP` extends are those of `IsBubbleTree.isBubbleTreeNeck_of_imp`.
None of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` is taken
directly: `hneck₀` and the field `neck` of `hP` are the vanishing of the neck energy in the form
that `IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`
derives from them. Like the bound `IsSmallNeck.annulus` that theorem uses, they are asked only
of levels whose unit disc keeps the mass up to `η`, as every level of a bubble tree does (the
field `unit` of `IsBubbleTree.intro`): for a level that misses a bubble of the tree, the neck
contains that bubble, and its energy does not vanish. -/
theorem IsBubbleTree.exists_eq_sum_integral_of_tendsto {η m : ℝ}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} (hP : IsNeckRootProperty ω Ks Kt J₀ e η u P)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hPr : P s ε w₀)
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc₀ : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck₀ : IsNegligibleNeck ω Ks Kt J₀ e η u s ε w₀ m) :
    ∃ L : BubbleTreeLevels ω Ks Kt J₀ e u P s ε w₀ m, L.IsBalanced η ∧
      m = ∑ i, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (L.v i) y := by
  induction h generalizing g with
  | @intro s ε w₀ m ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    -- The identity at the top level, whose unit disc keeps the mass up to `η`.
    have hm := hlevel.eq_integral_add_sum_of_tendsto (hP.pos hPr) hg hconc hloc₀
      (hneck₀.eventually_lt hlevel hunit.2) (hP.dens hlevel hPr)
    -- The identity at each child tree, with the concentration given by the level.
    have hsub (z : Z) := ih z.val z.prop (hP.child hlevel hPr z.val z.prop)
      (tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos hlevel.integrable.integrableOn)
      (hlevel.tendsto_setIntegral_ball_sdiff z.prop) (hP.loc hlevel hPr z.val z.prop)
      (hP.neck hlevel hPr z.val z.prop)
    choose L hL hsum using hsub
    -- The parent map of the tree: the top level has none, the top level of the child tree at
    -- `z` has the top level as parent, and any other level of a child tree keeps its parent
    -- there. Only the two facts below about it are used.
    obtain ⟨par, hnone, hpar⟩ :
        ∃ par : Option (Σ z : Z, (L z).ι) → Option (Option (Σ z : Z, (L z).ι)),
          (∀ a, par a = none ↔ a = none) ∧ ∀ a b, par a = Option.some b ↔
            (b = none ∧ ∃ z, a = Option.some ⟨z, (L z).root⟩) ∨
              ∃ z j k, (L z).parent j = Option.some k ∧ a = Option.some ⟨z, j⟩ ∧
                b = Option.some ⟨z, k⟩ := by
      refine ⟨fun i ↦ i.elim none fun j ↦ Option.some (((L j.1).parent j.2).map (Sigma.mk j.1)),
        by rintro (_ | ⟨z, j⟩) <;> simp, ?_⟩
      rintro (_ | ⟨z, j⟩) b
      · simp
      constructor
      · intro h
        cases hk : (L z).parent j with
        | none =>
          exact Or.inl ⟨by simpa [hk] using h.symm, z, by rw [((L z).parent_eq_none_iff j).1 hk]⟩
        | some k => exact Or.inr ⟨z, j, k, hk, rfl, by simpa [hk] using h.symm⟩
      · rintro (⟨rfl, z', h⟩ | ⟨z', j', k, hk, h, rfl⟩) <;> cases h
        · simp
        · simp [hk]
    -- The levels of the tree: the top level, and those of the child trees.
    refine ⟨{
        ι := Option (Σ z : Z, (L z).ι)
        root := none
        s := fun i ↦ i.elim s fun j ↦ (L j.1).s j.2
        ε := fun i ↦ i.elim ε fun j ↦ (L j.1).ε j.2
        w := fun i ↦ i.elim w₀ fun j ↦ (L j.1).w j.2
        ε' := fun i ↦ i.elim ε' fun j ↦ (L j.1).ε' j.2
        s' := fun i ↦ i.elim s' fun j ↦ (L j.1).s' j.2
        Z := fun i ↦ i.elim Z fun j ↦ (L j.1).Z j.2
        v := fun i ↦ i.elim v fun j ↦ (L j.1).v j.2
        q := fun i ↦ i.elim q fun j ↦ (L j.1).q j.2
        m' := fun i ↦ i.elim m' fun j ↦ (L j.1).m' j.2
        a := fun i ↦ i.elim a fun j ↦ (L j.1).a j.2
        mass := fun i ↦ i.elim m fun j ↦ (L j.1).mass j.2
        isBubbleLevel := fun i ↦ match i with
          | none => hlevel
          | Option.some ⟨z, j⟩ => (L z).isBubbleLevel j
        prop := fun i ↦ match i with
          | none => hPr
          | Option.some ⟨z, j⟩ => (L z).prop j
        s_root := rfl
        ε_root := rfl
        w_root := rfl
        mass_root := rfl
        parent := par
        parent_eq_none_iff := hnone
        injOn_w := ?injOn_w
        mapsTo_w := ?mapsTo_w
        surjOn_w := ?surjOn_w
        s_eq_of_parent_eq_some := ?s_eq
        ε_eq_of_parent_eq_some := ?ε_eq
        mass_eq_of_parent_eq_some := ?mass_eq
        wellFounded_parent := ?wf }, ⟨?gap, ?mass, ?unit⟩, ?sum⟩
    -- The children of the top level are the top levels of the child trees, one at each bubbling
    -- point, and the children of a level of a child tree are its children there.
    case mapsTo_w =>
      intro j a ha
      obtain ⟨rfl, z, rfl⟩ | ⟨z, i, k, hk, rfl, rfl⟩ := (hpar a j).1 ha
      · simp
      · exact (L z).mapsTo_w k hk
    case injOn_w =>
      intro j a ha a' ha' hw
      obtain ⟨rfl, z, rfl⟩ | ⟨z, i, k, hk, rfl, rfl⟩ := (hpar a j).1 ha <;>
        obtain ⟨h, z', rfl⟩ | ⟨z', i', k', hk', rfl, h⟩ := (hpar a' _).1 ha'
      · obtain rfl : z = z' := Subtype.ext (by simpa using hw)
        rfl
      · cases h
      · cases h
      · cases h
        rw [(L z).injOn_w k hk hk' hw]
    case surjOn_w =>
      rintro (_ | ⟨z, k⟩) x hx
      · exact ⟨Option.some ⟨⟨x, hx⟩, (L ⟨x, hx⟩).root⟩, (hpar _ _).2 (Or.inl ⟨rfl, _, rfl⟩),
          by simp⟩
      · obtain ⟨i, hi, rfl⟩ := (L z).surjOn_w k hx
        exact ⟨Option.some ⟨z, i⟩, (hpar _ _).2 (Or.inr ⟨z, i, k, hi, rfl, rfl⟩), rfl⟩
    case s_eq =>
      -- The parent of the top level of a child tree is the top level, and the parent of another
      -- level of a child tree is its parent in that child tree.
      intro a b h
      obtain ⟨rfl, z, rfl⟩ | ⟨z, j, k, hk, rfl, rfl⟩ := (hpar a b).1 h
      · simp
      · simpa using (L z).s_eq_of_parent_eq_some hk
    case ε_eq =>
      intro a b h
      obtain ⟨rfl, z, rfl⟩ | ⟨z, j, k, hk, rfl, rfl⟩ := (hpar a b).1 h
      · simp
      · simpa using (L z).ε_eq_of_parent_eq_some hk
    case mass_eq =>
      intro a b h
      obtain ⟨rfl, z, rfl⟩ | ⟨z, j, k, hk, rfl, rfl⟩ := (hpar a b).1 h
      · simp
      · simpa using (L z).mass_eq_of_parent_eq_some hk
    case wf =>
      -- Each level of a child tree is accessible, since the inclusion of that child tree is a
      -- fibration for the parent relations, and so is the top level, whose children are levels
      -- of the child trees.
      have hacc (z : Z) (j : (L z).ι) :
          Acc (fun a b ↦ par a = Option.some b) (Option.some ⟨z, j⟩) := by
        have fib : Relation.Fibration (fun i k ↦ (L z).parent i = Option.some k)
            (fun a b ↦ par a = Option.some b) fun i ↦ Option.some ⟨z, i⟩ := by
          intro k a ha
          obtain ⟨h, -⟩ | ⟨z', i, k', hk, rfl, h⟩ := (hpar a _).1 ha
          · cases h
          · cases h
            exact ⟨i, hk, rfl⟩
        exact ((L z).wellFounded_parent.apply j).of_fibration _ fib
      refine ⟨?_⟩
      rintro (_ | ⟨z, j⟩)
      · refine ⟨_, fun a ha ↦ ?_⟩
        obtain ⟨-, z, rfl⟩ | ⟨z, i, k, -, -, h⟩ := (hpar a none).1 ha
        · exact hacc z _
        · cases h
      · exact hacc z j
    case gap =>
      rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact hmass
      · exact (hL z).gap j
    case mass =>
      rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact hm
      · exact (hL z).mass_eq j
    case unit =>
      rintro (_ | ⟨z, j⟩) <;> simp only [Option.elim_none, Option.elim_some]
      · exact hunit
      · exact (hL z).unit j
    case sum =>
      rw [Fintype.sum_option, Fintype.sum_sigma, hm]
      simp only [Option.elim_none, Option.elim_some]
      rw [← Finset.sum_coe_sort Z]
      exact congrArg _ (Finset.sum_congr rfl fun z _ ↦ hsum z)


attribute [local instance] Complex.finrank_real_complex_fact in
/-- **A finite family of levels of a bubble tree whose spheres carry its mass.** For maps `uₙ`
with the energies of the data `Ks`, `Kt`, the almost complex structure `J₀` and the embedding
`e`, a property `P` of roots, a root `(s₀, ε₀, w₀)` and a mass `m`, this is a
`BubbleTreeLevels` for these data, that is, finitely many levels whose roots have `P`, each with
its mass, its place in the tree and the child at each of its bubbling points, together with:

* for each level, its sphere: the map of the Riemann sphere `OnePoint ℂ` that is `v i` on the
  plane, read in the real coordinates `Complex.equivRealProdCLM`, and `q i` at `∞`, smooth and
  pseudoholomorphic for `J₀`;
* the mass `m` is the sum of the energies `TauCeti.SmoothTwoForm.energy` of these spheres.

The theorems `IsBubbleTree.exists_eq_sum_energy_of_tendsto` and
`IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric` give such a
family for a bubble tree of mass `m`, and
`IsNondegenerate.exists_pos_forall_exists_isStable_of_isBubbleTree_parametric` (in
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/GhostLevel.lean`) gives one with at
least two bubbling points at each ghost level. -/
structure BubbleTreeSpheres (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (u : ℕ → ℝ × ℝ → M)
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop) (s₀ : ℕ → ℝ × ℝ) (ε₀ : ℕ → ℝ) (w₀ : ℝ × ℝ)
    (m : ℝ) extends BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m where
  /-- The sphere of a level. -/
  sphere : ι → OnePoint ℂ → M
  /-- On the plane, the sphere of a level is its map, in real coordinates. -/
  sphere_coe (i : ι) (z : ℂ) : sphere i z = v i (equivRealProdCLM z)
  /-- At `∞`, the sphere of a level is the limit of its map. -/
  sphere_infty (i : ι) : sphere i ∞ = q i
  /-- The sphere of a level is smooth. -/
  contMDiff_sphere (i : ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (sphere i)
  /-- The sphere of a level is pseudoholomorphic for `J₀`. -/
  isPseudoholomorphic_sphere (i : ι) :
    IsPseudoholomorphic OnePoint.almostComplexStructure J₀
      (sphere i)
  /-- The mass is the sum of the energies of the spheres. -/
  eq_sum_energy : m = ∑ i, ω.energy J₀
    OnePoint.almostComplexStructure
    (complexCurveOrientation ℂ (OnePoint ℂ)) (sphere i)

attribute [simp] BubbleTreeSpheres.sphere_coe BubbleTreeSpheres.sphere_infty

/-- **The energy of the sphere of a level.** The energy `TauCeti.SmoothTwoForm.energy` of the
sphere of each level of a `BubbleTreeSpheres` is the area `∫ ω(∂ₛv, ∂ₜv)` of the map of that
level. -/
theorem BubbleTreeSpheres.energy_sphere {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    (i : T.ι) :
    ω.energy J₀ OnePoint.almostComplexStructure
        (complexCurveOrientation ℂ (OnePoint ℂ)) (T.sphere i) =
      ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (T.v i) y := by
  simp only [floerEnergyDensity_zero]
  exact energy_eq_integral_eval₂_of_forall_eq (T.contMDiff_sphere i)
    (T.isPseudoholomorphic_sphere i) (T.sphere_coe i)

/-- **A level with a constant sphere has at least two children**, if its map, when constant, has
at least two bubbling points, as `BubbleTreeLevels.IsBalanced.isStable`
gives for positive masses. The sphere of a level is its map on the plane (`sphere_coe`), and a
level has as many children as bubbling points
(`BubbleTreeLevels.natCard_subtype_parent_eq_some`). `BubbleTreeSpheres.isStable_sphere` gives
this at every level at once. -/
theorem BubbleTreeSpheres.two_le_natCard_of_sphere_eq
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (i : T.ι)
    (hT : (∀ y y', T.v i y = T.v i y') → 2 ≤ (T.Z i).card)
    (hi : ∀ z z', T.sphere i z = T.sphere i z') :
    2 ≤ Nat.card {j // T.parent j = Option.some i} := by
  rw [T.natCard_subtype_parent_eq_some]
  refine hT fun y y' ↦ ?_
  simpa using hi (equivRealProdCLM.symm y) (equivRealProdCLM.symm y')

/-- **Stable ghost levels make stable spheres**: if each level of `T` whose map is constant has
at least two bubbling points (`BubbleTreeLevels.IsStable`), then each level whose sphere is
constant has at least two children, so the spheres of `T` are stable on its tree of levels
(`SymplecticGeometry.Floer.BubbleLevelTree.IsStable`). With the tree
`T.toBubbleLevelTree.recenter 0`, whose levels and parent map are those of `T`, this is the clause
`isStable` of the field `isStablePseudoholomorphic` of `SymplecticGeometry.Floer.BubblingLimit`. -/
theorem BubbleTreeSpheres.isStable_sphere
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (hT : T.toBubbleTreeLevels.IsStable) :
    T.toBubbleLevelTree.IsStable T.sphere :=
  ⟨fun i ↦ T.two_le_natCard_of_sphere_eq i (hT.two_le_card i)⟩

/-- **A balanced, stable tree of attached spheres.** For a gap `η`, a `BubbleTreeSpheres` `T` is
balanced, stable and attached when it is balanced for `η` (`BubbleTreeLevels.IsBalanced`), its
ghost levels are stable (`BubbleTreeLevels.IsStable`), and its spheres are attached at the nodes of
its tree (`SymplecticGeometry.Floer.BubbleLevelTree.IsAttached`). Both
`BubbleTreeSpheres.IsBubblingTree` and `BubbleTreeSpheres.IsAttachedTree` extend it. -/
@[mk_iff]
structure BubbleTreeSpheres.IsBalancedStableAttached
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (η : ℝ) : Prop where
  /-- The tree is balanced for the gap `η`. -/
  isBalanced : T.IsBalanced η
  /-- Each ghost level of the tree has at least two bubbling points. -/
  isStable : T.IsStable
  /-- The spheres of the tree are attached at the nodes of its tree. -/
  isAttached : T.IsAttached T.sphere

/-- **A tree of spheres at a bubbling point of a limit map.** For a gap `η` and a map
`v : ℝ × ℝ → M`, a `BubbleTreeSpheres` `T` with root point `w₀` is a bubbling tree of `v` when
it is balanced for `η`, its ghost levels are stable and its spheres are attached
(`BubbleTreeSpheres.IsBalancedStableAttached`), and `v y` tends to the value at `∞` of its root
sphere as `y → w₀`, `y ≠ w₀`. -/
@[mk_iff]
structure BubbleTreeSpheres.IsBubblingTree {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    (η : ℝ) (v : ℝ × ℝ → M) : Prop extends T.IsBalancedStableAttached η where
  /-- The map `v` tends at the root point `w₀` to the value at `∞` of the root sphere. -/
  tendsto : Tendsto v (𝓝[≠] w₀) (𝓝 (T.sphere T.root ∞))

/-- **An attached tree of spheres with a given root value.** For a gap `η` and a point `p` of
`M`, a `BubbleTreeSpheres` `T` is an attached tree with root value `p` when it is balanced for
`η`, its ghost levels are stable and its spheres are attached
(`BubbleTreeSpheres.IsBalancedStableAttached`), and its root sphere takes the value `p` at `∞`. -/
@[mk_iff]
structure BubbleTreeSpheres.IsAttachedTree {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ} (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    (η : ℝ) (p : M) : Prop extends T.IsBalancedStableAttached η where
  /-- The root sphere takes the value `p` at `∞`. -/
  sphere_root_infty : T.sphere T.root ∞ = p

/-- A bubbling tree of a map `v` is an attached tree whose root value is the value at `∞` of its
root sphere. -/
theorem BubbleTreeSpheres.IsBubblingTree.isAttachedTree
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
    {T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {η : ℝ} {v : ℝ × ℝ → M}
    (h : T.IsBubblingTree η v) : T.IsAttachedTree η (T.sphere T.root ∞) :=
  ⟨h.toIsBalancedStableAttached, rfl⟩

/-- **The spheres of a family of levels.** If the mass `m` of a `BubbleTreeLevels` `L` is the
sum of the areas `∫ ω(∂ₛv, ∂ₜv)` of the maps `L.v i` of its levels, then `L` extends to a
`BubbleTreeSpheres`. -/
theorem BubbleTreeLevels.exists_bubbleTreeSpheres [FiniteDimensional ℝ E] [I.Boundaryless]
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m : ℝ}
    (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    (hm : m = ∑ i, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (L.v i) y) :
    ∃ T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m, T.toBubbleTreeLevels = L := by
  choose V hVv hVq hV hVh hE using fun i ↦
    (L.isBubbleLevel i).exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq
  exact ⟨{
      toBubbleTreeLevels := L, sphere := V, sphere_coe := hVv, sphere_infty := hVq,
      contMDiff_sphere := hV, isPseudoholomorphic_sphere := hVh,
      eq_sum_energy := hm.trans (Finset.sum_congr rfl fun i _ ↦ (hE i).symm) }, rfl⟩

/-- **No energy is lost on the necks of a bubble tree, with the spheres of its levels.** Under
the hypotheses of `IsBubbleTree.exists_eq_sum_integral_of_tendsto`, there is a
`BubbleTreeSpheres` for `P`, the root `(s, ε, w₀)` and the mass `m` of the tree: finitely many
levels of the data, indexed by a finite type `ι`, each with a root that has `P` and with its
mass, its place in the tree and the child at each of its bubbling points recorded as there,
whose spheres `sphere i` have energies `TauCeti.SmoothTwoForm.energy` summing to `m`. The
sphere `sphere i` of a level of map `v i` and limit `q i` at infinity is the smooth
pseudoholomorphic map of the Riemann sphere `OnePoint ℂ` that is `v i` on the plane, read in the
real coordinates `Complex.equivRealProdCLM`, and `q i` at `∞`
(`IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`). As there, this family
is `BubbleTreeLevels.IsBalanced` for `η`: the masses of the bubbling points of each level lie
between `η` and the mass of the level minus `η`, the mass of each level is the area of its map
plus the masses of its bubbling points, and the normalisation of each level is positive and at
least its mass minus `η`.

The statement takes the soft-rescaling hypotheses that
`IsBubbleTree.exists_eq_sum_integral_of_tendsto` takes. -/
theorem IsBubbleTree.exists_eq_sum_energy_of_tendsto [FiniteDimensional ℝ E] [I.Boundaryless]
    {η m : ℝ}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} (hP : IsNeckRootProperty ω Ks Kt J₀ e η u P)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hPr : P s ε w₀)
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hconc : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + g r)))
    (hloc₀ : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (s n + ε n • w₀) (ε n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • w₀) (ε n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hneck₀ : IsNegligibleNeck ω Ks Kt J₀ e η u s ε w₀ m) :
    ∃ T : BubbleTreeSpheres ω Ks Kt J₀ e u P s ε w₀ m, T.IsBalanced η := by
  obtain ⟨L, hL, hm⟩ := h.exists_eq_sum_integral_of_tendsto hP hPr hg hconc hloc₀ hneck₀
  obtain ⟨T, rfl⟩ := L.exists_bubbleTreeSpheres hm
  exact ⟨T, hL⟩

end Tree

section Parametric

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The level hypotheses of the necks, for solutions for data at parameters in a compact
window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame over a window `C × D` of
parameters and domain points, with `C` and `D` compact (`IsNondegenerate.IsUniformFloerData`).
Then there is `δ₀ > 0`, depending only on the data, with the following property. Let `uₙ` be maps
that, for all large `n`, are `C³` on an open set `Ω ⊆ D` and solve the Floer equation there for
the data at parameters `pₙ → p₀`, eventually in `C`, with energy densities eventually integrable
on `Ω`, and let `c₀ ∈ Ω`. Then for every mass gap `η < δ₀`, the property `IsConvergentRoot c₀` of
a root `(sₙ, εₙ, w₀)`, that its scales are eventually positive and converge and that
`sₙ + εₙ w₀ → c₀`, satisfies `IsNeckRootProperty`.

At a level whose root has this property, the composed scales tend to `0⁺` and the composed
centres to `c₀` (`IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`), so the balls about them
eventually lie in `Ω`, where the energy densities are integrable and, by the taming of the data,
nonnegative. The vanishing of the neck energy below a level comes from
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`, for
the threshold `δ₀`, with the bounds `outer`, `annulus` and `inner` of `IsSmallNeck` proved at each
pair of levels, and the annuli of the bound `annulus` eventually in `Ω`. -/
theorem IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Function.Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hD : IsCompact D) {c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃η : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄, η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      IsNeckRootProperty ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u
        (IsConvergentRoot c₀) := by
  obtain ⟨δ₀, hδ₀, hneckF⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric he he_inj hC hD
      hF
  refine ⟨δ₀, hδ₀, fun J₀ p p₀ u Ω η c₀ hη hp hpC hΩ hΩD hc₀ hu hfl hint ↦ ?_⟩
  have hU : Ω ∈ 𝓝 c₀ := hΩ.mem_nhds hc₀
  have hW : W ∈ 𝓝 (p₀, c₀) :=
    hF.isOpen.mem_nhds (hF.prod_subset ⟨hC.isClosed.mem_of_tendsto hp hpC, hΩD hc₀⟩)
  have hJt : ∀ᶠ n in atTop, ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J (p n) y x) :=
    hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x
  -- The hypotheses at the levels below the root, as in `IsBubbleTree.isBubbleTreeNeck_of_tendsto`
  -- and `IsBubbleTree.isBubbleTreeNeck_of_parametric`. At a level whose root is an
  -- `IsConvergentRoot` for `c₀`, the composed scales tend to `0⁺` and the composed centres tend
  -- to `c₀` (`IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`).
  have hball ⦃c : ℕ → ℝ × ℝ⦄ ⦃κ : ℕ → ℝ⦄ (hc : Tendsto c atTop (𝓝 c₀))
      (hκ : Tendsto κ atTop (𝓝 0)) (z : ℝ × ℝ) (r : ℝ) :=
    eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hU hJt hfl hint hc hκ z r
  have hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsConvergentRoot c₀ s ε w₀ → ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP z _ ↦ .of_forall fun r ↦
      have hκc := hl.tendsto_mul_scale_and_tendsto_add_smul hP
      hball hκc.2 (tendsto_nhds_of_tendsto_nhdsWithin hκc.1) z r
  have hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsConvergentRoot c₀ s ε w₀ → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)) :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ .of_forall
      (hl.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot hω hU hJt hfl hint
        hP)
  have hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsConvergentRoot c₀ s ε w₀ → TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ :=
    fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
      have hκc := hl.tendsto_mul_scale_and_tendsto_add_smul hP
      hl.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp hκc.2
        (tendsto_nhds_of_tendsto_nhdsWithin hκc.1) isCompact_univ hW
        (fun x _ ↦ (hF.contDiffOn_hamiltonianVectorField_s x).continuousOn)
        (fun x _ ↦ (hF.contDiffOn_hamiltonianVectorField_t x).continuousOn)
        (MDifferentiable.continuous he).continuousOn he_inj.injOn hU
        (hu.mono fun _ hn ↦ hn.mdifferentiableOn (by norm_num))
        (.of_forall fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _)
  -- The level hypotheses for `IsConvergentRoot c₀`, with the vanishing of the neck energy below
  -- the root.
  have hB : IsBubbleRootProperty ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u
      (IsConvergentRoot c₀) :=
    { pos := fun _ _ _ hP ↦ hP.eventually_pos
      child := fun _ _ _ _ _ _ _ _ _ _ hl hP z _ ↦ hl.isConvergentRoot hP z
      loc := hloc
      dens := hdens }
  refine
    { hB with
      neck := fun s ε w₀ ε' s' Z v q m' a hl hP z hz ↦
        ⟨fun ε'' s'' Z'' v'' q'' m'' a'' hc hmη ↦ ?_⟩ }
  -- The neck between a level and a child level whose unit disc keeps the mass up to `η`.
  have hκ := (hl.tendsto_mul_scale_and_tendsto_add_smul hP).1
  -- The bounds `outer`, `annulus` and `inner` on the necks below the level at `z`.
  have hsn := hB.isSmallNeck hη hlocR hl hP hz
  -- The composed centres `σₙ = cₙ + κₙ s''ₙ` of the child tend to `c₀`, so the annuli about them
  -- of radii at most `2 ρ κₙ` eventually lie in `Ω`.
  have hAΩ : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ w ∈ {w : ℂ |
      2 * (ε n * ε' n * ε'' n) ≤
        ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
        2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω :=
    .of_forall fun ρ ↦ (hl.eventually_forall_mem_of_isConvergentRoot hP hc hU ρ).mono
      fun _ hn w hw ↦ hn w hw.2
  exact hneckF (Ω := fun _ ↦ Ω) hc (hκ.eventually self_mem_nhdsWithin) le_rfl hpC
    (.of_forall fun _ ↦ hΩ) (.of_forall fun _ ↦ hΩD) hu hfl (hsn.outer hc) hAΩ
    (hsn.annulus hc hmη) (hsn.inner hc)

/-- **The neck bounds at the bubbling points of a level, for solutions for data at parameters in a
compact window.** With the Floer data of
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`, there is `δ₀ > 0`, depending
only on the data, with the following property. Let `uₙ` be maps that, for all large `n`, are `C³`
on an open set `Ω ⊆ D` and solve the Floer equation there for the data at parameters `pₙ → p₀`,
eventually in `C`, with energy densities eventually integrable on `Ω`, and let `c₀ ∈ Ω` and
`η < δ₀` and `η < δ`. Then every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root is an
`IsConvergentRoot` for `c₀` has, at each of its bubbling points `z ∈ Z`, the bounds of
`IsSmallNeck` with threshold `δ`.

The bounds come from `IsBubbleRootProperty.isSmallNeck`, for the `IsNeckRootProperty` of
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`; the energy densities are
integrable on the balls about the composed centres of the child levels since these balls
eventually lie in `Ω`
(`IsBubbleLevel.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot`). -/
theorem IsNondegenerate.exists_pos_forall_isSmallNeck_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Function.Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hD : IsCompact D) {c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃η δ : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄, η < δ₀ → η < δ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
        IsConvergentRoot c₀ s ε w₀ → ∀ z ∈ Z,
        IsSmallNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ u s ε ε' s' v m' z := by
  obtain ⟨δ₀, hδ₀, hP⟩ := hω.exists_pos_forall_isNeckRootProperty_parametric he he_inj hC hD hF
  refine ⟨δ₀, hδ₀, fun J₀ p p₀ u Ω η δ c₀ hη₀ hη hp hpC hΩ hΩD hc₀ hu hfl hint
    s ε w₀ ε' s' Z v q m' a hl hr z hz ↦ ?_⟩
  have hJt : ∀ᶠ n in atTop, ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J (p n) y x) :=
    hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x
  exact (hP (J₀ := J₀) hη₀ hp hpC hΩ hΩD hc₀ hu hfl hint).isSmallNeck hη
    (fun _ _ _ _ _ _ _ _ _ _ hc hPc ↦ .of_forall
      (hc.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot hω (hΩ.mem_nhds hc₀)
        hJt hfl hint hPc)) hl hr hz

/-- **No energy is lost on the necks of a bubble tree of solutions for data at parameters in a
compact window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame over a window
`C × D` of parameters and domain points, with `C` and `D` compact
(`IsNondegenerate.IsUniformFloerData`). Then there is `δ₀ > 0`, depending only on the data, with
the following property.

Let `uₙ` be maps that, for all large `n`, are `C³` on an open set `Ω ⊆ D` and solve the Floer
equation there for the data at parameters `pₙ → p₀`, eventually in `C`, with energy densities
eventually integrable on `Ω`. Let a bubble tree of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀`, of
mass `m` and with mass gap `η < δ₀`, have a root that is an `IsConvergentRoot` for some `c₀ ∈ Ω`:
eventually positive root scales `εₙ → ε₀` and root centres with `sₙ + εₙ w₀ → c₀`. Suppose that
at the root the mass `m` concentrates at `w₀` (`hg`, `hconc`) and the neck between the rescaling
and every level at the root whose normalisation `a` has `m ≤ a + η` carries vanishing energy
(`hneck₀`, an `IsNegligibleNeck`), as in `IsBubbleTree.exists_eq_sum_energy_of_tendsto`.

Then the conclusion of `IsBubbleTree.exists_eq_sum_energy_of_tendsto` holds for the property of
the roots of `IsBubbleTree.isBubbleTreeNeck_of_tendsto`, `IsConvergentRoot c₀`: eventually
positive converging scales, and centres whose point at the root tends to `c₀`. That is, there is
a `BubbleTreeSpheres` for that property, the root `(s, ε, w₀)` and the mass `m`: finitely many
levels of the data, each with such a root and with its place in the tree and the child at each of
its bubbling points recorded, whose spheres have energies `TauCeti.SmoothTwoForm.energy` summing
to `m`, and which is `BubbleTreeLevels.IsBalanced` for `η`.

The level hypotheses `IsNeckRootProperty` of `IsBubbleTree.exists_eq_sum_energy_of_tendsto` for
that property are `IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`. Of the
soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`, the
statement takes none directly: at the root it takes the vanishing of the neck energy `hneck₀`;
below the root that vanishing is a field of `IsNeckRootProperty`. Nor does it take the
integrability and nonnegativity of the energy densities on the concentration squares at the root:
for small radii these squares eventually lie in `Ω`, where the densities are integrable and, by
the taming of the data, nonnegative. -/
theorem IsNondegenerate.exists_pos_forall_exists_eq_sum_energy_of_isBubbleTree_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Function.Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hD : IsCompact D) {c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃η m : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄,
      IsBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m → η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      IsConvergentRoot c₀ s ε w₀ → Tendsto g (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop (𝓝 (m + g r))) →
      IsNegligibleNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m →
      ∃ T : BubbleTreeSpheres ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u
        (IsConvergentRoot c₀) s ε w₀ m, T.IsBalanced η := by
  obtain ⟨δ₀, hδ₀, hP⟩ := hω.exists_pos_forall_isNeckRootProperty_parametric he he_inj hC hD hF
  refine ⟨δ₀, hδ₀, fun J₀ p p₀ u Ω s ε w₀ η m c₀ g h hη hp hpC hΩ hΩD hc₀ hu hfl hint hr hg hconc
    hneck₀ ↦ ?_⟩
  have ⟨_, ⟨_, hε₀⟩, hsw⟩ := hr
  -- At the root, the concentration squares of small radius eventually lie in `Ω`, where the
  -- energy densities are integrable and nonnegative.
  have hloc₀ := eventually_eventually_integrableOn_floerEnergyDensity_ball_mul_and_ae_nonneg
    (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω (hΩ.mem_nhds hc₀)
    (hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x) hfl hint hsw hε₀
  exact h.exists_eq_sum_energy_of_tendsto (hP hη hp hpC hΩ hΩD hc₀ hu hfl hint) hr hg hconc hloc₀
    hneck₀

end Parametric

end TauCeti.SmoothTwoForm

end

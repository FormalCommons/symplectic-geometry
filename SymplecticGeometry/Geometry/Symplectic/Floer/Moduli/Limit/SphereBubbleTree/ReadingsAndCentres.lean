/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.ConvergentRoot

/-!
# Readings and centres at the levels of the tree of a sphere component's limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀` be the tree of a sphere component's limit,
and suppose that trees of levels `SA z` hang from the root of `T` at points `z` of the affine
chart, and trees `SB z` at points of the chart at `∞`, through maps `fA z` and `fB z` of their
levels, as `SphereBubbleTreeLimit.exists_bubbleLevelTree` (`Graft.lean`) gives them.

This file defines `BubbleLevelTree.ReadingsAndCentres`: readings `D.R` of the points of the
Riemann sphere and centres `D.p` at the levels of `T`. A point of the Riemann sphere is read at
the root of `T` in the affine chart, at the image `fA z i` of a level `i` of `SA z` by the level
coordinates of `i` of its reading in the affine chart, and at the image `fB z i` by those of its
reading in the chart at `∞`; the centres at the images of the levels of these trees are their
centres, read in the coordinates of `T`. The file then builds such readings and centres from
these trees.

## Proof

The trees occupy disjoint sets of levels of `T`, none of which is the root of `T`, so the map
from the levels of all of them to those of `T` is injective and misses the root
(`injective_sumElim_sigma` and `root_notMem_range_sumElim_sigma`, `BubbleTreeCurve.lean`, for the
trees of both charts; `SphereBubbleTreeLimit.injective_sumElim_sigma`, `Graft.lean`, for those of
a limit). Both the readings and the centres are then defined by `Function.extend` along this
map.

The readings `R l` take, at the image of a level `i`, the level coordinates of `i` of the reading
in the affine chart (for `SA z`) or in the chart at `∞` (for `SB z`), and the affine chart at the
other levels, among them the root. At each step where the scales of the levels are nonzero, every
reading `R l` is injective on the finite points
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_injective`, `MovingPoint.lean`), since the
affine chart is injective there and the chart at `∞` is `w ↦ w⁻¹` on `ℂ`.

The centres `p l` take, at the image of a level `j` other than a root, its centres `s' j`, which
are read in the coordinates of the parent of `j`, and at the image of a root its composed centres
`s + ε • s'`, read in the affine chart: for `SB z`, through the inversion `1 / ·` between the two
charts; they are `0` elsewhere. They tend to the point `T.w` of each image level below a root, by
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`, and at the root of `SA z`, by
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`.

## Main results

In the namespace `SymplecticGeometry.Floer.BubbleLevelTree`:

* `ReadingsAndCentres`: readings of points and centres at the levels of `T`;
* `exists_readingsAndCentres`: readings and centres at the levels of `T`, the readings being
  eventually injective on the finite points, and the centres tending to the point `T.w` of each
  image level, except possibly at the roots of the trees `SB z`, where the theorem says nothing
  of convergence;
* `ReadingsAndCentres.comp`: the same readings and centres for the trees reindexed by maps of
  their index types;
* `ReadingsAndCentres.compStrictMono`: readings and centres read along a subsequence, for the
  trees of levels read along it;
* `ReadingsAndCentres.surjective_R_root`, `ReadingsAndCentres.surjective_R_fA` and
  `ReadingsAndCentres.surjective_R_fB`: at the root and, where the scales are nonzero, at the
  images of the levels of the trees, the readings send the points of `ℂ` onto the plane.
* `ReadingsAndCentres.R_fA_of_parent_eq_some`, `ReadingsAndCentres.R_fB_of_parent_eq_some` and
  `ReadingsAndCentres.R_fA_root`: the reading at the image of a child level is the reading at the
  image of its parent, recentred and rescaled, and likewise at the image of the root of `SA z`
  from the root of `T`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀) {A B : Type*}

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}

/-- **Readings and centres at the levels of `T`.** Let trees of levels `SA z` and `SB z` map to
the levels of `T` by `fA z` and `fB z`. Readings `R l n y` of the points `y` of the Riemann
sphere at the levels `l` of `T` and the steps `n`, with centres `p l n`, are:

* at the root of `T`, the reading of `y` in the affine chart;
* at `fA z i`, the level coordinates of `i` of the reading of `y` in the affine chart, and at
  `fB z i`, those of its reading in the chart at `∞`;
* for centres at the image of a level `j` other than a root, the centres `s' j` of `j`;
* for centres at the image of the root of `SA z`, its composed centres `s + ε • s'`, and at the
  image of the root of `SB z`, the image of its composed centres under `1 / ·`, read in `ℝ × ℝ`
  through `Complex.equivRealProdCLM`.

Nothing is said of the other levels. `exists_readingsAndCentres`, below, gives such readings and
centres when the roots of all `SA z` and `SB z` are `IsConvergentRoot`s, the map from the levels
of all the trees to those of `T` is injective and misses its root, and `fA z` and `fB z` keep the
points `T.w` of the levels other than the roots and send the root of `SA z` to a level at
`zA z`. -/
structure ReadingsAndCentres
    {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
    {mA : A → ℝ} {mB : B → ℝ} (T : BubbleLevelTree w₀)
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
      (mA z))
    (fA : ∀ z, (SA z).ι → T.ι)
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
      (mB z))
    (fB : ∀ z, (SB z).ι → T.ι) where
  /-- The reading `R l n y` of a point `y` of the Riemann sphere at the level `l` and the step
  `n`. -/
  R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ
  /-- The centre `p l n` of the level `l` at the step `n`. -/
  p : T.ι → ℕ → ℝ × ℝ
  R_root (n : ℕ) (y : OnePoint ℂ) : R T.root n y = equivRealProdCLM (affineChart y)
  R_fA (z : A) (i : (SA z).ι) (n : ℕ) (y : OnePoint ℂ) :
    R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))
  R_fB (z : B) (i : (SB z).ι) (n : ℕ) (y : OnePoint ℂ) :
    R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))
  p_fA (z : A) (j : (SA z).ι) (hj : j ≠ (SA z).root) : p (fA z j) = (SA z).s' j
  p_fA_root (z : A) (ν : ℕ) : p (fA z (SA z).root) ν =
    (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν
  p_fB (z : B) (j : (SB z).ι) (hj : j ≠ (SB z).root) : p (fB z j) = (SB z).s' j
  p_fB_root (z : B) (ν : ℕ) : p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
    ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹

/-- **Readings and centres at the levels of `T`.** Let `SA z` and `SB z` be families of levels
whose roots are `IsConvergentRoot`s for their points `zA z` and `zB z`, and let `fA z` and `fB z`
map their levels to those of `T`, so that the map from the levels of all of them is injective
(`injective_sumElim_sigma`) and misses the root of `T` (`root_notMem_range_sumElim_sigma`),
keeping the points `T.w` of the levels other than the roots and sending the root of `SA z` to a
level at `zA z`.
Then there are readings and centres `D` at the levels of `T`
(`BubbleLevelTree.ReadingsAndCentres`) such that:

* from some step on, every reading `D.R l n` is injective on the finite points;
* at the image of a level `j` of `SA z` or `SB z` other than its root, the centres `D.p` tend to
  the point `T.w` of that image;
* at the image of the root of `SA z`, the centres `D.p` tend to `zA z`, the point `T.w` of that
  image. -/
theorem exists_readingsAndCentres {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ}
    {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ} {mA : A → ℝ} {mB : B → ℝ}
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z))
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z))
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}
    (hinj : Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hroot : T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwA' : ∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j)
    (hwB' : ∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) :
    ∃ D : T.ReadingsAndCentres SA fA SB fB,
      (∀ᶠ n in atTop, ∀ l, InjOn (D.R l n) {y | y ≠ ∞}) ∧
      (∀ z, ∀ j ≠ (SA z).root, Tendsto (D.p (fA z j)) atTop (𝓝 (T.w (fA z j)))) ∧
      (∀ z, ∀ j ≠ (SB z).root, Tendsto (D.p (fB z j)) atTop (𝓝 (T.w (fB z j)))) ∧
      ∀ z, Tendsto (D.p (fA z (SA z).root)) atTop (𝓝 (T.w (fA z (SA z).root))) := by
  classical
  set f := Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2) fun x : Σ z, (SB z).ι ↦ fB x.1 x.2
  -- The readings of points at the levels of `T`.
  let R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ := extend f (Sum.elim
    (fun x n y ↦ (SA x.1).levelCoord x.2 n (equivRealProdCLM (affineChart y)))
    fun x n y ↦ (SB x.1).levelCoord x.2 n (equivRealProdCLM (invChart y)))
    fun _ _ y ↦ equivRealProdCLM (affineChart y)
  have hR (n : ℕ) (y : OnePoint ℂ) : R T.root n y = equivRealProdCLM (affineChart y) := by
    rw [show R T.root = _ from extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hroot ⟨x, hx⟩]
  have hRA (z : A) (i : (SA z).ι) (n : ℕ) (y : OnePoint ℂ) :
      R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y)) := by
    simp only [R]
    rw [show fA z i = f (.inl ⟨z, i⟩) from rfl, hinj.extend_apply, Sum.elim_inl]
  have hRB (z : B) (i : (SB z).ι) (n : ℕ) (y : OnePoint ℂ) :
      R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y)) := by
    simp only [R]
    rw [show fB z i = f (.inr ⟨z, i⟩) from rfl, hinj.extend_apply, Sum.elim_inr]
  -- The centres of each level of the trees, in the coordinates of `T` at its image.
  let cA (z : A) (j : (SA z).ι) : ℕ → ℝ × ℝ := if j = (SA z).root then
    fun ν ↦ (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν
    else (SA z).s' j
  let cB (z : B) (j : (SB z).ι) : ℕ → ℝ × ℝ := if j = (SB z).root then
    fun ν ↦ equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹
    else (SB z).s' j
  let p : T.ι → ℕ → ℝ × ℝ := extend f (Sum.elim (fun x : Σ z, (SA z).ι ↦ cA x.1 x.2)
    fun x : Σ z, (SB z).ι ↦ cB x.1 x.2) 0
  have hpA (z : A) (j : (SA z).ι) : p (fA z j) = cA z j := hinj.extend_apply _ _ (.inl ⟨z, j⟩)
  have hpB (z : B) (j : (SB z).ι) : p (fB z j) = cB z j := hinj.extend_apply _ _ (.inr ⟨z, j⟩)
  have hA (z : A) (j : (SA z).ι) (hj : j ≠ (SA z).root) : p (fA z j) = (SA z).s' j := by
    simp [hpA, cA, hj]
  have hB (z : B) (j : (SB z).ι) (hj : j ≠ (SB z).root) : p (fB z j) = (SB z).s' j := by
    simp [hpB, cB, hj]
  have hA₀ (z : A) (ν : ℕ) : p (fA z (SA z).root) ν =
      (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν := by
    simp [hpA, cA]
  have hB₀ (z : B) (ν : ℕ) : p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹ := by
    simp [hpB, cB]
  -- Eventually, every reading is injective on the finite points.
  have hinv : InjOn (fun y ↦ equivRealProdCLM (invChart y)) {y | y ≠ ∞} := fun y hy y' hy' h ↦
    OnePoint.injOn_equivRealProdCLM_affineChart hy hy'
      (by simp only [← inv_invChart, equivRealProdCLM.injective h])
  have hRinj : ∀ᶠ n in atTop, ∀ l, InjOn (R l n) {y | y ≠ ∞} := by
    refine eventually_all.2 fun l ↦ ?_
    by_cases hl : ∃ x, f x = l
    · obtain ⟨⟨z, i⟩ | ⟨z, i⟩, rfl⟩ := hl
      · filter_upwards [(SA z).eventually_injOn_levelCoord_affineChart
          ((SA z).eventually_ε_ne_zero_of_isConvergentRoot i)] with n hn y hy y' hy' heq
        simp only [f, Sum.elim_inl, hRA] at heq
        exact hn hy hy' heq
      · filter_upwards [(SB z).eventually_injective_levelCoord
          ((SB z).eventually_ε_ne_zero_of_isConvergentRoot i)] with n hn y hy y' hy' heq
        simp only [f, Sum.elim_inr, hRB] at heq
        exact hinv hy hy' (hn heq)
    · refine .of_forall fun n ↦ ?_
      rw [show R l = _ from extend_apply' _ _ _ hl]
      exact OnePoint.injOn_equivRealProdCLM_affineChart
  -- The centres tend to the point `T.w` of each image level, except at the roots of `SB z`.
  have htA (z : A) (j : (SA z).ι) (hj : j ≠ (SA z).root) :
      Tendsto (p (fA z j)) atTop (𝓝 (T.w (fA z j))) := by
    rw [hA z j hj, hwA' z j hj]
    exact ((SA z).isBubbleLevel j).tendsto_center
  have htB (z : B) (j : (SB z).ι) (hj : j ≠ (SB z).root) :
      Tendsto (p (fB z j)) atTop (𝓝 (T.w (fB z j))) := by
    rw [hB z j hj, hwB' z j hj]
    exact ((SB z).isBubbleLevel j).tendsto_center
  -- The root of `SA z` converges about its point `zA z`, which is its point `w`.
  have htA₀ (z : A) : Tendsto (p (fA z (SA z).root)) atTop (𝓝 (T.w (fA z (SA z).root))) := by
    have h := (((SA z).isBubbleLevel (SA z).root).tendsto_mul_scale_and_tendsto_add_smul
      ((SA z).prop (SA z).root)).2
    rw [hpA, hwA]
    simpa [cA] using h
  exact ⟨⟨R, p, hR, hRA, hRB, hA, hA₀, hB, hB₀⟩, hRinj, htA, htB, htA₀⟩

section compStrictMono

variable {T}

variable {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)}
  {fA : ∀ z, (SA z).ι → T.ι}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)}
  {fB : ∀ z, (SB z).ι → T.ι} {χ : ℕ → ℕ}

/-- **Readings and centres for reindexed trees.** Readings and centres `D` at the levels of `T`
for the trees of levels `SA z` and `SB z` are, unchanged, readings and centres for the trees
`SA (a z)` and `SB (b z)`, for any maps `a : A' → A` and `b : B' → B`, with the same maps of their
levels into `T`. -/
def ReadingsAndCentres.comp {A' B' : Type*} (D : T.ReadingsAndCentres SA fA SB fB) (a : A' → A)
    (b : B' → B) :
    T.ReadingsAndCentres (fun z ↦ SA (a z)) (fun z ↦ fA (a z)) (fun z ↦ SB (b z))
      (fun z ↦ fB (b z)) where
  R := D.R
  p := D.p
  R_root := D.R_root
  R_fA z := D.R_fA (a z)
  R_fB z := D.R_fB (b z)
  p_fA z := D.p_fA (a z)
  p_fA_root z := D.p_fA_root (a z)
  p_fB z := D.p_fB (b z)
  p_fB_root z := D.p_fB_root (b z)

@[simp]
theorem ReadingsAndCentres.comp_R {A' B' : Type*} (D : T.ReadingsAndCentres SA fA SB fB)
    (a : A' → A) (b : B' → B) : (D.comp a b).R = D.R :=
  (rfl)

@[simp]
theorem ReadingsAndCentres.comp_p {A' B' : Type*} (D : T.ReadingsAndCentres SA fA SB fB)
    (a : A' → A) (b : B' → B) : (D.comp a b).p = D.p :=
  (rfl)

/-- **Readings and centres along a subsequence.** For a strictly increasing `χ`, readings and
centres `D` at the levels of `T` for the trees of levels `SA z` and `SB z` give readings and
centres for these trees read along `χ` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.compStrictMono`),
with the same maps of their levels into `T`: the reading and the centre at step `n` are those of
`D` at step `χ n`. -/
def ReadingsAndCentres.compStrictMono (D : T.ReadingsAndCentres SA fA SB fB) (hχ : StrictMono χ)
    (hPA : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PA z s ε w → PA z (s ∘ χ) (ε ∘ χ) w)
    (hPB : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PB z s ε w → PB z (s ∘ χ) (ε ∘ χ) w) :
    T.ReadingsAndCentres (fun z ↦ (SA z).compStrictMono hχ (hPA z)) fA
      (fun z ↦ (SB z).compStrictMono hχ (hPB z)) fB where
  R c n := D.R c (χ n)
  p c n := D.p c (χ n)
  R_root n := D.R_root (χ n)
  R_fA z i n y := (D.R_fA z i (χ n) y).trans
    (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono (SA z) hχ (hPA z) i n _).symm
  R_fB z i n y := (D.R_fB z i (χ n) y).trans
    (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono (SB z) hχ (hPB z) i n _).symm
  p_fA z j hj := funext fun n ↦ (congrFun (D.p_fA z j hj) (χ n)).trans
    (congrFun (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SA z) hχ (hPA z) j) n).symm
  p_fA_root z n := D.p_fA_root z (χ n)
  p_fB z j hj := funext fun n ↦ (congrFun (D.p_fB z j hj) (χ n)).trans
    (congrFun (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SB z) hχ (hPB z) j) n).symm
  p_fB_root z n := D.p_fB_root z (χ n)

variable (D : T.ReadingsAndCentres SA fA SB fB) (hχ : StrictMono χ)
  (hPA : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PA z s ε w → PA z (s ∘ χ) (ε ∘ χ) w)
  (hPB : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PB z s ε w → PB z (s ∘ χ) (ε ∘ χ) w)

@[simp]
theorem ReadingsAndCentres.compStrictMono_R :
    (D.compStrictMono hχ hPA hPB).R = fun c n ↦ D.R c (χ n) :=
  (rfl)

@[simp]
theorem ReadingsAndCentres.compStrictMono_p :
    (D.compStrictMono hχ hPA hPB).p = fun c n ↦ D.p c (χ n) :=
  (rfl)

end compStrictMono

section surjective

variable {T}

variable {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)}
  {fA : ∀ z, (SA z).ι → T.ι}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)}
  {fB : ∀ z, (SB z).ι → T.ι} (D : T.ReadingsAndCentres SA fA SB fB)

/-- **The reading at the root is onto the plane.** At the root of `T`, every point of the plane
is the reading `D.R T.root n` of a point of `ℂ`, since that reading is the affine chart. -/
theorem ReadingsAndCentres.surjective_R_root (n : ℕ) : Surjective fun y : ℂ ↦ D.R T.root n y :=
  fun t ↦ ⟨equivRealProdCLM.symm t, by
    dsimp only
    rw [D.R_root, affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]⟩

/-- **The reading at a level of a tree of the affine chart is onto the plane.** At the image
`fA z i` of a level `i` of `SA z`, at a step `n` at which the composed scale of `i` is not zero,
every point `t` of the plane is the reading `D.R (fA z i) n` of a point of `ℂ`: of the rescaling
of `t` at `i`. -/
theorem ReadingsAndCentres.surjective_R_fA (z : A) (i : (SA z).ι) {n : ℕ}
    (hn : (SA z).ε i n * (SA z).ε' i n ≠ 0) : Surjective fun y : ℂ ↦ D.R (fA z i) n y :=
  fun t ↦ ⟨equivRealProdCLM.symm ((SA z).levelRescale i n t), by
    dsimp only
    rw [D.R_fA, affineChart_coe, ContinuousLinearEquiv.apply_symm_apply,
      (SA z).levelCoord_levelRescale hn]⟩

/-- **The reading at a level of a tree of the chart at `∞` is onto the plane.** At the image
`fB z i` of a level `i` of `SB z`, at a step `n` at which the composed scale of `i` is not zero,
every point `t` of the plane is the reading `D.R (fB z i) n` of a point of `ℂ`: of the inverse in
`ℂ` of the rescaling of `t` at `i`, with the convention `0⁻¹ = 0`. -/
theorem ReadingsAndCentres.surjective_R_fB (z : B) (i : (SB z).ι) {n : ℕ}
    (hn : (SB z).ε i n * (SB z).ε' i n ≠ 0) : Surjective fun y : ℂ ↦ D.R (fB z i) n y :=
  fun t ↦ ⟨(equivRealProdCLM.symm ((SB z).levelRescale i n t))⁻¹, by
    dsimp only
    rw [D.R_fB, invChart_coe, inv_inv, ContinuousLinearEquiv.apply_symm_apply,
      (SB z).levelCoord_levelRescale hn]⟩

/-- **The reading at a child level of a tree of the affine chart.** If `j` is a child of the level
`i` of `SA z` and the composed scale of `i` at the step `n` is not zero, the reading at `fA z j`
is the reading at `fA z i`, recentred at the centre `D.p (fA z j)` and divided by the relative
scale `(SA z).ε' j n`. -/
theorem ReadingsAndCentres.R_fA_of_parent_eq_some {z : A} {i j : (SA z).ι}
    (hij : (SA z).parent j = Option.some i) {n : ℕ} (hn : (SA z).ε i n * (SA z).ε' i n ≠ 0)
    (y : OnePoint ℂ) :
    D.R (fA z j) n y = ((SA z).ε' j n)⁻¹ • (D.R (fA z i) n y - D.p (fA z j) n) := by
  rw [D.R_fA, D.R_fA, D.p_fA z j ((SA z).ne_root_of_parent_eq_some hij),
    (SA z).levelCoord_of_parent_eq_some hij hn]

/-- **The reading at a child level of a tree of the chart at `∞`.** If `j` is a child of the
level `i` of `SB z` and the composed scale of `i` at the step `n` is not zero, the reading at
`fB z j` is the reading at `fB z i`, recentred at the centre `D.p (fB z j)` and divided by the
relative scale `(SB z).ε' j n`. -/
theorem ReadingsAndCentres.R_fB_of_parent_eq_some {z : B} {i j : (SB z).ι}
    (hij : (SB z).parent j = Option.some i) {n : ℕ} (hn : (SB z).ε i n * (SB z).ε' i n ≠ 0)
    (y : OnePoint ℂ) :
    D.R (fB z j) n y = ((SB z).ε' j n)⁻¹ • (D.R (fB z i) n y - D.p (fB z j) n) := by
  rw [D.R_fB, D.R_fB, D.p_fB z j ((SB z).ne_root_of_parent_eq_some hij),
    (SB z).levelCoord_of_parent_eq_some hij hn]

/-- **The reading at the root of a tree of the affine chart.** At every step, the reading at the
image of the root of `SA z` is the reading at the root of `T`, recentred at the centre
`D.p (fA z (SA z).root)` and divided by `ε₀A z n * (SA z).ε' (SA z).root n`. -/
theorem ReadingsAndCentres.R_fA_root (z : A) (n : ℕ) (y : OnePoint ℂ) :
    D.R (fA z (SA z).root) n y = (ε₀A z n * (SA z).ε' (SA z).root n)⁻¹ •
      (D.R T.root n y - D.p (fA z (SA z).root) n) := by
  rw [D.R_fA, D.R_root, D.p_fA_root, (SA z).levelCoord_root, (SA z).s_root, (SA z).ε_root]

end surjective

end SymplecticGeometry.Floer.BubbleLevelTree

end

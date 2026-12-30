/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.SortPoints

/-!
# The level or neck data of one child of a sphere component, in the tree of its limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀`, with spheres `U`, be the tree of a sphere
component's limit, with trees of levels `SA z` hanging from its root at the points `zA z` of the
affine chart, and trees `SB z` hanging from it at points of the chart at `∞`, embedded by maps
`fA z` and `fB z` of their levels, as `Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives them.

This file defines `BubbleLevelTree.ReadingsAndCentres`: readings `D.R` of the points of the
Riemann sphere and centres `D.p` at the levels of `T`. A point `y n` of the Riemann sphere, the
point of a child of the sphere component, is read at the root of `T` in the affine chart, at the
image `fA z i` of a level `i` of `SA z` by the level coordinates of `i` of its reading in the
affine chart, and at the image `fB z i` by the level coordinates of `i` of its reading in the
chart at `∞`; the centres at the images of the levels of these trees are their centres, read in
the coordinates of `T`. `BubbleLevelTree.exists_readingsAndCentres` (`ReadingsAndCentres.lean`)
gives such readings and centres.

It also defines `BubbleLevelTree.IsChildPlace`, the four places where such points can
fall in `T` along a subsequence: they tend to `∞`, or to a point of `ℂ` off the children of the
root of `T`, or they are placed in a tree `SA z` or `SB z`. These are the places that
`Trajectory.exists_pos_forall_exists_strictMono_isChildPlace`
(`SphereComponentChildren.lean`, in the namespace `SymplecticGeometry.Floer`) finds for the
children of a sphere component. The file then shows that in each of the last three places the
points either tend to `∞`, which happens only in a tree `SB z` with `zB z` equal to `0`, or give
the data of a level `l` of `T`, at which the readings tend to a point at which no child of `l` is
found, or the data of a neck of `T` above a level `m`, in which the readings at the parent of `m`
tend to the point `T.w m` while they eventually avoid the centres `D.p m`, which tend to that
point (`BubbleLevelTree.IsLevelOrNeck`, `BubbleTreeHang/SortPoints.lean`). These are the data that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`, in the same namespace) takes for the trees hung on a level and
those put in a neck.

## Proof

A place persists along further subsequences, since each of its cases does (`Filter.Tendsto.comp`,
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.comp`). Along a strictly monotone `χ`,
the first two cases do not involve the trees, and in the last two the placement of `y` along `χ`
is that of `y ∘ χ` along the whole sequence in the trees read along `χ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff`).

The second case is a level datum at the root of `T`. In the third and fourth cases,
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.exists_level_or_neck`
(`BubbleTreeLevel/Basic.lean`) gives the data in `SA z` or `SB z`. In the neck above the root of
`SA z`, the affine readings tend to `zA z`, since the points tend to it and `affineChart` is
continuous there. In the neck above the root of `SB z`, the readings in the chart at `∞` differ
from the composed centres of the root, and the affine reading of a point is the inverse of its
reading at `∞` (`OnePoint.inv_invChart`), so the affine readings differ from the inverses of these
centres. In the second and third cases the points tend to a point of `ℂ`, so they are eventually
finite. In the fourth they tend to the image of `zB z` under the chart at `∞`: this is `∞` when
`zB z` is `0`, and a point of `ℂ` otherwise.

## Main results

In the namespace `SymplecticGeometry.Floer.BubbleLevelTree`:

* `ReadingsAndCentres`: readings of points and centres at the levels of `T`;
* `IsChildPlace`: where points fall in `T` along a subsequence;
* `IsChildPlace.comp`: the place persists along further subsequences;
* `IsChildPlace.compStrictMono`: the place carries over to the points and the trees read along a
  subsequence;
* `IsChildPlace.comp_surjective`: the place persists when the trees are indexed anew;
* `IsChildPlace.tendsto_infty_or_eventually_ne_and_isLevelOrNeck`: the level or neck data of one
  child whose points do not tend to `∞`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {A B : Type*} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀}

/-- **Where one point falls in a tree with trees hanging from its root.** Let trees of levels
`SA z` and `SB z`, based at `zA z` and `zB z`, map to the levels of `T`, with spheres `U`, by
`fA z` and `fB z`. Points `y n` of the Riemann sphere with a limit `v` fall in `T` along a
subsequence `φ` when one of the following holds:

* `y ∘ φ` tends to `∞`;
* `y ∘ φ` tends to a point `q` of `ℂ` at which no child of the root of `T` is found, and `v` is
  the value of the root sphere of `T` at `q`;
* `y ∘ φ` tends to `zA z`, and `y`, read in the affine chart, is placed in `SA z` and `T`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`);
* `y ∘ φ` tends to the point `zB z` of the chart at `∞`, and `y`, read in that chart, is placed in
  `SB z` and `T`, while its readings in the affine chart along `φ` tend to the point `T.w` of the
  image of the root of `SB z`.

These are the places of the children of a sphere component in the tree of its limit, as
`Trajectory.exists_pos_forall_exists_strictMono_isChildPlace`
(`SphereComponentChildren.lean`) finds them. -/
def IsChildPlace
    {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
    {mA : A → ℝ} {mB : B → ℝ} (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → M)
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
      (mA z))
    (fA : ∀ z, (SA z).ι → T.ι)
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
      (mB z))
    (fB : ∀ z, (SB z).ι → T.ι) (φ : ℕ → ℕ) (y : ℕ → OnePoint ℂ) (v : M) : Prop :=
  Tendsto (fun n ↦ y (φ n)) atTop (𝓝 ∞) ∨
    (∃ q : ℂ, (∀ c, T.parent c = Option.some T.root → T.w c ≠ equivRealProdCLM q) ∧
      Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v = U T.root q) ∨
    (∃ z, Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (equivRealProdCLM.symm (zA z) : OnePoint ℂ)) ∧
      (SA z).IsLevelOrNeckLimit T U (fA z) φ (fun n ↦ equivRealProdCLM (affineChart (y n))) v) ∨
    ∃ z, Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm (zB z)))) ∧
      (SB z).IsLevelOrNeckLimit T U (fB z) φ (fun n ↦ equivRealProdCLM (invChart (y n))) v ∧
      Tendsto (fun n ↦ equivRealProdCLM (affineChart (y (φ n)))) atTop
        (𝓝 (T.w (fB z (SB z).root)))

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

Nothing is said of the other levels. `BubbleLevelTree.exists_readingsAndCentres`
(`ReadingsAndCentres.lean`) gives such readings and centres when the roots of all `SA z` and
`SB z` are `IsConvergentRoot`s, the map from the levels of all the trees to those of `T` is
injective and misses its root, and `fA z` and `fB z` keep the points `T.w` of the levels other
than the roots and send the root of `SA z` to a level at `zA z`. -/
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

section IsChildPlace

variable {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)}
  {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι} {U : T.ι → OnePoint ℂ → M}
  {φ : ℕ → ℕ} {y : ℕ → OnePoint ℂ} {v : M}

/-- The four cases of `IsChildPlace`. -/
theorem isChildPlace_iff :
    IsChildPlace T U SA fA SB fB φ y v ↔
      Tendsto (fun n ↦ y (φ n)) atTop (𝓝 ∞) ∨
        (∃ q : ℂ, (∀ c, T.parent c = Option.some T.root → T.w c ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v = U T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (equivRealProdCLM.symm (zA z) : OnePoint ℂ)) ∧
          (SA z).IsLevelOrNeckLimit T U (fA z) φ (fun n ↦ equivRealProdCLM (affineChart (y n)))
            v) ∨
        ∃ z, Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm (zB z)))) ∧
          (SB z).IsLevelOrNeckLimit T U (fB z) φ (fun n ↦ equivRealProdCLM (invChart (y n))) v ∧
          Tendsto (fun n ↦ equivRealProdCLM (affineChart (y (φ n)))) atTop
            (𝓝 (T.w (fB z (SB z).root))) :=
  Iff.rfl

/-- **The place of a point persists along further subsequences.** If points fall in `T` along
`φ` (`IsChildPlace`), they do so along `φ ∘ χ` for every `χ` that tends to infinity, such as a
strictly monotone one. -/
theorem IsChildPlace.comp (h : IsChildPlace T U SA fA SB fB φ y v) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : IsChildPlace T U SA fA SB fB (φ ∘ χ) y v := by
  rcases h with h | ⟨q, hqT, hq, hv⟩ | ⟨z, hz, hp⟩ | ⟨z, hz, hp, hc⟩
  · exact .inl (h.comp hχ)
  · exact .inr (.inl ⟨q, hqT, hq.comp hχ, hv⟩)
  · exact .inr (.inr (.inl ⟨z, hz.comp hχ, hp.comp hχ⟩))
  · exact .inr (.inr (.inr ⟨z, hz.comp hχ, hp.comp hχ, hc.comp hχ⟩))

/-- **The place of a point, for the trees read along a subsequence.** If points `y` fall in `T`
along a strictly monotone `χ` (`IsChildPlace`), then the points `y ∘ χ` fall in `T` along the
whole sequence for the trees `SA z` and `SB z` read along `χ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.compStrictMono`), with the same maps of levels. The
properties `PA z` and `PB z` of the roots of the trees are those that pass to subsequences. -/
theorem IsChildPlace.compStrictMono {χ : ℕ → ℕ} (h : T.IsChildPlace U SA fA SB fB χ y v)
    (hχ : StrictMono χ)
    (hPA : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PA z s ε w → PA z (s ∘ χ) (ε ∘ χ) w)
    (hPB : ∀ z ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, PB z s ε w → PB z (s ∘ χ) (ε ∘ χ) w) :
    T.IsChildPlace U (fun z ↦ (SA z).compStrictMono hχ (hPA z)) fA
      (fun z ↦ (SB z).compStrictMono hχ (hPB z)) fB id (fun n ↦ y (χ n)) v := by
  rcases h with h | ⟨q, hqT, hq, hv⟩ | ⟨z, hz, hp⟩ | ⟨z, hz, hp, hc⟩
  · exact .inl h
  · exact .inr (.inl ⟨q, hqT, hq, hv⟩)
  · exact .inr (.inr (.inl ⟨z, hz,
      (SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff hχ (hPA z)
        (Y := fun n ↦ equivRealProdCLM (affineChart (y n)))).2 hp⟩))
  · exact .inr (.inr (.inr ⟨z, hz,
      (SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff hχ (hPB z)
        (Y := fun n ↦ equivRealProdCLM (invChart (y n)))).2 hp, hc⟩))

/-- **The place of a point, for trees indexed anew.** If points fall in `T` along `φ`
(`IsChildPlace`) for trees `SA z` and `SB z`, they do so for the trees `SA (eA z')` and
`SB (eB z')`, indexed by `z'` through surjective maps `eA` and `eB`. -/
theorem IsChildPlace.comp_surjective (h : T.IsChildPlace U SA fA SB fB φ y v) {A' B' : Type*}
    {eA : A' → A} (heA : Surjective eA) {eB : B' → B} (heB : Surjective eB) :
    T.IsChildPlace U (fun z ↦ SA (eA z)) (fun z ↦ fA (eA z)) (fun z ↦ SB (eB z))
      (fun z ↦ fB (eB z)) φ y v := by
  rcases h with h | h | ⟨z, hz, hp⟩ | ⟨z, hz, hp, hc⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨z, rfl⟩ := heA z
    exact .inr (.inr (.inl ⟨z, hz, hp⟩))
  · obtain ⟨z, rfl⟩ := heB z
    exact .inr (.inr (.inr ⟨z, hz, hp, hc⟩))

/-- **The level or neck data of one child, in the tree of a sphere component's limit.** Let
trees of levels `SA z` and `SB z`, based at `zA z` and at the points `zB z`, map to the
levels of `T` by `fA z` and `fB z`, sending their roots to children of the root of `T`, the root
of `SA z` to a level at `zA z`, keeping the points `T.w` of the other levels, and such that every
child in `T` of an image level `fA z i` (or `fB z i`) is the image of a child of `i`
(`BubbleLevelTree.IsChildCovering`). Let `D` be readings `D.R` of the points of the Riemann
sphere at the levels of `T`, with centres `D.p` (`BubbleLevelTree.ReadingsAndCentres`), the
centres at the images of the roots tending to the points `T.w` of these images.

Let points `y`, with a limit `v`, fall in `T` along a subsequence `φ` that tends to `∞`
(`IsChildPlace`). Then either `y ∘ φ` tends to `∞`, or `y ∘ φ` is eventually finite and the points
have level or neck data (`BubbleLevelTree.IsLevelOrNeck`):

* level data: there is a level `l` of `T` at which the readings `D.R l` tend to a point `q` at
  which no child of `l` is found, and `v` is the value of the sphere of `l` at `q`;
* neck data: there is a level `m` of `T` with a parent `l` (so `m` is not the root), such that
  the readings `D.R l` tend to `T.w m` while eventually differing from `D.p m`, `D.p m` tends to
  `T.w m` along `φ`, and `v` is the value of the sphere of `m` at `∞`. -/
theorem IsChildPlace.tendsto_infty_or_eventually_ne_and_isLevelOrNeck
    (h : IsChildPlace T U SA fA SB fB φ y v)
    (hrA : ∀ z, T.parent (fA z (SA z).root) = Option.some T.root)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = Option.some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hfA : ∀ z, T.IsChildCovering (SA z).toBubbleLevelTree (fA z))
    (hfB : ∀ z, T.IsChildCovering (SB z).toBubbleLevelTree (fB z))
    (D : T.ReadingsAndCentres SA fA SB fB)
    (htA₀ : ∀ z, Tendsto (D.p (fA z (SA z).root)) atTop (𝓝 (T.w (fA z (SA z).root))))
    (htB₀ : ∀ z, Tendsto (D.p (fB z (SB z).root)) atTop (𝓝 (T.w (fB z (SB z).root))))
    (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n ↦ y (φ n)) atTop (𝓝 ∞) ∨
      ((∀ᶠ n in atTop, y (φ n) ≠ ∞) ∧ T.IsLevelOrNeck U D.R D.p y v φ) := by
  -- Points tending to a point of `ℂ` have affine readings tending to it.
  have haff {q : ℂ} (hq : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (q : OnePoint ℂ))) :
      Tendsto (fun n ↦ D.R T.root (φ n) (y (φ n))) atTop (𝓝 (equivRealProdCLM q)) := by
    simp only [D.R_root]
    refine (equivRealProdCLM.continuous.tendsto q).comp ?_
    have := (affineChart.continuousAt (by simp [affineChart_source])).tendsto.comp hq
    rwa [affineChart_coe] at this
  rcases h with h | ⟨q, hqT, hq, hv⟩ | ⟨z, hz, hL⟩ | ⟨z, hz, hL, hc⟩
  · exact .inl h
  · exact .inr ⟨hq.eventually_ne (coe_ne_infty q), .level T.root (equivRealProdCLM q) (haff hq)
      hqT (by rwa [ContinuousLinearEquiv.symm_apply_apply])⟩
  · refine .inr ⟨hz.eventually_ne (coe_ne_infty _), ?_⟩
    rcases hL.exists_level_or_neck hφ (hfA z) with
      ⟨i, q, hq, hqc, hv⟩ | ⟨-, hv, hne⟩ | ⟨i, j, hij, hp, hw, hi, hj, hne, hv⟩
    · exact .level (fA z i) q (by simpa only [D.R_fA] using hq) hqc hv
    · refine .neck (fA z (SA z).root) T.root (hrA z) ?_ ?_ ((htA₀ z).comp hφ) hv
      · simpa [hwA] using haff hz
      · simpa only [D.R_root, D.p_fA_root] using hne
    · have hj₀ : j ≠ (SA z).root := fun h ↦ by simp [h] at hij
      refine .neck (fA z j) (fA z i) hp ?_ ?_ ?_ hv
      · simpa only [D.R_fA, hw] using hi
      · simpa only [D.R_fA, D.p_fA z j hj₀] using hne
      · simpa only [D.p_fA z j hj₀, hw] using hj
  · -- At `zB z = 0` the points tend to `∞`; otherwise they tend to a point of `ℂ`.
    by_cases h0 : equivRealProdCLM.symm (zB z) = 0
    · rw [h0, invChart_symm_zero] at hz
      exact .inl hz
    refine .inr ⟨hz.eventually_ne ?_, ?_⟩
    · rw [invChart_symm_of_ne_zero h0]
      exact coe_ne_infty _
    rcases hL.exists_level_or_neck hφ (hfB z) with
      ⟨i, q, hq, hqc, hv⟩ | ⟨-, hv, hne⟩ | ⟨i, j, hij, hp, hw, hi, hj, hne, hv⟩
    · exact .level (fB z i) q (by simpa only [D.R_fB] using hq) hqc hv
    · refine .neck (fB z (SB z).root) T.root (hrB z) (by simpa only [D.R_root] using hc) ?_
        ((htB₀ z).comp hφ) hv
      -- The affine reading of a point is the inverse of its reading in the chart at `∞`.
      refine hne.mono fun n hn heq ↦ hn ?_
      rw [D.R_root, D.p_fB_root, ← inv_invChart] at heq
      have := congrArg (fun x ↦ (equivRealProdCLM.symm x)⁻¹) heq
      simp only [ContinuousLinearEquiv.symm_apply_apply, inv_inv] at this
      rw [this, ContinuousLinearEquiv.apply_symm_apply]
    · have hj₀ : j ≠ (SB z).root := fun h ↦ by simp [h] at hij
      refine .neck (fB z j) (fB z i) hp ?_ ?_ ?_ hv
      · simpa only [D.R_fB, hw] using hi
      · simpa only [D.R_fB, D.p_fB z j hj₀] using hne
      · simpa only [D.p_fB z j hj₀, hw] using hj

end IsChildPlace

end SymplecticGeometry.Floer.BubbleLevelTree

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel

/-!
# The level or neck data of one child of a sphere component, in the tree of its limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀`, with spheres `U`, be the tree of a sphere
component's limit, with trees of levels `SA z` hanging from its root at the points `zA z` of the
affine chart, and trees `SB z` hanging from it at points of the chart at `∞`, embedded by maps
`fA z` and `fB z` of their levels, as `SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives them. Let `p` be one function on the levels of `T` that takes the centres
of the levels of these trees, as `exists_centre_sumElim_sigma` (`Centre.lean`) gives it.

A point `y n` of the Riemann sphere, the point of a child of the sphere component, is read at the
root of `T` in the affine chart, at the image `fA z i` of a level `i` of `SA z` by the level
coordinates of `i` of its reading in the affine chart, and at the image `fB z i` by the level
coordinates of `i` of its reading in the chart at `∞`. This file turns each of the last three
cases of `Trajectory.exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`
(`SphereComponentChildren.lean`, in the namespace `SymplecticGeometry.Floer`) into either the
data of a level `l` of `T`, at which the readings tend to a point at which no child of `l` is
found, or the data of a neck of `T` above a level `m`, in which the readings at the parent of `m`
tend to the point `T.w m` while they eventually avoid the centres `p m`, which tend to the same
point. These are the data that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`, in the same namespace) takes for the trees hung on a level and
those put in a neck.

## Proof

The second case is a level datum at the root of `T`. In the third and fourth cases,
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.exists_level_or_neck`
(`BubbleTreeLevel.lean`) gives the data in `SA z` or `SB z`. In the neck above the root of
`SA z`, the affine readings tend to `zA z`, since the points tend to it and `affineChart` is
continuous there. In the neck above the root of `SB z`, the readings in the chart at `∞` differ
from the composed centres of the root, and the affine reading of a point is the inverse of its
reading at `∞` (`OnePoint.inv_invChart`), so the affine readings differ from the inverses of these
centres.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`:

* `exists_level_or_neck`: the level or neck data of one child that is placed at a point of `ℂ`
  off the children of the root of `T`, or in a tree hanging from that root.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {A B : Type*} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀}

/-- **The level or neck data of one child, in the tree of a sphere component's limit.** Let
trees of levels `SA z` and `SB z`, based at `zA z` and `zB z`, map to the levels of `T` by `fA z`
and `fB z`, sending their roots to children of the root of `T`, the root of `SA z` to a level at
`zA z`, keeping the points `T.w` of the other levels, and such that every child in `T` of an image
level `fA z i` (or `fB z i`) is the image of a child of `i`. Let `p` take, at the images of the
levels other than the roots, their centres `s'`, and at the images of the roots their composed
centres `s + ε • s'`, inverted by `1 / ·` for `SB z`, these last tending to the points `T.w` of
their images. Let `R l n y` read a point `y` of the Riemann sphere at the level `l` of `T`: in
the affine chart at the root of `T`, and at `fA z i` and `fB z i` by the level coordinates of `i`
of the reading of `y` in the affine chart and in the chart at `∞` respectively.

Let points `y` along a subsequence `φ` that tends to `∞`, with a limit `v`, tend to a point `q`
of `ℂ` at which no child of the root of `T` is found, `v` being the value of the root sphere of
`T` at `q`; or tend to `zA z` and be placed in `SA z` and `T`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`), read in the affine chart; or be
placed in `SB z` and `T`, read in the chart at `∞`, with affine readings that tend to the point of
the image of the root of `SB z`. Then one of the following holds:

* level data: there is a level `l` of `T` at which the readings `R l` tend to a point `q` at
  which no child of `l` is found, and `v` is the value of the sphere of `l` at `q`;
* neck data: there is a level `m` of `T` with a parent `l` (so `m` is not the root), such that
  the readings `R l` tend to `T.w m` while eventually differing from `p m`, `p m` tends to `T.w m`
  along `φ`, and `v` is the value of the sphere of `m` at `∞`. -/
theorem exists_level_or_neck
    {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
    {mA : A → ℝ} {mB : B → ℝ}
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
      (mA z))
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
      (mB z))
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι} {U : T.ι → OnePoint ℂ → M}
    (hrA : ∀ z, T.parent (fA z (SA z).root) = Option.some T.root)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = Option.some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwA' : ∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j)
    (hwB' : ∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j)
    (hcA : ∀ z i c, T.parent c = Option.some (fA z i) →
      ∃ j, (SA z).parent j = Option.some i ∧ c = fA z j)
    (hcB : ∀ z i c, T.parent c = Option.some (fB z i) →
      ∃ j, (SB z).parent j = Option.some i ∧ c = fB z j)
    {p : T.ι → ℕ → ℝ × ℝ}
    (hpA : ∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j)
    (hpA₀ : ∀ z ν, p (fA z (SA z).root) ν =
      (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν)
    (hpB : ∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j)
    (hpB₀ : ∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹)
    (htA₀ : ∀ z, Tendsto (p (fA z (SA z).root)) atTop (𝓝 (T.w (fA z (SA z).root))))
    (htB₀ : ∀ z, Tendsto (p (fB z (SB z).root)) atTop (𝓝 (T.w (fB z (SB z).root))))
    {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    (hR : ∀ n y, R T.root n y = equivRealProdCLM (affineChart y))
    (hRA : ∀ z i n y, R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y)))
    (hRB : ∀ z i n y, R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {y : ℕ → OnePoint ℂ} {v : M}
    (h : (∃ q : ℂ, (∀ c, T.parent c = Option.some T.root → T.w c ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v = U T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (equivRealProdCLM.symm (zA z) : OnePoint ℂ)) ∧
          (SA z).IsLevelOrNeckLimit T U (fA z) φ (fun n ↦ equivRealProdCLM (affineChart (y n)))
            v) ∨
        ∃ z, (SB z).IsLevelOrNeckLimit T U (fB z) φ (fun n ↦ equivRealProdCLM (invChart (y n)))
            v ∧
          Tendsto (fun n ↦ equivRealProdCLM (affineChart (y (φ n)))) atTop
            (𝓝 (T.w (fB z (SB z).root)))) :
    (∃ l q, Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 q) ∧
        (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v = U l (equivRealProdCLM.symm q)) ∨
      ∃ m l, T.parent m = Option.some l ∧ Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 (T.w m)) ∧
        (∀ᶠ n in atTop, R l (φ n) (y (φ n)) ≠ p m (φ n)) ∧
        Tendsto (fun n ↦ p m (φ n)) atTop (𝓝 (T.w m)) ∧ v = U m ∞ := by
  -- Points tending to a point of `ℂ` have affine readings tending to it.
  have haff {q : ℂ} (hq : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 (q : OnePoint ℂ))) :
      Tendsto (fun n ↦ R T.root (φ n) (y (φ n))) atTop (𝓝 (equivRealProdCLM q)) := by
    simp only [hR]
    refine (equivRealProdCLM.continuous.tendsto q).comp ?_
    have := (affineChart.continuousAt (by simp [affineChart_source])).tendsto.comp hq
    rwa [affineChart_coe] at this
  rcases h with ⟨q, hqT, hq, hv⟩ | ⟨z, hz, hL⟩ | ⟨z, hL, hc⟩
  · exact .inl ⟨T.root, equivRealProdCLM q, haff hq, hqT, by
      rwa [ContinuousLinearEquiv.symm_apply_apply]⟩
  · rcases hL.exists_level_or_neck hφ (hwA' z) (hcA z) with
      ⟨i, q, hq, hqc, hv⟩ | ⟨-, hv, hne⟩ | ⟨i, j, hij, hp, hw, hi, hj, hne, hv⟩
    · exact .inl ⟨fA z i, q, by simpa only [hRA] using hq, hqc, hv⟩
    · refine .inr ⟨fA z (SA z).root, T.root, hrA z, ?_, ?_, (htA₀ z).comp hφ, hv⟩
      · simpa [hwA] using haff hz
      · simpa only [hR, hpA₀] using hne
    · have hj₀ : j ≠ (SA z).root := fun h ↦ by simp [h] at hij
      refine .inr ⟨fA z j, fA z i, hp, ?_, ?_, ?_, hv⟩
      · simpa only [hRA, hw] using hi
      · simpa only [hRA, hpA z j hj₀] using hne
      · simpa only [hpA z j hj₀, hw] using hj
  · rcases hL.exists_level_or_neck hφ (hwB' z) (hcB z) with
      ⟨i, q, hq, hqc, hv⟩ | ⟨-, hv, hne⟩ | ⟨i, j, hij, hp, hw, hi, hj, hne, hv⟩
    · exact .inl ⟨fB z i, q, by simpa only [hRB] using hq, hqc, hv⟩
    · refine .inr ⟨fB z (SB z).root, T.root, hrB z, by simpa only [hR] using hc, ?_,
        (htB₀ z).comp hφ, hv⟩
      -- The affine reading of a point is the inverse of its reading in the chart at `∞`.
      refine hne.mono fun n hn heq ↦ hn ?_
      rw [hR, hpB₀, ← inv_invChart] at heq
      have := congrArg (fun x ↦ (equivRealProdCLM.symm x)⁻¹) heq
      simp only [ContinuousLinearEquiv.symm_apply_apply, inv_inv] at this
      rw [this, ContinuousLinearEquiv.apply_symm_apply]
    · have hj₀ : j ≠ (SB z).root := fun h ↦ by simp [h] at hij
      refine .inr ⟨fB z j, fB z i, hp, ?_, ?_, ?_, hv⟩
      · simpa only [hRB, hw] using hi
      · simpa only [hRB, hpB z j hj₀] using hne
      · simpa only [hpB z j hj₀, hw] using hj

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end

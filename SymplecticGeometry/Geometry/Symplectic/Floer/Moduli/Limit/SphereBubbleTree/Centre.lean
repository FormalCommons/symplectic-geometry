/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.ConvergentRoot

/-!
# One centre function on the levels of the tree of a sphere component's limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀` be the tree of a sphere component's limit,
and suppose that trees of levels `SA z` hang from one level `a` of `T` at points `z` of the affine
chart with `|z| < r`, and trees `SB z` at the coordinates `1 / z` of points `z ≠ 0` of the chart
at `∞` with `|z| < r⁻¹`, through injective maps `fA z` and `fB z` of their levels that keep the
parent relation, as `SphereBubbleTreeLimit.exists_bubbleLevelTree` (`Graft.lean`) gives them with
`a` the root of `T`. This file collects the centres of the levels of all these trees into one
function on the levels of `T`.

The trees occupy disjoint sets of levels of `T`, none of which is the root of `T`, so the
map from the levels of all of them to those of `T` is injective; and one function `p` on the
levels of `T`, extended by `0` elsewhere (`Function.extend`), takes at the image of a level `j` of
`SA z` or `SB z` other than the root its centres `s' j`, which are read in the coordinates of the
parent of `j`, and at the image of the root its composed centres `s + ε • s'`, read in the
coordinates of `a`: for `SB z`, through the inversion `1 / ·` between the two charts.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`:

* `injective_sumElim_sigma`: the levels of the trees `SA z` and `SB z` map injectively into
  those of `T`, by `eq_of_apply_eq_of_w_eq`, `eq_of_apply_eq_of_w_eq_inv` and
  `apply_ne_apply_of_w_eq_inv` (`Graft.lean`);
* `root_notMem_range_sumElim_sigma`: the root of `T` is not the image of any of their levels
  (`SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_root`);
* `exists_centre_sumElim_sigma`: one function on the levels of `T` that takes these centres, and
  that tends to the point `T.w` of each image level, except possibly at the roots of the trees
  `SB z`, where the theorem says nothing of convergence. The convergence follows from
  `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center` below the root, and from
  `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul` at the root of
  `SA z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀} {a : T.ι} {A B : Type*}

section Levels

variable {wA : A → ℝ × ℝ} {wB : B → ℝ × ℝ} {SA : (z : A) → BubbleLevelTree (wA z)}
  {SB : (z : B) → BubbleLevelTree (wB z)} {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}

/-- **The trees at the bubbling points of both charts map injectively into `T`.** Let `fA z` and
`fB z` be injective maps from the levels of trees `SA z` and `SB z` to those of `T`, each sending
the parent of a level to the parent of its image, and the roots to children of one level of `T`:
the root of `SA z` at the point `zA z`, with `|zA z| < r` and `zA` injective, and the root of
`SB z` at the coordinate `1 / zB z` of a point `zB z ≠ 0`, with `|zB z| < r⁻¹` and `zB`
injective. Then the map from the levels of all these trees to those of `T` is injective. -/
theorem injective_sumElim_sigma (hfA : ∀ z, Injective (fA z)) (hfB : ∀ z, Injective (fB z))
    (hpA : ∀ z i j, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z i j, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
    (hzA : Injective zA) (hzB : Injective zB) {r : ℝ}
    (hzAr : ∀ z, ‖equivRealProdCLM.symm (zA z)‖ < r)
    (hzBr : ∀ z, ‖equivRealProdCLM.symm (zB z)‖ < r⁻¹)
    (hzB0 : ∀ z, equivRealProdCLM.symm (zB z) ≠ 0)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm (zB z))⁻¹) :
    Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  refine Injective.sumElim ?_ ?_ fun x x' h ↦ ?_
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzA (eq_of_apply_eq_of_w_eq (hpA z) (hpA z') (hrA z) (hrA z') (hwA z)
      (hwA z') h)
    exact congrArg (Sigma.mk z) (hfA z h)
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzB (eq_of_apply_eq_of_w_eq_inv (hpB z) (hpB z') (hrB z) (hrB z') (hwB z)
      (hwB z') h)
    exact congrArg (Sigma.mk z) (hfB z h)
  · exact apply_ne_apply_of_w_eq_inv (hpA x.1) (hpB x'.1) (hrA x.1) (hrB x'.1) (hzAr x.1)
      (hzBr x'.1) (hzB0 x'.1) (hwA x.1) (hwB x'.1) x.2 x'.2 h

/-- **The trees hanging from a level of `T` avoid its root.** If maps `fA z` and `fB z` from the
levels of trees `SA z` and `SB z` to those of `T` send the parent of each level to the parent of
its image, and the roots to levels with a parent, then the root of `T` is the image of no level
of these trees. -/
theorem root_notMem_range_sumElim_sigma
    (hpA : ∀ z i j, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z i j, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) :
    T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  rintro ⟨x | x, hx⟩
  exacts [T.apply_ne_root (SA x.1) (hpA x.1) (hrA x.1) x.2 hx,
    T.apply_ne_root (SB x.1) (hpB x.1) (hrB x.1) x.2 hx]

end Levels

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}

/-- **One centre function on the levels of `T`.** Let `SA z` and `SB z` be families of levels,
the root of `SA z` being an `IsConvergentRoot` for its point `zA z`, and let `fA z` and `fB z`
map their levels to those of `T`, so that the map from the levels of all of them is injective
(`injective_sumElim_sigma`), keeping the points `T.w` of the levels other than the roots and
sending the root of `SA z` to a level at `zA z`. Then there is one function `p` on the levels of
`T` such that:

* at the image of a level `j` of `SA z` or `SB z` other than its root, `p` is the centres `s' j`
  of `j`, and tends to the point `T.w` of that image;
* at the image of the root of `SA z`, `p` is the composed centres `s + ε • s'` of that root, and
  tends to `zA z`, the point `T.w` of that image;
* at the image of the root of `SB z`, `p` is the image `1 / ·` of the composed centres of that
  root, read in the affine chart (`Complex.equivRealProdCLM`). -/
theorem exists_centre_sumElim_sigma
    {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ}
    {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ} {mA : A → ℝ} {mB : B → ℝ}
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z))
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
      (mB z))
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}
    (hinj : Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwA' : ∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j)
    (hwB' : ∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) :
    ∃ p : T.ι → ℕ → ℝ × ℝ,
      (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
      (∀ z ν, p (fA z (SA z).root) ν =
        (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
      (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
      (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
      (∀ z, ∀ j ≠ (SA z).root, Tendsto (p (fA z j)) atTop (𝓝 (T.w (fA z j)))) ∧
      (∀ z, ∀ j ≠ (SB z).root, Tendsto (p (fB z j)) atTop (𝓝 (T.w (fB z j)))) ∧
      ∀ z, Tendsto (p (fA z (SA z).root)) atTop (𝓝 (T.w (fA z (SA z).root))) := by
  classical
  -- The centres of each level of the trees, in the coordinates of `T` at its image.
  let cA (z : A) (j : (SA z).ι) : ℕ → ℝ × ℝ := if j = (SA z).root then
    fun ν ↦ (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν
    else (SA z).s' j
  let cB (z : B) (j : (SB z).ι) : ℕ → ℝ × ℝ := if j = (SB z).root then
    fun ν ↦ equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹
    else (SB z).s' j
  let p : T.ι → ℕ → ℝ × ℝ := extend (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
    fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) (Sum.elim (fun x : Σ z, (SA z).ι ↦ cA x.1 x.2)
    fun x : Σ z, (SB z).ι ↦ cB x.1 x.2) 0
  have hpA (z : A) (j : (SA z).ι) : p (fA z j) = cA z j := hinj.extend_apply _ _ (.inl ⟨z, j⟩)
  have hpB (z : B) (j : (SB z).ι) : p (fB z j) = cB z j := hinj.extend_apply _ _ (.inr ⟨z, j⟩)
  have hA (z : A) (j : (SA z).ι) (hj : j ≠ (SA z).root) : p (fA z j) = (SA z).s' j := by
    simp [hpA, cA, hj]
  have hB (z : B) (j : (SB z).ι) (hj : j ≠ (SB z).root) : p (fB z j) = (SB z).s' j := by
    simp [hpB, cB, hj]
  refine ⟨p, hA, fun z ν ↦ by simp [hpA, cA], hB,
    fun z ν ↦ by simp [hpB, cB], fun z j hj ↦ ?_, fun z j hj ↦ ?_, fun z ↦ ?_⟩
  · rw [hA z j hj, hwA' z j hj]
    exact ((SA z).isBubbleLevel j).tendsto_center
  · rw [hB z j hj, hwB' z j hj]
    exact ((SB z).isBubbleLevel j).tendsto_center
  · -- The root of `SA z` converges about its point `zA z`, which is its point `w`.
    have hP := (SA z).prop (SA z).root
    have h := (((SA z).isBubbleLevel (SA z).root).tendsto_mul_scale_and_tendsto_add_smul hP).2
    rw [hpA, hwA]
    simpa [cA] using h

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end

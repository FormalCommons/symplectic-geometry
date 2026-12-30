/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereNode
import SymplecticGeometry.Topology.Instances.AddCircle.Lift

/-!
# Sphere components attached at points that tend to one point

Let `x ν` be Floer trajectories and `v a ν`, for `a` in a finite type `s` with at least two
elements, distinct sphere components of `x ν` attached to one parent: either all children of one
sphere component `u ν`, or all roots of the forest of sphere components attached to one cylinder
`j ν`. Suppose that their points on the parent tend to one point `q`: read through the
reparametrization of `u ν` in a chart of the Riemann sphere, or, for roots, in the coordinates of
the cylinder shifted by `τ ν`. Suppose that `q` is not a bubbling point of the limit of the parent.

Then, along a subsequence, the points arrange into a rooted tree of constant levels: a
`SymplecticGeometry.Floer.BubbleLevelTree` whose leaves are the components `v a`, whose other
levels each have at least two children, and in which each level is found on its parent at the limit
of the rescaled differences of the points
(`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`). Every component has a
limit sphere that takes at `∞` the value of the limit of the parent at `q`
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_some` and
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`). So the
constant maps at that value on the added levels, with the limit spheres of the components on the
leaves, satisfy the stability condition, the clause `isStable` of the field
`isStablePseudoholomorphic` of `SymplecticGeometry.Floer.BubblingLimit` at the added levels, and
the added levels carry no energy.

The points of distinct children of one component on it are distinct, and so are the coordinates
of the attachment points of distinct roots on one cylinder
(`SymplecticGeometry.Floer.TrajectoryDomain.injective_of_apply_eq_flagPointToward` and
`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`), which the tree of
rescaled differences needs.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_some`:
  children of one sphere component whose points on it tend to a point that does not bubble.
* `SymplecticGeometry.Floer.Trajectory.exists_injective_tendsto_lift_of_parent_eq_none`: lifts to
  `ℝ × ℝ` of the shifted attachment points of distinct roots on one cylinder, pairwise distinct and
  convergent; this needs no second root.
* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_none`:
  roots attached to one cylinder whose shifted attachment points tend to a point that does not
  bubble.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 and Appendix D.
-/

public section

open Complex Filter Function OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {s : Type} [Finite s]
  [Nontrivial s] {v : s → ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : s → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ η : s → ℝ}

namespace Trajectory

/-- **Children attached near one point that does not bubble, under constant levels.** Let `u k`
be a sphere component of `x k`, and `v a k`, for `a` in a finite type `s` with at least two
elements, distinct children of `u k`. Read `v a k` through `g a k`, which takes `∞` to the node of
`v a k` toward `u k`, with a limit `Lv a` that does not bubble at `∞`, and read `u k` through
`g' k`, with a limit `Lu`. Suppose that the points of `u k` toward the children, read through
`(g' k).symm`, are the points `ζ'` of the affine chart at `z a k`, or the points of the chart at
`∞` at `z a k` (`ζ' = invChart.symm`), and that all `z a k` tend to `q` with `‖q‖ < 2`, where `q`
is not a bubbling point of `Lu` in that chart. Put `ζ = ζ' q`.

Then along a subsequence `φ` there are a rooted tree of bubble levels `T`, with its root at `q`,
an embedding `ι` of `s` into its levels, and centres `c` and scales `ε` of its levels, that form a
tree of rescaled differences of the points `z a`, read in `ℝ × ℝ`, tending to `q`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`); and the limit sphere of every `v a`
takes at `∞` the value of the limit sphere of `u` at `ζ`. -/
theorem exists_strictMono_bubbleLevelTree_of_parent_eq_some
    {δ' η' : ℝ} {u : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g' : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (Lv : ∀ a, SphereBubbleTreeLimit e (δ a) (η a) x (v a) (g a))
    (Lu : SphereBubbleTreeLimit e δ' η' x u g') (he : IsEmbedding e)
    (hv : ∀ k, Injective (v · k)) (hp : ∀ a k, (x k).domain.parent (v a k) = Option.some (u k))
    (hg : ∀ a k, g a k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v a k))).2)
    (h0 : ∀ a, (0 : ℝ × ℝ) ∉ (Lv a).atInfty.Z) {ζ' : ℂ → OnePoint ℂ} {z : s → ℕ → ℂ}
    (hz : ∀ a k, (g' k).symm ((x k).domain.flagPointToward (u k) (v a k)) = ζ' (z a k))
    {q : ℂ} (hzq : ∀ a, Tendsto (z a) atTop (𝓝 q)) (hq : ‖q‖ < 2)
    (hζ' : ζ' = (↑) ∧ equivRealProdCLM q ∉ Lu.affine.Z ∨
      ζ' = invChart.symm ∧ equivRealProdCLM q ∉ Lu.atInfty.Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : BubbleLevelTree (equivRealProdCLM q)) (ι : s ↪ T.ι)
      (c : T.ι → ℕ → ℝ × ℝ) (ε : T.ι → ℕ → ℝ),
      T.IsRescalingTree (fun a k ↦ equivRealProdCLM (z a k)) (equivRealProdCLM q) φ ι c ε ∧
      ∀ a, (Lv a).w₀ ∞ = Lu.w₀ (ζ' q) := by
  -- The points `z · k` are distinct, as distinct children are attached at distinct points.
  have hinj (k : ℕ) : Injective fun a ↦ equivRealProdCLM (z a k) :=
    equivRealProdCLM.injective.comp <| Injective.of_comp (f := ζ') <|
      (x k).domain.injective_of_apply_eq_flagPointToward (hv k) (hp · k) (g := g' k)
        fun a ↦ by simp [← hz a k]
  obtain ⟨φ, hφ, T, ι, c, ε, hT⟩ :=
    exists_strictMono_bubbleLevelTree_of_tendsto hinj
      (fun a ↦ (equivRealProdCLM.continuous.tendsto q).comp (hzq a)) (equivRealProdCLM q)
  refine ⟨φ, hφ, T, ι, c, ε, hT,
    fun a ↦ (Lv a).w₀_infty_eq_of_parent_eq_some Lu he (hp a) (hg a) (h0 a) ?_ ?_⟩
  · simp_rw [hz]
    rcases hζ' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (continuous_coe.tendsto q).comp (hzq a)
    · exact ((contMDiff_invChart_symm (𝕜 := ℂ)).continuous.tendsto q).comp (hzq a)
  · rcases hζ' with ⟨rfl, hZ⟩ | ⟨rfl, hZ⟩
    · exact .inl ⟨q, rfl, hq, hZ⟩
    · exact .inr ⟨q, rfl, hq, hZ⟩

omit [Finite s] [Nontrivial s] in
/-- **Lifts of the shifted attachment points of distinct roots.** Let `v a k`, for `a` in a type
`s`, be distinct components of `x k` without parent, all attached to the cylinder `j k`, at points
whose coordinates `(s_{a,k}, t_{a,k})` satisfy `s_{a,k} - τ k → s₀` and `t_{a,k} → t₀`, and let
`t₁ ∈ ℝ` be a lift of `t₀`. Then there are lifts `y a k ∈ ℝ × ℝ` of the shifted coordinates
`(s_{a,k} - τ k, t_{a,k})` that are pairwise distinct for every `k` and tend to `(s₀, t₁)`. -/
theorem exists_injective_tendsto_lift_of_parent_eq_none
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {s₀ : ℝ} {t₀ : AddCircle (1 : ℝ)}
    (hs₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k)
      atTop (𝓝 s₀))
    (ht₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) atTop
      (𝓝 t₀))
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) :
    ∃ y : s → ℕ → ℝ × ℝ,
      (∀ a k, (y a k).1 = (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k ∧
        ((y a k).2 : AddCircle (1 : ℝ)) =
          (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) ∧
      (∀ k, Injective (y · k)) ∧ ∀ a, Tendsto (y a) atTop (𝓝 (s₀, t₁)) := by
  -- Lift the coordinates `t` to `ℝ` so that the lifts converge to `t₁`.
  choose t' hcoe ht' using fun a ↦ AddCircle.exists_coe_eq_tendsto_of_tendsto (ht₁ ▸ ht₀ a)
  set y : s → ℕ → ℝ × ℝ := fun a k ↦
    ((cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k, t' a k) with hy
  -- The points `y · k` are distinct, as distinct roots are attached at distinct points.
  have hinj (k : ℕ) : Injective (y · k) :=
    (x k).domain.injective_of_cylinderCoord_attachmentPoint_eq (hv k) (hroot · k) (hj · k)
      (c := τ k) fun a ↦ Prod.ext (by simp [hy]) (hcoe a k).symm
  exact ⟨y, fun a k ↦ ⟨rfl, hcoe a k⟩, hinj, fun a ↦ (hs₀ a).prodMk_nhds (ht' a)⟩

/-- **Roots attached near one point that does not bubble, under constant levels.** Let `v a k`,
for `a` in a finite type `s` with at least two elements, be distinct components of `x k` without
parent, all attached to the cylinder `j k`, at points whose coordinates `(s_{a,k}, t_{a,k})`
satisfy `s_{a,k} - τ k → s₀` and `t_{a,k} → t₀`. Read `v a k` through `g a k`, which takes `∞` to
the node of `v a k` toward the cylinder, with a limit `L a` that does not bubble at `∞`. Let the
shifted cylinders `(s, t) ↦ (x k).cylinderMap (j k) (τ k + s, t)` converge to `w` off the
translates `Z + (0, m)` of a finite set `Z`, locally uniformly after the continuous injective map
`e`, and let `(s₀, t₁)` not be such a translate, for a lift `t₁ ∈ ℝ` of `t₀`.

Then there are lifts `y a k ∈ ℝ × ℝ` of the shifted coordinates `(s_{a,k} - τ k, t_{a,k})`, and
along a subsequence `φ` a rooted tree of bubble levels `T`, with its root at `(s₀, t₁)`, an
embedding `ι` of `s` into its levels, and centres `c` and scales `ε` of its levels, that form a
tree of rescaled differences of the points `y a` tending to `(s₀, t₁)`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`); and the limit sphere of every `v a`
takes at `∞` the value `w (s₀, t₁)`. -/
theorem exists_strictMono_bubbleLevelTree_of_parent_eq_none
    (L : ∀ a, SphereBubbleTreeLimit e (δ a) (η a) x (v a) (g a))
    (hL : ∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z)
    (hg : ∀ a k, g a k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v a k))).2)
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {s₀ : ℝ} {t₀ : AddCircle (1 : ℝ)}
    (hs₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k)
      atTop (𝓝 s₀))
    (ht₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) atTop
      (𝓝 t₀))
    (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun k ↦ e ∘ fun y : ℝ × ℝ ↦ (x k).cylinderMap (j k) (τ k + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) (hZ : (s₀, Int.fract t₁) ∉ Z) :
    ∃ y : s → ℕ → ℝ × ℝ,
      (∀ a k, (y a k).1 = (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k ∧
        ((y a k).2 : AddCircle (1 : ℝ)) =
          (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : BubbleLevelTree (s₀, t₁)) (ι : s ↪ T.ι)
      (c : T.ι → ℕ → ℝ × ℝ) (ε : T.ι → ℕ → ℝ),
      T.IsRescalingTree y (s₀, t₁) φ ι c ε ∧ ∀ a, (L a).w₀ ∞ = w (s₀, t₁) := by
  obtain ⟨y, hy, hinj, hlim⟩ :=
    exists_injective_tendsto_lift_of_parent_eq_none hv hroot hj hs₀ ht₀ ht₁
  obtain ⟨φ, hφ, T, ι, c, ε, hT⟩ := exists_strictMono_bubbleLevelTree_of_tendsto hinj hlim (s₀, t₁)
  exact ⟨y, hy, φ, hφ, T, ι, c, ε, hT,
    fun a ↦ (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a) (hs₀ a) (ht₀ a) he
      he_inj hw ht₁ hZ⟩

end Trajectory

end SymplecticGeometry.Floer

end

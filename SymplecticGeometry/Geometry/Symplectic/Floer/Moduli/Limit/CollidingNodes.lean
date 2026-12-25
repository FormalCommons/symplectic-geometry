/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereNode
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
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
leaves, satisfy the stability condition `two_le_natCard_of_sphere_eq` of
`SymplecticGeometry.Floer.BubblingLimit` at the added levels, and the added levels carry no
energy.

The points of distinct children of one component on it are distinct, and so are the attachment
points of distinct roots on one cylinder
(`SymplecticGeometry.Floer.TrajectoryDomain.eq_of_flagPointToward_eq_of_parent_eq_some` and
`SymplecticGeometry.Floer.TrajectoryDomain.eq_of_attachmentPoint_eq_of_parent_eq_none`), which the
tree of rescaled differences needs.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_some`:
  children of one sphere component whose points on it tend to a point that does not bubble.
* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_none`:
  roots attached to one cylinder whose shifted attachment points tend to a point that does not
  bubble.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 and Appendix D.
-/

public section

open Complex Filter Function OnePoint Set Topology TauCeti NodalGluing
open SymplecticGeometry.StableCurve
open scoped Manifold

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain}

/-- Two components that are not cylinders, whose branches toward their attached cylinders end at
the same component, at the same point of it, are equal. -/
theorem eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq {v₁ v₂ : {v // v ∉ range D.cylinders}}
    (ht : (serreGraph D.data).tgt (D.parentDart v₁) = (serreGraph D.data).tgt (D.parentDart v₂))
    (hf : (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v₁))).2 =
      (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v₂))).2) :
    v₁ = v₂ := by
  have h := flagPoint_injective D.data <| Sigma.ext ((serreGraph_src _).symm.trans <|
    (SerreGraph.src_rev _ _).trans <| ht.trans <| (SerreGraph.src_rev _ _).symm.trans <|
      serreGraph_src _) (heq_of_eq hf)
  have := congrArg (serreGraph D.data).src ((serreGraph D.data).rev_injective h)
  rw [src_parentDart, src_parentDart] at this
  exact Subtype.ext this

/-- **Distinct children are attached at distinct points.** Two children of one component `u`, at
the same point of `u`, are equal. -/
theorem eq_of_flagPointToward_eq_of_parent_eq_some {v₁ v₂ u : {v // v ∉ range D.cylinders}}
    (h₁ : D.parent v₁ = Option.some u) (h₂ : D.parent v₂ = Option.some u)
    (h : D.flagPointToward u.val v₁.val = D.flagPointToward u.val v₂.val) : v₁ = v₂ :=
  eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq
    ((parent_eq_some_iff.1 h₁).trans (parent_eq_some_iff.1 h₂).symm)
    (by rw [flagPoint_rev_parentDart_of_parent_eq_some h₁,
      flagPoint_rev_parentDart_of_parent_eq_some h₂, h])

/-- **Distinct roots are attached at distinct points.** Two components without parent, attached
to the cylinder of the same index at the same point, are equal. -/
theorem eq_of_attachmentPoint_eq_of_parent_eq_none {v₁ v₂ : {v // v ∉ range D.cylinders}}
    (h₁ : D.parent v₁ = none) (h₂ : D.parent v₂ = none)
    (hi : D.attachedIndex v₁ = D.attachedIndex v₂)
    (h : D.attachmentPoint v₁ = D.attachmentPoint v₂) : v₁ = v₂ := by
  refine eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq ?_ ?_
  · rw [parent_eq_none_iff.1 h₁, parent_eq_none_iff.1 h₂, ← cylinders_attachedIndex,
      ← cylinders_attachedIndex, hi]
  · rw [← attachmentPoint_of_parent_eq_none h₁, ← attachmentPoint_of_parent_eq_none h₂, h]

end TrajectoryDomain

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {s : Type} [Fintype s]
  {v : s → ∀ k, {v // v ∉ range (x k).domain.cylinders}}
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
an embedding `ι` of `s` into its levels, and centres `c` and scales `ε` of its levels, such that,
calling the levels outside the range of `ι` constant levels:

* the root is a constant level, every `ι a` is a leaf whose parent is a constant level;
* the scales of the constant levels are positive and tend to `0`, and the root's centres tend to
  `q`;
* a constant level `i` with parent `j` is found on `j` at the limit `T.w i` of the rescaled
  differences of their centres, and `ε i / ε j → 0`;
* the component `v a` is found on the parent `j` of `ι a` at the limit `T.w (ι a)` of the rescaled
  differences of `z a` and the centres of `j`;
* every constant level has at least two children;

and the limit sphere of every `v a` takes at `∞` the value of the limit sphere of `u` at `ζ`. -/
theorem exists_strictMono_bubbleLevelTree_of_parent_eq_some (hs : 1 < Fintype.card s)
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
      T.root ∉ range ι ∧ (∀ a i, T.parent i ≠ Option.some (ι a)) ∧
      (∀ a j, T.parent (ι a) = Option.some j → j ∉ range ι) ∧
      (∀ j ∉ range ι, (∀ k, 0 < ε j k) ∧ Tendsto (fun k ↦ ε j (φ k)) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ c T.root (φ k)) atTop (𝓝 (equivRealProdCLM q)) ∧
      (∀ i ∉ range ι, ∀ j, T.parent i = Option.some j →
        Tendsto (fun k ↦ (ε j (φ k))⁻¹ • (c i (φ k) - c j (φ k))) atTop (𝓝 (T.w i)) ∧
        Tendsto (fun k ↦ ε i (φ k) / ε j (φ k)) atTop (𝓝 0)) ∧
      (∀ a j, T.parent (ι a) = Option.some j →
        Tendsto (fun k ↦ (ε j (φ k))⁻¹ • (equivRealProdCLM (z a (φ k)) - c j (φ k))) atTop
          (𝓝 (T.w (ι a)))) ∧
      (∀ j ∉ range ι, 2 ≤ Nat.card {b // T.parent b = Option.some j}) ∧
      ∀ a, (Lv a).w₀ ∞ = Lu.w₀ (ζ' q) := by
  -- The points `z · k` are distinct, as distinct children are attached at distinct points.
  have hinj (k : ℕ) : Injective fun a ↦ equivRealProdCLM (z a k) := fun a b hab ↦
    hv k <| (x k).domain.eq_of_flagPointToward_eq_of_parent_eq_some (hp a k) (hp b k) <|
      (g' k).symm.injective <| (hz a k).trans <|
        (congrArg ζ' (equivRealProdCLM.injective hab)).trans (hz b k).symm
  obtain ⟨φ, hφ, T, ι, c, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_strictMono_bubbleLevelTree_of_tendsto hs hinj
      (fun a ↦ (equivRealProdCLM.continuous.tendsto q).comp (hzq a)) (equivRealProdCLM q)
  refine ⟨φ, hφ, T, ι, c, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    fun j hj ↦ let ⟨_, _, hne, h₁, h₂⟩ := h₈ j hj; T.two_le_natCard_of_parent_eq_some hne h₁ h₂,
    fun a ↦ (Lv a).w₀_infty_eq_of_parent_eq_some Lu he (hp a) (hg a) (h0 a) ?_ ?_⟩
  · simp_rw [hz]
    rcases hζ' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (continuous_coe.tendsto q).comp (hzq a)
    · exact ((contMDiff_invChart_symm (𝕜 := ℂ)).continuous.tendsto q).comp (hzq a)
  · rcases hζ' with ⟨rfl, hZ⟩ | ⟨rfl, hZ⟩
    · exact .inl ⟨q, rfl, hq, hZ⟩
    · exact .inr ⟨q, rfl, hq, hZ⟩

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
embedding `ι` of `s` into its levels, and centres `c` and scales `ε` of its levels, with the
properties of `exists_strictMono_bubbleLevelTree_of_parent_eq_some` for the points `y a` and the
point `(s₀, t₁)`; and the limit sphere of every `v a` takes at `∞` the value `w (s₀, t₁)`. -/
theorem exists_strictMono_bubbleLevelTree_of_parent_eq_none (hs : 1 < Fintype.card s)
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
      T.root ∉ range ι ∧ (∀ a i, T.parent i ≠ Option.some (ι a)) ∧
      (∀ a j, T.parent (ι a) = Option.some j → j ∉ range ι) ∧
      (∀ j ∉ range ι, (∀ k, 0 < ε j k) ∧ Tendsto (fun k ↦ ε j (φ k)) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ c T.root (φ k)) atTop (𝓝 (s₀, t₁)) ∧
      (∀ i ∉ range ι, ∀ j, T.parent i = Option.some j →
        Tendsto (fun k ↦ (ε j (φ k))⁻¹ • (c i (φ k) - c j (φ k))) atTop (𝓝 (T.w i)) ∧
        Tendsto (fun k ↦ ε i (φ k) / ε j (φ k)) atTop (𝓝 0)) ∧
      (∀ a j, T.parent (ι a) = Option.some j →
        Tendsto (fun k ↦ (ε j (φ k))⁻¹ • (y a (φ k) - c j (φ k))) atTop (𝓝 (T.w (ι a)))) ∧
      (∀ j ∉ range ι, 2 ≤ Nat.card {b // T.parent b = Option.some j}) ∧
      ∀ a, (L a).w₀ ∞ = w (s₀, t₁) := by
  -- Lift the coordinates `t` to `ℝ` so that the lifts converge to `t₁`.
  choose t' hcoe ht' using fun a ↦ AddCircle.exists_coe_eq_tendsto_of_tendsto (ht₁ ▸ ht₀ a)
  set y : s → ℕ → ℝ × ℝ := fun a k ↦
    ((cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k, t' a k) with hy
  -- The points `y · k` are distinct, as distinct roots are attached at distinct points.
  have hinj (k : ℕ) : Injective (y · k) := fun a b hab ↦ by
    obtain ⟨za, hza0, hza⟩ := (x k).domain.exists_attachmentPoint_eq_coe (v a k).property
    obtain ⟨zb, hzb0, hzb⟩ := (x k).domain.exists_attachmentPoint_eq_coe (v b k).property
    have hc : cylinderCoord ((x k).domain.attachmentPoint (v a k)) =
        cylinderCoord ((x k).domain.attachmentPoint (v b k)) := by
      simp only [hy, Prod.mk.injEq, sub_left_inj] at hab
      exact Prod.ext hab.1 (by rw [← hcoe, ← hcoe, hab.2])
    rw [hza, hzb, cylinderCoord_coe, cylinderCoord_coe] at hc
    refine hv k <| (x k).domain.eq_of_attachmentPoint_eq_of_parent_eq_none (hroot a k)
      (hroot b k) ((hj a k).trans (hj b k).symm) ?_
    rw [hza, hzb, Complex.cylinderCoord_injOn hza0 hzb0 hc]
  obtain ⟨φ, hφ, T, ι, c, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_strictMono_bubbleLevelTree_of_tendsto hs hinj
      (fun a ↦ (hs₀ a).prodMk_nhds (ht' a)) (s₀, t₁)
  exact ⟨y, fun a k ↦ ⟨rfl, hcoe a k⟩, φ, hφ, T, ι, c, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    fun j hj ↦ let ⟨_, _, hne, h₁, h₂⟩ := h₈ j hj; T.two_le_natCard_of_parent_eq_some hne h₁ h₂,
    fun a ↦ (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a) (hs₀ a) (ht₀ a) he
      he_inj hw ht₁ hZ⟩

end Trajectory

end SymplecticGeometry.Floer

end

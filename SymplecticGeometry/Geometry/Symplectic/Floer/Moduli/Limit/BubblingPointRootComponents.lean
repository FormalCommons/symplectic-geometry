/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentLevel
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.SortPoints

/-!
# The root components at a bubbling point of the limit cylinder, sorted onto its tree

Let `T` be the balanced, attached tree of spheres of shifted cylinders `u_k` at a bubbling point
`z` of their limit `v`, as in
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_none`
(`RootComponentLevel.lean`), and let finitely many root components, pairwise distinct at each
step, be attached to the cylinders at shifted points `y l k → z`. That theorem places each of
them, along one subsequence, on a level of `T`, in the neck between the limit cylinder and the
root of `T`, or in the neck above a level of `T` with a parent
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`).

This file sorts them, along a further subsequence, into the components of the neck at the root,
whose limits at the node are the limit of `v` at `z`, and the others, which carry the data
`SymplecticGeometry.Floer.BubbleLevelTree.IsLevelsAndNecks` on the levels of `T`: the points of
distinct components on one level are distinct at every step, and so are, in a neck, the points of
its components and its centre. These are the data that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`) takes. The points are those of the plane of the cylinder, seen as
finite points of the Riemann sphere, and the readings at a level are the level coordinates of
`T` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord`); the centres are the centres `T.s'` of
the levels.

## Proof

The theorem
`TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit`
(`BubbleTreeHang/SortPoints.lean`) sorts points placed in a tree of levels, setting apart those
of the neck at the root; it applies to `T` once the root components on one cylinder are known to
be attached at distinct points
(`TrajectoryDomain.eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none`).

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`:
  the root components at a bubbling point of the limit cylinder, sorted onto the levels and into
  the necks of its tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

open MeasureTheory Metric TauCeti NodalGluing
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The root components at a bubbling point of the limit cylinder, on the levels and in the
necks of its tree.** Take the setting of
`exists_pos_forall_exists_strictMono_level_of_parent_eq_none`: shifted cylinder maps
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` that converge to `v` off the translates of `Z`.
There is `η₁ > 0` with the following property.

Let `η < η₁`, `χ` a subsequence, `z ∈ Z` and `T` a tree of spheres of the rescalings of
`u_{χ k}` at `z`, balanced for `η`, whose spheres are attached to each other. Then `v` tends at
`z` to the value of the root sphere of `T` at `∞`. Let `a l k`, for `l` in a finite type, be
sphere components of `x k` with no parent, pairwise distinct for each `k`, attached to the
cylinder `i k` at points with the coordinates `(c_k + s, t)` for some `y l k = (s, t')` with `t`
the class of `t'`, where `y l k → z`, and whose values at their node toward the cylinder tend to
`q l`.

Then there is one subsequence `φ` along which, with `y' l = y l ∘ χ`:

* the components `l` of a set `r` fall in the neck between the limit cylinder and the root of
  `T`: the readings of `y' l` at the root of `T` tend to `∞`, and `q l` is the value of the root
  sphere at `∞`, that is, the limit of `v` at `z`;
* the others split into a set `s` and a set `t` with the data `BubbleLevelTree.IsLevelsAndNecks`
  of `T` and its spheres, for the points `y' l` seen as finite points of the Riemann sphere,
  their readings `T.levelCoord` at the levels of `T`, and the centres `T.s'` of the levels: the
  components of `s` on a level at a point that does not bubble, those of `t` in the neck above a
  level with a parent. -/
theorem exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hv : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      Tendsto v (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)) ∧
      ∀ ⦃κ : Type*⦄ [Finite κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ l k, OnePoint.cylinderCoord
        ((x k).domain.attachmentPoint (a l k)) =
          (c k + (y l k).1, ((y l k).2 : AddCircle (1 : ℝ)))) →
      (∀ l, Tendsto (y l) atTop (𝓝 z)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : Set κ,
        (∀ l ∈ r, Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ ν) (y l (χ (φ ν)))‖) atTop atTop ∧
          q l = T.sphere T.root ∞) ∧
        ∃ s t : Set {l // l ∉ r}, (∀ l, l ∈ s ∨ l ∈ t) ∧
          T.toBubbleLevelTree.IsLevelsAndNecks T.sphere
            (fun j n w ↦ T.levelCoord j n (equivRealProdCLM (affineChart w))) T.s'
            (fun (l : {l // l ∉ r}) n ↦ (equivRealProdCLM.symm (y l (χ n)) : OnePoint ℂ))
            (fun l : {l // l ∉ r} ↦ q l) φ s t := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_level_of_parent_eq_none he he_inj hZ hvper hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTa ↦ ⟨(H hη hχ hz T hTb hTa).1,
    fun κ _ a ha hpar hidx y hy hyz q hq ↦ ?_⟩⟩
  obtain ⟨φ, hφ, hL⟩ := (H hη hχ hz T hTb hTa).2 hpar hidx hy hyz hq
  -- Distinct root components on one cylinder are attached at distinct points.
  have hyinj (k : ℕ) : Injective (y · k) := fun l l' h ↦
    ha k ((x k).domain.eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none (hpar l k)
      (hpar l' k) (by rw [hidx, hidx]) (by rw [hy, hy, show y l k = y l' k from h]))
  obtain ⟨N, r, hr, s, t, hst, hD⟩ :=
    T.toBubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit (U := T.sphere)
      (fun j ↦ (T.prop j).eventually_pos.mono fun _ h ↦ h.ne') (Y := fun l k ↦ y l (χ k))
      (.of_forall fun k ↦ hyinj (χ k)) hφ.tendsto_atTop
      (fun l ↦ (hyz l).comp (hχ.comp hφ).tendsto_atTop) hL
  exact ⟨fun ν ↦ φ (ν + N), hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, r, hr, s, t, hst, hD⟩

end SymplecticGeometry.Floer.Trajectory

end

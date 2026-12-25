/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChildLevel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Neck
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates

/-!
# Root components whose attachment point tends to a bubbling point of the limit cylinder

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be shifted cylinder maps of Floer
trajectories that converge to a map `v` off the integer translates of a finite set `Z` of
bubbling points, and let `T` be a balanced tree of spheres of the rescalings of `u_{χ k}` at a
point `z ∈ Z`, as the theorem
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
of `CylinderBubbleTree/Sphere.lean` gives. Let `a` be sphere components of the `x_k` that are
roots of their forests of spheres, attached to the cylinders `i_k` at points whose coordinates,
shifted by `c_k` and with `t` lifted to `ℝ`, are `y_k → z`. These are the root components of
`Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
whose attachment point tends to a bubbling point; `AddCircle.exists_coe_eq_tendsto_of_tendsto`
lifts their coordinates `t`, which tend to a point of the circle, to reals that tend to a lift.

This file places them on `T`. Along a further subsequence, each one is seen at a finite point
off the bubbling points of a level of `T`, and the limit of its values at its node toward the
cylinder is the value of the sphere of that level there; or it falls in the neck between the
limit cylinder and the root of `T`, and that limit is the limit of `v` at `z`, which is also the
value of the root sphere at `∞`; or it falls in the neck between a level `i` and its child level
`j`, and that limit is the value of the sphere of `i` at the point `T.w j` and of the sphere of
`j` at `∞`. In the neck cases, these equalities are what a constant level at that value needs to
stay attached when it is inserted in the neck, as for the children of a sphere component in
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/ChildNeck.lean`; this file proves
the equalities and does not build that level.

The statement takes a countable family of root components and one subsequence for all of them,
so that the components found at the same point of the same level are found together.

## Proof

The proof follows that of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
(`ChildNeck.lean`), with the cylinders in place of the sphere component. The value of a root
component at its node toward its cylinder is the value of the cylinder at the attachment point
(`SymplecticGeometry.Floer.TrajectoryDomain.spherePoint_flagPoint_parentDart_of_parent_eq_none`),
as in the proof of
`SymplecticGeometry.Floer.Trajectory.eq_of_tendsto_sphereMap_parentDart_of_parent_eq_none`; so the
values `u_{χ k} (y_{χ k})` converge to the limits of the components. The descent through the
levels is `TauCeti.SmoothTwoForm.BubbleTreeSpheres.exists_strictMono_level`
(`ChildLevel.lean`), stated for any tree with convergent roots. In the necks, the values tend to
the sphere above: this is
`Trajectory.exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap`
(`CylinderBubbleTree/Neck.lean`), applied to the tree along the further subsequence
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_none`:
  the level or the neck of `T` in which each root component falls, with the limit of its values
  at its node toward the cylinder.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti NodalGluing
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The level or the neck of a tree of spheres of shifted cylinders at which root components
are placed, with their limits at the node.** Under the hypotheses of
`exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`, which converge to `v` off the translates of `Z`.
There is `η₁ > 0` with the following property.

Let `η < η₁`, `χ` a subsequence, `z ∈ Z` and `T` a tree of spheres of the rescalings of
`u_{χ k}` at `z`, for the structure `σ.J (ℓ (z.1))`, with the root of centres `0`, scales `1`,
point `z` and the mass `m z`, balanced for `η`, whose spheres are attached to each other. Let
`a l k`, for `l` in a countable type, be sphere components of `x k` with no parent, attached to
the cylinder `i k`, whose attachment points have the coordinates `(c_k + s, t)` for some
`y l k = (s, t')` with `t` the class of `t'`, where `y l k → z`, and whose values at their node
toward the cylinder tend to `q l`.

Then there is one subsequence `φ` along which, for every `l`, one of the following holds, where
`T.levelCoord j k` reads a point at the level `j` and `y'` stands for `y l ∘ χ ∘ φ`:

* the readings of `y'` at a level `j` tend to a point `p` that is not a bubbling point of `j`,
  and `q l` is the value of the sphere of `j` at `p`;
* the readings of `y'` at the root of `T` tend to `∞`, `v` tends to `q l` at `z`, and `q l` is
  the value of the root sphere at `∞`;
* the readings of `y'` at a level `j` tend to a bubbling point `T.w j'` of `j`, with child level
  `j'`, while the readings at `j'` tend to `∞`, and `q l` is the value of the sphere of `j` at
  `T.w j'`, which is also the value of the sphere of `j'` at `∞`. -/
theorem exists_pos_forall_exists_strictMono_level_of_parent_eq_none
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
      ∀ ⦃κ : Type*⦄ [Countable κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ l k, OnePoint.cylinderCoord
        ((x k).domain.attachmentPoint (a l k)) =
          (c k + (y l k).1, ((y l k).2 : AddCircle (1 : ℝ)))) →
      (∀ l, Tendsto (y l) atTop (𝓝 z)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l,
        (∃ j, ∃ p ∉ T.Z j, Tendsto (fun k ↦ T.levelCoord j (φ k) (y l (χ (φ k)))) atTop (𝓝 p) ∧
          q l = T.sphere j (equivRealProdCLM.symm p)) ∨
        (Tendsto (fun k ↦ ‖T.levelCoord T.root (φ k) (y l (χ (φ k)))‖) atTop atTop ∧
          Tendsto v (𝓝[≠] z) (𝓝 (q l)) ∧ q l = T.sphere T.root ∞) ∨
        ∃ j j', T.parent j' = Option.some j ∧ T.w j' ∈ T.Z j ∧
          Tendsto (fun k ↦ T.levelCoord j (φ k) (y l (χ (φ k)))) atTop (𝓝 (T.w j')) ∧
          Tendsto (fun k ↦ ‖T.levelCoord j' (φ k) (y l (χ (φ k)))‖) atTop atTop ∧
          q l = T.sphere j (equivRealProdCLM.symm (T.w j')) ∧ q l = T.sphere j' ∞ := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  obtain ⟨η₁, hη₁, hneck⟩ :=
    exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap he he_inj hZ hvper hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTa κ _ a hpar hidx y hy hyz q hq ↦ ?_⟩
  -- The value of a root component at its node toward its cylinder is the value of the shifted
  -- cylinder at the shifted attachment coordinates.
  have hval (l : κ) (k : ℕ) : (x k).sphereMap (a l k).property
      (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2 =
      (x k).cylinderMap (i k) (c k + (y l k).1, (y l k).2) := by
    rw [PreTrajectory.sphereMap_apply, PreTrajectory.cylinderMap_apply, ← hidx l k,
      (x k).domain.spherePoint_flagPoint_parentDart_of_parent_eq_none (hpar l k)
        (p := (c k + (y l k).1, (y l k).2)) (hy l k)]
  have hq' (l : κ) : Tendsto (fun k ↦ (x (χ k)).cylinderMap (i (χ k))
      (c (χ k) + (y l (χ k)).1, (y l (χ k)).2)) atTop (𝓝 (q l)) :=
    ((hq l).comp hχ.tendsto_atTop).congr fun k ↦ hval l (χ k)
  obtain ⟨φ, hφ, h⟩ := T.exists_strictMono_level hind (fun l k ↦ y l (χ k)) hq'
  -- Along `φ`, the values converge to `e (q l)`, and `T` is a tree of the rescalings along
  -- `χ ∘ φ`, balanced for `η`.
  have hqe (l : κ) : Tendsto (fun k ↦ e ((x (χ (φ k))).cylinderMap (i (χ (φ k)))
      (c (χ (φ k)) + (y l (χ (φ k))).1, (y l (χ (φ k))).2))) atTop (𝓝 (e (q l))) :=
    (hind.continuous.tendsto _).comp ((hq' l).comp hφ.tendsto_atTop)
  have hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄,
      IsConvergentRoot z s ε w → IsConvergentRoot z (s ∘ φ) (ε ∘ φ) w :=
    fun _ _ _ h ↦ h.comp_tendsto hφ.tendsto_atTop
  have hTb' := (T.isBalanced_compStrictMono_iff hφ hP).2 hTb
  obtain ⟨hvz, hroot, hlev⟩ := hneck hη (hχ.comp hφ) hz (T.compStrictMono hφ hP) hTb'
  refine ⟨φ, hφ, fun l ↦ (h l).imp id (Or.imp (fun hr ↦ ⟨hr, ?_⟩)
    fun ⟨j, j', hjj, hwj, hj, hj'⟩ ↦ ⟨j, j', hjj, hwj, hj, hj', ?_⟩)⟩
  · -- In the root neck, the values tend to the root sphere at `∞`.
    have hlim := hroot ((hyz l).comp (hχ.comp hφ).tendsto_atTop)
      (hr.congr fun k ↦ congrArg norm
        (T.levelCoord_compStrictMono hφ hP T.root k (y l (χ (φ k)))).symm)
    rw [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] at hlim hvz
    have hq'' := he_inj (tendsto_nhds_unique (hqe l) hlim)
    exact ⟨hq'' ▸ hvz, hq''⟩
  · -- In the neck below `j'`, the values tend to the sphere of `j` at `T.w j'`.
    have hlim := hlev hjj
      (by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono,
        SmoothTwoForm.BubbleTreeLevels.compStrictMono_w, comp_def] using hj)
      (by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono, comp_def] using hj')
    simp only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
      SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
      SmoothTwoForm.BubbleTreeLevels.compStrictMono_w] at hlim
    have hq'' := he_inj (tendsto_nhds_unique (hqe l) hlim)
    exact ⟨hq'', hq''.trans (hTa.apply_infty hjj).symm⟩

end SymplecticGeometry.Floer.Trajectory

end

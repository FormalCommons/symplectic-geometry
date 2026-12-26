/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentLevel
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAddRoot
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.AddRoot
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
(`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`).

## The components of the neck at the root, on a tree with a constant root

The components of the neck at the root carry no data on `T` itself. They are neck data on the
tree `T.addRoot z` (`BubbleTreeAddRoot.lean`), which has a new root level with the constant
sphere `T.sphere T.root ∞` above the root of `T`. The plane of the new root is that of the
cylinder, so the points `y l` of these components are read there unchanged, and there the centre
of the old root is `T.s' T.root`, because the root of `T` has the centres `0` and the scales `1`.
A point whose reading at the root of `T` tends to `∞` in norm is eventually distinct from that
centre. So, once the first terms of the subsequence are dropped,
`SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData.addRoot` and
`SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData.addRoot_of_parent_eq_some`
(`BubbleTreeHang/AddRoot.lean`) place every component on `T.addRoot z`, as
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` takes them:
level data for the components on levels, and neck data indexed by `t ⊕ r` for the others.

## Main results

* `TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`: distinct components without
  a parent on one cylinder are attached at points with distinct coordinates.
* `Trajectory.exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`:
  the root components at a bubbling point of the limit cylinder, sorted onto the levels and into
  the necks of its tree.
* `Trajectory.exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot`: the same
  components as level data and neck data on the tree with a new constant root above `T`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer

/-- **Distinct roots on one cylinder are attached at points with distinct coordinates.** Let
pairwise distinct components `a l` without a parent be attached to the cylinder `i` at points
with the cylinder coordinates `(c + (y l).1, t)`, where `t` is the class of `(y l).2`. Then the
points `y l` are pairwise distinct. -/
theorem TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq (D : TrajectoryDomain)
    {κ : Type*} {a : κ → {v // v ∉ range D.cylinders}} (ha : Injective a)
    (hpar : ∀ l, D.parent (a l) = none) {i : Fin (D.length + 1)}
    (hidx : ∀ l, D.attachedIndex (a l) = i) {c : ℝ} {y : κ → ℝ × ℝ}
    (hy : ∀ l, OnePoint.cylinderCoord (D.attachmentPoint (a l)) =
      (c + (y l).1, ((y l).2 : AddCircle (1 : ℝ)))) :
    Injective y := fun l l' h ↦
  ha (D.eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none (hpar l) (hpar l')
    (by rw [hidx, hidx]) (by rw [hy, hy, h]))

namespace Trajectory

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
  have hyinj (k : ℕ) : Injective (y · k) :=
    (x k).domain.injective_of_cylinderCoord_attachmentPoint_eq (ha k) (hpar · k) (hidx · k)
      (hy · k)
  obtain ⟨N, r, hr, s, t, hst, hD⟩ :=
    T.toBubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit (U := T.sphere)
      (fun j ↦ (T.prop j).eventually_pos.mono fun _ h ↦ h.ne') (Y := fun l k ↦ y l (χ k))
      (.of_forall fun k ↦ hyinj (χ k)) hφ.tendsto_atTop
      (fun l ↦ (hyz l).comp (hχ.comp hφ).tendsto_atTop) hL
  exact ⟨fun ν ↦ φ (ν + N), hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, r, hr, s, t, hst, hD⟩

/-- **The root components at a bubbling point of the limit cylinder, on the tree with a constant
root above the tree of the bubbling point.** Take the setting and the conclusion of
`exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`, and let
`T' = T.addRoot z` be the tree with a new root level above the root of `T`, whose sphere is the
constant map `T.sphere T.root ∞`, the other spheres being those of `T`; its levels are the new
root and the images of the levels of `T` by `T.addRootEmb z`. Then along one subsequence `φ`,
with `y' l = y l ∘ χ ∘ φ`:

* the components `l` of a set `r` fall in the neck between the limit cylinder and the root of
  `T`: the readings of `y' l` at the root of `T` tend to `∞`, and `q l = T.sphere T.root ∞`;
* the others split into disjoint sets `s` and `t`;
* the components `b` of `s` carry level data on `T'` (`BubbleLevelTree.IsLevelData`), on the
  images of levels `j b` of `T`, for the readings of `y' b` at `j b` and the values `q b`;
* there are levels `n' a` of `T` with parents `m' a`, for `a` in `t`, such that the components of
  `t` and of `r` carry neck data on `T'` (`BubbleLevelTree.IsNeckData`), indexed by `t ⊕ r`: each
  `a` of `t` above the image of `n' a`, with its readings at `m' a`, and each `l` of `r` above the
  image of the root of `T`, with the points `y' l` of the plane of the cylinder, which is the
  plane of the new root. Each of these levels has a parent in `T'`, the image of `m' a` or the new
  root, its sphere takes at `∞` the value `q` of the component, and the centres `p'` of the levels
  of `T'` are the centres `T.s'` of the levels of `T` along `φ` on the images of the levels of
  `T`. -/
theorem exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot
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
        ∃ s t : Set {l // l ∉ r}, Disjoint s t ∧ (∀ l, l ∈ s ∨ l ∈ t) ∧
          (∃ (j : s → T.ι) (q' : s → ℝ × ℝ),
            (T.addRoot z).IsLevelData (T.addRootSphere z T.sphere)
              (fun b ↦ T.addRootEmb z (j b)) (fun b ν ↦ T.levelCoord (j b) (φ ν) (y b (χ (φ ν))))
              q' fun b ↦ q b) ∧
          ∃ (n' m' : t → T.ι) (p' : (T.addRoot z).ι → ℕ → ℝ × ℝ),
            (∀ j ν, p' (T.addRootEmb z j) ν = T.s' j (φ ν)) ∧
            (∀ a : t ⊕ r, (T.addRoot z).parent
                (Sum.elim (fun a ↦ T.addRootEmb z (n' a)) (fun _ : r ↦ T.addRootEmb z T.root) a) =
              Option.some
                (Sum.elim (fun a ↦ T.addRootEmb z (m' a)) (fun _ ↦ (T.addRoot z).root) a)) ∧
            (∀ a : t ⊕ r, T.addRootSphere z T.sphere
                (Sum.elim (fun a ↦ T.addRootEmb z (n' a)) (fun _ : r ↦ T.addRootEmb z T.root) a)
                ∞ = q (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a)) ∧
            (T.addRoot z).IsNeckData
              (Sum.elim (fun a ↦ T.addRootEmb z (n' a)) fun _ : r ↦ T.addRootEmb z T.root) p'
              (Sum.elim (fun a ν ↦ T.levelCoord (m' a) (φ ν) (y a (χ (φ ν))))
                fun l ν ↦ y l (χ (φ ν))) := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none he he_inj hZ hvper
      hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTa ↦ ⟨(H hη hχ hz T hTb hTa).1,
    fun κ _ a ha hpar hidx y hy hyz q hq ↦ ?_⟩⟩
  obtain ⟨φ, hφ, r, hr, s, t, hst, hD⟩ := (H hη hχ hz T hTb hTa).2 ha hpar hidx hy hyz hq
  -- At the centre of the root of `T`, the reading at the root is `0`, so a point of the neck at
  -- the root eventually differs from that centre.
  have hne : ∀ᶠ ν in atTop, ∀ l : r, y l (χ (φ ν)) ≠ T.s' T.root (φ ν) :=
    eventually_all.2 fun l ↦ ((hr l l.property).1.eventually_gt_atTop 0).mono fun ν hν h ↦ by
      simp [SmoothTwoForm.BubbleTreeLevels.levelCoord_def, h] at hν
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  have hD' := hD.add N
  obtain ⟨j, q', hj⟩ := hD'.exists_isLevelData
  obtain ⟨n', m', hnm, hqn, hn⟩ := hD'.exists_isNeckData
  set p' : (T.addRoot z).ι → ℕ → ℝ × ℝ :=
    extend (T.addRootEmb z) (fun j ν ↦ T.s' j (φ (ν + N))) fun _ _ ↦ 0
  have hp' (j : T.ι) : p' (T.addRootEmb z j) = fun ν ↦ T.s' j (φ (ν + N)) :=
    (T.addRootEmb z).injective.extend_apply _ _ j
  have hφN : StrictMono fun ν ↦ φ (ν + N) := hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N
  obtain ⟨hpar', -, hneck⟩ := hn.addRoot_of_parent_eq_some hnm
    (z' := fun (l : r) ν ↦ y l (χ (φ (ν + N))))
    (fun ν ↦ ((x _).domain.injective_of_cylinderCoord_attachmentPoint_eq (ha _) (hpar · _)
      (hidx · _) (hy · _)).comp Subtype.val_injective)
    (fun l ν ↦ hN (ν + N) (Nat.le_add_left N ν) l)
    (by simpa [comp_def] using (T.isBubbleLevel T.root).tendsto_center.comp hφN.tendsto_atTop)
    (fun l ↦ (hyz l).comp (hχ.comp hφN).tendsto_atTop) z hp' T.sphere
  refine ⟨fun ν ↦ φ (ν + N), hφN, r,
    fun l hl ↦ ⟨(hr l hl).1.comp (tendsto_add_atTop_nat N), (hr l hl).2⟩, s, t, hD.disjoint, hst,
    ⟨j, q', by simpa using hj.addRoot z⟩, n', m', p', fun j ν ↦ by rw [hp'], hpar',
    fun a ↦ ?_, by simpa using hneck⟩
  rcases a with a | l
  · simp [hqn a]
  · simp [(hr l l.property).2]

end Trajectory

end SymplecticGeometry.Floer

end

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
(`RootComponentLevel.lean`), read along a subsequence `χ`, and let finitely many root components
of the `x_{χ k}`, pairwise distinct at each step, be attached to the cylinders at shifted points
`y l k → z`. That theorem places each of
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
the levels. The readings of the points of a component in a neck, at the level above that neck,
tend to `∞` in norm.

## Proof

The theorem
`TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit`
(`BubbleTreeHang/SortPoints.lean`) sorts points placed in a tree of levels, setting apart those
of the neck at the root; it applies to `T` once the root components on one cylinder are known to
be attached at distinct points
(`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`, in
`Trajectory/Coordinates.lean`).

## The place of a component

The sorting does not choose where a component goes: the limits of its readings decide it. A
sequence of points is seen at one point of one level at most
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.eq_and_eq_of_tendsto_levelCoord`), falls in no neck
when it is seen at a level
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.not_tendsto_levelCoord_of_tendsto_norm_levelCoord`),
and falls in one neck at most
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.eq_of_tendsto_norm_levelCoord`), the levels of `T`
being read along the subsequence (`TauCeti.SmoothTwoForm.BubbleTreeLevels.compStrictMono`). So
a component whose readings have the limits of one of these places is placed there by both
theorems below.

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

* `Trajectory.exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`:
  the root components at a bubbling point of the limit cylinder, sorted onto the levels and into
  the necks of its tree, each at the place that the limits of its readings give.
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
sphere components of `x (χ k)` with no parent, pairwise distinct for each `k`, attached to the
cylinder `i (χ k)` at points with the coordinates `(c_{χ k} + s, t)` for some `y l k = (s, t')`
with `t` the class of `t'`, where `y l k → z` (`TrajectoryDomain.IsAttachmentLift`), and whose
values at their node toward the cylinder tend to `q l`.

Then there is one subsequence `φ` along which:

* the components `l` of a set `r` fall in the neck between the limit cylinder and the root of
  `T`: the readings of `y l` at the root of `T` tend to `∞`, and `q l` is the value of the root
  sphere at `∞`, that is, the limit of `v` at `z`;
* the others split into a set `s` and a set `t` with the data `BubbleLevelTree.IsLevelsAndNecks`
  of `T` and its spheres, for the points `y l` seen as finite points of the Riemann sphere,
  their readings `T.levelCoord` at the levels of `T`, and the centres `T.s'` of the levels: the
  components of `s` on a level at a point that does not bubble, those of `t` in the neck above a
  level `n' a` with a parent, at which the readings of `y a` tend to `∞`;
* the place of each component is determined by the limits of its readings: one whose readings at
  a level `o` tend to a point `w ∉ T.Z o` is in `s`, on the level `o` at the point `w`; one whose
  readings at the root of `T` tend to `∞` is in `r`; and one whose readings at the parent of a
  level `o` tend to `T.w o`, and at `o` to `∞`, is in `t`, in the neck above `o`. -/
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
      ∀ ⦃κ : Type*⦄ [Finite κ] ⦃a : κ → ∀ k, {v // v ∉ range (x (χ k)).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x (χ k)).domain.parent (a l k) = none) →
      (∀ l k, (x (χ k)).domain.attachedIndex (a l k) = i (χ k)) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ l, TrajectoryDomain.IsAttachmentLift
        (fun k ↦ (x (χ k)).domain) (a l) (fun k ↦ c (χ k)) z (y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x (χ k)).sphereMap (a l k).property
        (flagPoint (x (χ k)).domain.data ((x (χ k)).domain.parentDart (a l k))).2) atTop
          (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : Set κ,
        (∀ l ∈ r, Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ ν) (y l (φ ν))‖) atTop atTop ∧
          q l = T.sphere T.root ∞) ∧
        ∃ (s t : Set {l // l ∉ r}) (j : s → T.ι) (q' : s → ℝ × ℝ) (n' m' : t → T.ι),
          (∀ l, l ∈ s ∨ l ∈ t) ∧
          T.toBubbleLevelTree.IsLevelsAndNecks T.sphere
            (fun o ν w ↦ T.levelCoord o ν (equivRealProdCLM (affineChart w))) T.s'
            (fun (l : {l // l ∉ r}) ν ↦ (equivRealProdCLM.symm (y l ν) : OnePoint ℂ))
            (fun l : {l // l ∉ r} ↦ q l) φ s t j q' n' m' ∧
          (∀ a : t, Tendsto (fun ν ↦ ‖T.levelCoord (n' a) (φ ν) (y a (φ ν))‖) atTop atTop) ∧
          (∀ l (o : T.ι) (w : ℝ × ℝ), w ∉ T.Z o →
            Tendsto (fun ν ↦ T.levelCoord o (φ ν) (y l (φ ν))) atTop (𝓝 w) →
            ∃ (hl : l ∉ r) (hs : ⟨l, hl⟩ ∈ s), j ⟨_, hs⟩ = o ∧ q' ⟨_, hs⟩ = w) ∧
          (∀ l, Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ ν) (y l (φ ν))‖) atTop atTop → l ∈ r) ∧
          ∀ l (o p : T.ι), T.parent o = Option.some p →
            Tendsto (fun ν ↦ T.levelCoord p (φ ν) (y l (φ ν))) atTop (𝓝 (T.w o)) →
            Tendsto (fun ν ↦ ‖T.levelCoord o (φ ν) (y l (φ ν))‖) atTop atTop →
            ∃ (hl : l ∉ r) (ht : ⟨l, hl⟩ ∈ t), n' ⟨_, ht⟩ = o := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_level_of_parent_eq_none he he_inj hZ hvper hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTa ↦ ⟨(H hη hχ hz T hTb hTa).1,
    fun κ _ a ha hpar hidx y hy q hq ↦ ?_⟩⟩
  obtain ⟨φ, hφ, hL⟩ := (H hη hχ hz T hTb hTa).2 hpar hidx hy hq
  have hyinj (k : ℕ) : Injective (y · k) :=
    (x (χ k)).domain.injective_of_cylinderCoord_attachmentPoint_eq (ha k) (hpar · k) (hidx · k)
      fun l ↦ (hy l).cylinderCoord_eq k
  obtain ⟨N, r, hr, s, t, j, q', n', m', hst, hD, hdiv⟩ :=
    T.toBubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit (U := T.sphere)
      T.eventually_ε_ne_zero_of_isConvergentRoot (Y := y)
      (.of_forall hyinj) hφ.tendsto_atTop (fun l ↦ (hy l).tendsto.comp hφ.tendsto_atTop) hL
  have hφ' : StrictMono fun ν ↦ φ (ν + N) := hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N
  refine ⟨fun ν ↦ φ (ν + N), hφ', r, hr, s, t, j, q', n', m', hst, hD, hdiv, ?_⟩
  -- The levels of `T` read along the subsequence, to which the lemmas on the uniqueness of the
  -- place of a moving point apply.
  let S := T.toBubbleTreeLevels.compStrictMono hφ' (IsConvergentRoot.comp_strictMono hφ')
  have hε : ∀ i, ∀ᶠ ν in atTop, S.ε i ν ≠ 0 := S.eventually_ε_ne_zero_of_isConvergentRoot
  have hroot (Y : ℕ → ℝ × ℝ) (i : T.ι) (hi : S.parent T.root = Option.some i) :
      Tendsto (fun ν ↦ S.levelCoord i ν (Y ν)) atTop (𝓝 (S.w T.root)) := by
    simp [S, BubbleLevelTree.parent_root] at hi
  -- The data of the components on levels, in necks and in the neck at the root, read by `S`.
  have hsT (b : s) : Tendsto (fun ν ↦ S.levelCoord (j b) ν (y b (φ (ν + N)))) atTop
      (𝓝 (q' b)) := by
    simpa [S, affineChart_coe] using hD.isLevelData.tendsto b
  have hsw (b : s) (c : T.ι) (hc : S.parent c = Option.some (j b)) : S.w c ≠ q' b :=
    hD.isLevelData.w_ne b c (by simpa [S] using hc)
  have htT (a : t) (i : T.ι) (hi : S.parent (n' a) = Option.some i) :
      Tendsto (fun ν ↦ S.levelCoord i ν (y a (φ (ν + N)))) atTop (𝓝 (S.w (n' a))) := by
    have hi' : i = m' a := Option.some_injective _
      ((show Option.some i = T.parent (n' a) by simpa [S] using hi.symm).trans (hD.parent_eq a))
    simpa [S, affineChart_coe, hi'] using hD.isNeckData.tendsto a
  have htn (a : t) : Tendsto (fun ν ↦ ‖S.levelCoord (n' a) ν (y a (φ (ν + N)))‖) atTop atTop := by
    simpa [S] using hdiv a
  have hrT (l : κ) (hl : l ∈ r) :
      Tendsto (fun ν ↦ ‖S.levelCoord T.root ν (y l (φ (ν + N)))‖) atTop atTop := by
    simpa [S] using (hr l hl).1
  -- Each component falls in the neck at the root, on a level, or in a neck above a level.
  have hcases (l : κ) : l ∈ r ∨ ∃ hl : l ∉ r, (⟨l, hl⟩ : {l // l ∉ r}) ∈ s ∨ ⟨l, hl⟩ ∈ t := by
    by_cases hl : l ∈ r
    · exact .inl hl
    · exact .inr ⟨hl, hst ⟨l, hl⟩⟩
  refine ⟨fun l o w hw hlim ↦ ?_, fun l hlim ↦ ?_, fun l o p hop hlim hdiv' ↦ ?_⟩
  · -- A component seen at a level `o` off its bubbling points is on that level.
    have hlim' : Tendsto (fun ν ↦ S.levelCoord o ν (y l (φ (ν + N)))) atTop (𝓝 w) := by
      simpa [S] using hlim
    have hw' (c : T.ι) (hc : S.parent c = Option.some o) : S.w c ≠ w := fun e ↦
      hw (by simpa [S] using e ▸ S.mapsTo_w o hc)
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · exact (S.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε (hrT l hl) (hroot _) hw'
        hlim').elim
    · obtain ⟨h₁, h₂⟩ := S.eq_and_eq_of_tendsto_levelCoord hε (hsT ⟨_, hs⟩) hlim' (hsw ⟨_, hs⟩)
        hw'
      exact ⟨hl, hs, h₁, h₂⟩
    · exact (S.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε (htn ⟨_, ht⟩)
        (htT ⟨_, ht⟩) hw' hlim').elim
  · -- A component whose readings at the root tend to `∞` is in the neck at the root.
    have hlim' : Tendsto (fun ν ↦ ‖S.levelCoord T.root ν (y l (φ (ν + N)))‖) atTop atTop := by
      simpa [S] using hlim
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · exact hl
    · exact (S.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε hlim' (hroot _)
        (hsw ⟨_, hs⟩) (hsT ⟨_, hs⟩)).elim
    · have h := S.eq_of_tendsto_norm_levelCoord hε hlim' (hroot _) (htn ⟨_, ht⟩) (htT ⟨_, ht⟩)
      have hpar := hD.parent_eq ⟨_, ht⟩
      rw [← h, BubbleLevelTree.parent_root] at hpar
      exact (Option.some_ne_none _ hpar.symm).elim
  · -- A component in the neck above a level `o` with a parent is in that neck.
    have hlim' : Tendsto (fun ν ↦ S.levelCoord p ν (y l (φ (ν + N)))) atTop (𝓝 (S.w o)) := by
      simpa [S] using hlim
    have hdiv'' : Tendsto (fun ν ↦ ‖S.levelCoord o ν (y l (φ (ν + N)))‖) atTop atTop := by
      simpa [S] using hdiv'
    have hp (i : T.ι) (hi : S.parent o = Option.some i) :
        Tendsto (fun ν ↦ S.levelCoord i ν (y l (φ (ν + N)))) atTop (𝓝 (S.w o)) := by
      have hi' : i = p := Option.some_injective _
        ((show Option.some i = T.parent o by simpa [S] using hi.symm).trans hop)
      exact hi' ▸ hlim'
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · have h := S.eq_of_tendsto_norm_levelCoord hε (hrT l hl) (hroot _) hdiv'' hp
      rw [← h, BubbleLevelTree.parent_root] at hop
      exact (Option.some_ne_none _ hop.symm).elim
    · exact (S.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε hdiv'' hp (hsw ⟨_, hs⟩)
        (hsT ⟨_, hs⟩)).elim
    · exact ⟨hl, ht, S.eq_of_tendsto_norm_levelCoord hε (htn ⟨_, ht⟩) (htT ⟨_, ht⟩) hdiv'' hp⟩

/-- **The root components at a bubbling point of the limit cylinder, on the tree with a constant
root above the tree of the bubbling point.** Take the setting and the conclusion of
`exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`, and let
`T' = T.addRoot z` be the tree with a new root level above the root of `T`, whose sphere is the
constant map `T.sphere T.root ∞`, the other spheres being those of `T`; its levels are the new
root and the images of the levels of `T` by `T.addRootEmb z`. Then along one subsequence `φ`,
with `y' l = y l ∘ φ`:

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
  `T`;
* the readings of the points of each neck at the level above it tend to `∞`: those of `y' a`
  at `n' a`, for `a` in `t`, and those of `y' l` at the root of `T`, for `l` in `r`;
* as in `exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none`, the limits of
  the readings of a component determine its place: at a level `o` at a point `w ∉ T.Z o`, in `s`
  with `j b = o` and `q' b = w`; at the root of `T` tending to `∞`, in `r`; at the parent of a
  level `o` tending to `T.w o` and at `o` tending to `∞`, in `t` with `n' a = o`. -/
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
      ∀ ⦃κ : Type*⦄ [Finite κ] ⦃a : κ → ∀ k, {v // v ∉ range (x (χ k)).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x (χ k)).domain.parent (a l k) = none) →
      (∀ l k, (x (χ k)).domain.attachedIndex (a l k) = i (χ k)) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ l, TrajectoryDomain.IsAttachmentLift
        (fun k ↦ (x (χ k)).domain) (a l) (fun k ↦ c (χ k)) z (y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x (χ k)).sphereMap (a l k).property
        (flagPoint (x (χ k)).domain.data ((x (χ k)).domain.parentDart (a l k))).2) atTop
          (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : Set κ,
        (∀ l ∈ r, Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ ν) (y l (φ ν))‖) atTop atTop ∧
          q l = T.sphere T.root ∞) ∧
        (∀ l, Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ ν) (y l (φ ν))‖) atTop atTop → l ∈ r) ∧
        ∃ s t : Set {l // l ∉ r}, Disjoint s t ∧ (∀ l, l ∈ s ∨ l ∈ t) ∧
          (∃ (j : s → T.ι) (q' : s → ℝ × ℝ),
            (T.addRoot z).IsLevelData (T.addRootSphere z T.sphere)
              (fun b ↦ T.addRootEmb z (j b)) (fun b ν ↦ T.levelCoord (j b) (φ ν) (y b (φ ν)))
              q' (fun b ↦ q b) ∧
            ∀ l (o : T.ι) (w : ℝ × ℝ), w ∉ T.Z o →
              Tendsto (fun ν ↦ T.levelCoord o (φ ν) (y l (φ ν))) atTop (𝓝 w) →
              ∃ (hl : l ∉ r) (hs : ⟨l, hl⟩ ∈ s), j ⟨_, hs⟩ = o ∧ q' ⟨_, hs⟩ = w) ∧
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
              (Sum.elim (fun a ν ↦ T.levelCoord (m' a) (φ ν) (y a (φ ν)))
                fun l ν ↦ y l (φ ν)) ∧
            (∀ a : t ⊕ r, Tendsto (fun ν ↦ ‖T.levelCoord (Sum.elim n' (fun _ ↦ T.root) a) (φ ν)
              (y (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a) (φ ν))‖) atTop atTop) ∧
            ∀ l (o p : T.ι), T.parent o = Option.some p →
              Tendsto (fun ν ↦ T.levelCoord p (φ ν) (y l (φ ν))) atTop (𝓝 (T.w o)) →
              Tendsto (fun ν ↦ ‖T.levelCoord o (φ ν) (y l (φ ν))‖) atTop atTop →
              ∃ (hl : l ∉ r) (ht : ⟨l, hl⟩ ∈ t), n' ⟨_, ht⟩ = o := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_isLevelsAndNecks_of_parent_eq_none he he_inj hZ hvper
      hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTa ↦ ⟨(H hη hχ hz T hTb hTa).1,
    fun κ _ a ha hpar hidx y hy q hq ↦ ?_⟩⟩
  obtain ⟨φ, hφ, r, hr, s, t, j, q', n', m', hst, hD, hdiv, hlev, hroot, hneck⟩ :=
    (H hη hχ hz T hTb hTa).2 ha hpar hidx hy hq
  -- At the centre of the root of `T`, the reading at the root is `0`, so a point of the neck at
  -- the root eventually differs from that centre.
  have hne : ∀ᶠ ν in atTop, ∀ l : r, y l (φ ν) ≠ T.s' T.root (φ ν) :=
    eventually_all.2 fun l ↦ ((hr l l.property).1.eventually_gt_atTop 0).mono fun ν hν h ↦ by
      simp [SmoothTwoForm.BubbleTreeLevels.levelCoord_root, h] at hν
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  have hD' := hD.add N
  set p' : (T.addRoot z).ι → ℕ → ℝ × ℝ :=
    extend (T.addRootEmb z) (fun j ν ↦ T.s' j (φ (ν + N))) fun _ _ ↦ 0
  have hp' (j : T.ι) : p' (T.addRootEmb z j) = fun ν ↦ T.s' j (φ (ν + N)) :=
    (T.addRootEmb z).injective.extend_apply _ _ j
  have hφN : StrictMono fun ν ↦ φ (ν + N) := hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N
  obtain ⟨hpar', -, hneck'⟩ := hD'.isNeckData.addRoot_of_parent_eq_some hD'.parent_eq
    (z' := fun (l : r) ν ↦ y l (φ (ν + N)))
    (fun ν ↦ ((x _).domain.injective_of_cylinderCoord_attachmentPoint_eq (ha _) (hpar · _)
      (hidx · _) fun l ↦ (hy l).cylinderCoord_eq _).comp Subtype.val_injective)
    (fun l ν ↦ hN (ν + N) (Nat.le_add_left N ν) l)
    (by simpa [comp_def] using (T.isBubbleLevel T.root).tendsto_center.comp hφN.tendsto_atTop)
    (fun l ↦ (hy l).tendsto.comp hφN.tendsto_atTop) z hp' T.sphere
  have hsh := tendsto_add_atTop_nat N
  refine ⟨fun ν ↦ φ (ν + N), hφN, r, fun l hl ↦ ⟨(hr l hl).1.comp hsh, (hr l hl).2⟩,
    fun l h ↦ hroot l ((tendsto_add_atTop_iff_nat N).1 h), s, t, hD.disjoint, hst,
    ⟨j, q', by simpa using hD'.isLevelData.addRoot z,
      fun l o w hw h ↦ hlev l o w hw ((tendsto_add_atTop_iff_nat N).1 h)⟩, n', m', p',
    fun j ν ↦ by rw [hp'], hpar', fun a ↦ ?_, by simpa using hneck', fun a ↦ ?_,
    fun l o p hop h h' ↦ hneck l o p hop ((tendsto_add_atTop_iff_nat N).1 h)
      ((tendsto_add_atTop_iff_nat N).1 h')⟩ <;> rcases a with a | l
  · simp [hD'.apply_eq a]
  · simp [(hr l l.property).2]
  · exact (hdiv a).comp hsh
  · exact (hr l l.property).1.comp hsh

end SymplecticGeometry.Floer.Trajectory

end

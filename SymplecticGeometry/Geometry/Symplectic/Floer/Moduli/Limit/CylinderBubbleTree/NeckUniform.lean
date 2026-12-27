/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Neck
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Subsequence

/-!
# The necks of the trees of spheres at the bubbling points of shifted cylinders have small images

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories, with bubbling points `z ∈ Z` of masses `m z`, and let `T` be a balanced tree
of spheres of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z`, along a subsequence `χ`, as
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
gives. For a gap of `T` below a threshold chosen before the subsequence and the tree, this file
shows that the `u_{χ k}` map the neck annuli of `T` into small balls, measured through `e`,
uniformly in the point of the annulus, for all large `k`:

* the root neck: the points `y` with `dist y z ≤ ρ` whose reading at the root of `T` has norm at
  least `C` are mapped near the value of the root sphere at `∞`;
* the neck below a level `b` with parent `a`: the points whose reading at `a` lies within `ρ` of
  the point `T.w b` at which `b` is found, and whose reading at `b` has norm at least `C`, are
  mapped near the value of the sphere of `a` at `T.w b`, which is that of the sphere of `b` at
  `∞` when the spheres of `T` are attached to each other.

Every `ρ > 0` small enough and `C` large enough serve. This is the counterpart for trajectory
cylinders of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NeckUniform`, which
does the same for the trees of the readings of a sphere component.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_forall_dist_lt_sphere_root_cylinderMap`: the root neck, for a
  tree of any structure `J₀`;
* `exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some_cylinderMap`: the neck
  below one level, for a tree of a given structure `J₀`;
* `exists_pos_forall_eventually_forall_dist_lt_cylinderMap`: one threshold for the gap, and radii
  `ρ` and `C` that serve for the root neck and for the necks below all the levels of `T` at once,
  for the attached trees of the structures `σ.J (ℓ (z.1))`.

## Proof

The proofs adapt those of the library's
`exists_pos_forall_eventually_forall_dist_lt_sphere_root_of_chartBubbleTreeLimit`,
`exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some` and
`exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/NeckUniform.lean`).
The radii are found by contradiction
(`Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt`): bad points along a
further subsequence `φ` are moving points in the neck of the tree `T.compStrictMono` along `φ`,
whose values tend to the attaching point by the pointwise statements
`exists_pos_forall_tendsto_sphere_root_cylinderMap` and
`exists_pos_forall_tendsto_sphere_of_parent_eq_some_cylinderMap`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/CylinderBubbleTree/Neck.lean`),
applied to the subsequence `χ ∘ φ`. Their thresholds do not depend on the subsequence. The tree
has finitely many levels, so one `ρ` and one `C` serve for all of them, and `Z` is finite, so one
threshold serves for the structures `σ.J (ℓ (z.1))`, `z ∈ Z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The root neck of a tree of spheres of shifted cylinders has a small image.** Under the
hypotheses of `exists_pos_forall_tendsto_sphere_root_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and any structure `J₀`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and the mass `m z`, balanced for `η`. Then, for every `ε > 0`, every small enough `ρ > 0` and
every large enough `C`, for all large `k`, every point `y` with `dist y z ≤ ρ` whose reading at
the root of `T` has norm at least `C` is mapped by `u_{χ k}` within `ε` of the root sphere at
`∞`, measured through `e`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_root_cylinderMap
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
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄
        (T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)), T.IsBalanced η →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ y,
        dist y z ≤ ρ → C ≤ ‖T.levelCoord T.root k y‖ →
        dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
          (e (T.sphere T.root ∞)) < ε := by
  obtain ⟨δ, hδ, hroot⟩ :=
    exists_pos_forall_tendsto_sphere_root_cylinderMap he he_inj hZ hvper hvint hm
  refine ⟨δ, hδ, fun η hη χ hχ z hz J₀ T hT ε hε ↦ ?_⟩
  refine Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt
    (r := fun _ y ↦ y) (s := fun k y ↦ ‖T.levelCoord T.root k y‖)
    (f := fun k y ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
    (fun φ hφ y hy hy' ↦ ?_) hε
  -- Along `φ`, `T` is a balanced tree of the rescalings of the shifted cylinders along `χ ∘ φ`.
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hφ
  have hlim := hroot hη (hχ.comp hφ) hz (T.compStrictMono hφ hP)
    ((T.isBalanced_compStrictMono_iff hφ hP).2 hT) hy
    ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hy')
  rwa [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] at hlim

/-- **The neck below a level of a tree of spheres of shifted cylinders has a small image.** Let
`e` be an injective `C¹` map, `x_k` trajectories, `i_k` cylinders of them, `c_k` reals, `Z` a
finite set and `J₀` a structure on `M`, and write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`
and `K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be any sequence of indices, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and the structure `J₀`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and any mass, balanced for `η`, and let `a`, `b` be levels with `T.parent b = some a`. Then, for
every `ε > 0`, every small enough `ρ > 0` and every large enough `C`, for all large `k`, every
point whose reading at `a` lies within `ρ` of `T.w b` and whose reading at `b` has norm at least
`C` is mapped by `u_{χ k}` within `ε` of the sphere of `a` at `T.w b`, read in the complex
coordinate and measured through `e`. When the spheres of `T` are attached to each other, that is
the sphere of `b` at `∞`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
    (i : (k : ℕ) → Fin ((x k).domain.length + 1)) (c : ℕ → ℝ) (Z : Finset (ℝ × ℝ))
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃m : ℝ⦄ (T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m), T.IsBalanced η →
      ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ y,
        dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
        dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
          (e (T.sphere a (equivRealProdCLM.symm (T.w b)))) < ε := by
  obtain ⟨δ, hδ, hpar⟩ :=
    exists_pos_forall_tendsto_sphere_of_parent_eq_some_cylinderMap he he_inj i c Z J₀
  refine ⟨δ, hδ, fun η hη χ z hz m T hT a b hab ε hε ↦ ?_⟩
  refine Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt
    (r := fun k y ↦ T.levelCoord a k y) (s := fun k y ↦ ‖T.levelCoord b k y‖)
    (f := fun k y ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
    (fun φ hφ y hy hy' ↦ ?_) hε
  -- Along `φ`, `T` is a balanced tree of the rescalings of the shifted cylinders along `χ ∘ φ`.
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hφ
  have hlim := hpar hη (χ := χ ∘ φ) hz (T.compStrictMono hφ hP)
    ((T.isBalanced_compStrictMono_iff hφ hP).2 hT) hab (y := y)
    (by rw [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_w,
      SmoothTwoForm.BubbleTreeSpheres.tendsto_levelCoord_compStrictMono_iff]; exact hy)
    ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hy')
  rwa [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
    SmoothTwoForm.BubbleTreeSpheres.compStrictMono_w] at hlim

/-- **The necks of a tree of spheres of shifted cylinders have small images.** Under the
hypotheses of `exists_pos_forall_tendsto_sphere_root_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and the structure `σ.J (ℓ (z.1))`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and the mass `m z`, balanced for `η`, whose spheres are attached to each other, such as the tree
of
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`.
Then, for every `ε > 0`, every small enough `ρ > 0` and every large enough `C`, for all large
`k`, the map `u_{χ k}` sends, within `ε` measured through `e`:

* every point `y` with `dist y z ≤ ρ` whose reading at the root of `T` has norm at least `C` near
  the root sphere at `∞`;
* for all levels `a`, `b` with `T.parent b = some a`, every point whose reading at `a` lies within
  `ρ` of `T.w b` and whose reading at `b` has norm at least `C` near the sphere of `b` at `∞`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_cylinderMap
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
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop,
        (∀ y, dist y z ≤ ρ → C ≤ ‖T.levelCoord T.root k y‖ →
          dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
            (e (T.sphere T.root ∞)) < ε) ∧
        ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a → ∀ y,
          dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
          dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
            (e (T.sphere b ∞)) < ε := by
  obtain ⟨δr, hδr, hroot⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_root_cylinderMap he he_inj hZ hvper hvint
      hm
  -- The threshold below a level for each of the finitely many frozen structures, and a
  -- threshold below all of them.
  have hpar (z : ℝ × ℝ) :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some_cylinderMap he he_inj
      i c Z (σ.J (ℓ.curve z.1))
  choose δz hδz hpar using hpar
  obtain ⟨δp, hδpz, hδp⟩ := (((eventually_all_finset Z).2 fun z _ ↦
    nhdsWithin_le_nhds (gt_mem_nhds (hδz z))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨min δr δp, lt_min hδr hδp, fun η hη χ hχ z hz T hT hTa ε hε ↦ ?_⟩
  have hηr : η < δr := hη.trans_le (min_le_left _ _)
  have hηp : η < δz z := (hη.trans_le (min_le_right _ _)).trans (hδpz z hz)
  -- The neck below each level, with the sphere of `b` at `∞` as the attaching point.
  have hchild (a b : T.ι) : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop,
      T.parent b = Option.some a → ∀ y,
        dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
        dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
          (e (T.sphere b ∞)) < ε := by
    by_cases hab : T.parent b = Option.some a
    · rw [BubbleLevelTree.isAttached_iff.1 hTa hab]
      exact (hpar z hηp hz T hT hab hε).mono fun _ h ↦
        h.mono fun _ h ↦ h.mono fun _ h _ ↦ h
    · exact .of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ h ↦ absurd h hab
  -- The tree has finitely many levels, so one `ρ` and one `C` serve for all of them.
  filter_upwards [hroot hηr hχ hz T hT hε,
    eventually_all.2 fun a ↦ eventually_all.2 (hchild a)] with ρ hρr hρc
  filter_upwards [hρr, eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ hρc a b] with C hCr hCc
  filter_upwards [hCr, eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ hCc a b] with k hkr hkc
  exact ⟨hkr, fun a b hab ↦ hkc a b hab⟩

end SymplecticGeometry.Floer.Trajectory

end

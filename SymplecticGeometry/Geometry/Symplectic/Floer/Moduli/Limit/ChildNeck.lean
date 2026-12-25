/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChildLevel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Neck
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates

/-!
# The children of a sphere component that fall in a neck of a tree of spheres

Let `a` be a sphere component of Floer trajectories, read through diffeomorphisms `g ν`
of the Riemann sphere and the restriction `c` of a Möbius transformation to `ℂ`, with a limit
in that chart
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit`) and, at a bubbling point `z` of it, a balanced
tree `T` of spheres, attached to each other and to the limit sphere. Let `b` be children of `a`
whose points on `a` tend to `z`, and whose values at their node toward `a` converge.
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_level_of_parent_eq_some`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/ChildLevel.lean`) finds, along one
subsequence, the level of `T` at which each child is seen at a finite point, or the neck of `T`
in which its point falls: the neck between `z` and the root of `T`, or the neck between a level
`i` and its child level `j` found at the bubbling point `T.w j` of `i`.

This file gives the limit at the node of a child in a neck. In the root neck it is the value of
the limit sphere of `a` at `z`, which is also the value of the root sphere of `T` at `∞`. In the
neck below `j`, it is the value of the sphere of `i` at `T.w j`, which is also the value of the
sphere of `j` at `∞`. So such a child is placed on a constant level at that value, inserted
between the level above (the limit sphere of `a`, for the root neck) and the level below (the
root of `T`, or `j`), found at `z`, or at `T.w j`, on the level above, with the level below and
the child as its children; the spheres stay attached. The scales of the inserted level are those
between the scales of the two levels.

The statements take a countable family of children and one subsequence for all of them, so that
the children that fall in the same neck are found together.

## Proof

Along the subsequence of `exists_strictMono_level_of_parent_eq_some`, the values of `a` at the
point of a child are its values at its node toward `a`, since both are one point of the domain
(`SymplecticGeometry.Floer.TrajectoryDomain.spherePoint_flagPoint_parentDart_of_parent_eq_some`),
and they converge to the limit of the child. At the points of a neck, the neck carries little
energy, and the values tend to the value of the sphere above: this is
`SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit`
for the root neck, and
`SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint`
for the neck below a level
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/Neck.lean`), applied
to the limit and to the tree along the subsequence
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.compStrictMono`,
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`). The gap of the tree must lie below a
threshold that depends on `σ`, `e` and the structure `J₀` of the tree, as it does for the limits
of `Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereComponentLimits.lean`), whose
gaps are bounded by any positive function of the limit point of the simplex.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`:
  along one subsequence, every child is seen at a finite point off the bubbling points of a level
  of `T`, with its limit at the node the value of the sphere of that level there, or falls in the
  root neck, with that limit the value of the limit sphere of `a` at `z`, or falls in the neck
  below a level `j`, with that limit the value of the sphere of the parent level at `T.w j` and of
  the sphere of `j` at `∞`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The level or the neck of a tree of spheres at which children of a component are placed,
with their limits at the node.** Let `σ` be a family of Floer data over the simplex, `e : M → F`
an injective `C¹` map and `J₀` a structure on `M`. There is `δ₀ > 0` with the following property.

Let `x ν` be trajectories and `a ν` a sphere component of each, read through smooth
diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex structure, and the
restriction `c` to `ℂ` of a Möbius transformation, in the real coordinates
`Complex.equivRealProdCLM`. Let `L` be a `ChartBubbleTreeLimit` of these readings, for `J₀`, a
limit `v₀`, a radius `ρ` and a gap `η < δ₀`, `z` a bubbling point of `L` in the disc of radius
`ρ`, and `T` a tree of spheres of the readings for `J₀`, with the root at `z`, centres `0`, scales
`1` and the mass of `z`, balanced for `η`, whose spheres are attached to each other and whose
root sphere takes at `∞` the value `v₀ z`, as `ChartBubbleTreeLimit.hasAttachedBubbleTree` gives.
Let `b k ν`, for `k` in a countable type, be children of `a ν`, read through `g' k ν` with their
node toward `a ν` at `∞`, whose values there tend to `v k`, and let `y k ν`, tending to `z`, be
the point of `b k ν` on `a ν` in the chart, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds, where
`T.levelCoord i n` reads a point at the level `i`:

* the readings of `y k` at a level `i` tend to a point `q` that is not a bubbling point of `i`,
  and `v k` is the value of the sphere of `i` at `q`;
* the readings at the root of `T` tend to `∞`, and `v k` is the value `v₀ z` of the limit at `z`,
  which is also the value of the root sphere at `∞`;
* the readings at a level `i` tend to a bubbling point `T.w j` of `i`, with child level `j`,
  while the readings at `j` tend to `∞`, and `v k` is the value of the sphere of `i` at `T.w j`,
  which is also the value of the sphere of `j` at `∞`.

In the last two cases, a constant level at `v k`, found at `z` on the limit (or at `T.w j` on
`i`), with the root of `T` (or `j`) and the children in that neck as its children, keeps the
spheres attached. -/
theorem exists_pos_forall_exists_strictMono_level_of_parent_eq_some {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Countable κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ : ℝ⦄ (L : ChartBubbleTreeLimit ω J₀ e δ η
        (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))) v₀ ρ),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.Z → z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
      ∀ (T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z)),
      T.IsBalanced η → T.IsAttached T.sphere → T.sphere T.root ∞ = v₀ (equivRealProdCLM.symm z) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ k, Tendsto (y k) atTop (𝓝 z)) →
      (∀ k, ∀ᶠ ν in atTop, g ν (c (equivRealProdCLM.symm (y k ν))) =
        (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        (∃ i, ∃ q ∉ T.Z i, Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          v k = T.sphere i (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ ‖T.levelCoord T.root (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = v₀ (equivRealProdCLM.symm z) ∧ v k = T.sphere T.root ∞) ∨
        ∃ i j, T.parent j = Option.some i ∧ T.w j ∈ T.Z i ∧
          Tendsto (fun n ↦ T.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (T.w j)) ∧
          Tendsto (fun n ↦ ‖T.levelCoord j (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = T.sphere i (equivRealProdCLM.symm (T.w j)) ∧ v k = T.sphere j ∞ := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  obtain ⟨δ₁, hδ₁, hroot⟩ :=
    JHSimplex.exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit σ he he_inj
  obtain ⟨δ₂, hδ₂, hpar⟩ :=
    JHSimplex.exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint σ he he_inj J₀ 2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x a κ _ b hab g hg g' hg' v hv c hc δ η v₀ ρ L hη z hz
    hzρ T hTb hTa hTr y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, h⟩ := exists_strictMono_level_of_parent_eq_some hab hg' hv
    (c := fun y ↦ c (equivRealProdCLM.symm y)) hy T hind
  -- The values of `a` at the point of a child converge, along `φ`, to the limit of the child.
  have hva (k : κ) : Tendsto (fun m ↦ e ((x (φ m)).sphereMap (a (φ m)).property
      (g (φ m) (c (equivRealProdCLM.symm (y k (φ m))))))) atTop (𝓝 (e (v k))) := by
    have h₁ : Tendsto (fun ν ↦ (x ν).sphereMap (a ν).property
        (g ν (c (equivRealProdCLM.symm (y k ν))))) atTop (𝓝 (v k)) :=
      (hv k).congr' <| (hy k).mono fun ν hν ↦ by
        -- Both values are those of `x ν` at the node joining `a ν` and `b k ν`.
        dsimp only
        rw [hg', hν, PreTrajectory.sphereMap_apply, PreTrajectory.sphereMap_apply,
          TrajectoryDomain.spherePoint_flagPoint_parentDart_of_parent_eq_some _ (hab k ν)]
    exact (hind.continuous.tendsto _).comp (h₁.comp hφ.tendsto_atTop)
  -- The readings of `a` along `φ` are those of the spheres of `x ∘ φ`, smooth and
  -- pseudoholomorphic for the structures of `σ` at their attachment points.
  have hw (m : ℕ) := ((x (φ m)).contMDiff_sphereMap (a (φ m)).property).comp (g (φ m)).contMDiff
  have hhol (m : ℕ) :=
    ((x (φ m)).isPseudoholomorphic_sphereMap (a (φ m)).property).comp (hg (φ m))
  have hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄,
      IsConvergentRoot z s ε w → IsConvergentRoot z (s ∘ φ) (ε ∘ φ) w :=
    fun _ _ _ h ↦ h.comp_tendsto hφ.tendsto_atTop
  have hTb' := (T.isBalanced_compStrictMono_iff hφ hP).2 hTb
  refine ⟨φ, hφ, fun k ↦ (h k).imp id (Or.imp (fun hr ↦ ⟨hr, ?_⟩)
    fun ⟨i, j, hij, hwj, hi, hj⟩ ↦ ⟨i, j, hij, hwj, hi, hj, ?_⟩)⟩
  · -- In the root neck, the values tend to the root sphere at `∞`.
    have hlim := hroot (w := fun m p ↦ (x (φ m)).sphereMap (a (φ m)).property (g (φ m) p))
      hw hhol hc (L.compStrictMono hφ) (hη.trans_le (min_le_left _ _)) hz hzρ
      (T.compStrictMono hφ hP) hTb' ((hyz k).comp hφ.tendsto_atTop)
      (hr.congr fun m ↦ congrArg norm
        (T.levelCoord_compStrictMono hφ hP T.root m (y k (φ m))).symm)
    rw [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] at hlim
    have hv' := he_inj (tendsto_nhds_unique (hva k) hlim)
    exact ⟨hv'.trans hTr, hv'⟩
  · -- In the neck below `j`, the values tend to the sphere of `i` at `T.w j`.
    have hlim := hpar (w := fun m p ↦ (x (φ m)).sphereMap (a (φ m)).property (g (φ m) p))
      hw hhol hc (hη.trans_le (min_le_right _ _)) (L.subset_ball hz) (T.compStrictMono hφ hP)
      hTb' hij
      (by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono,
        SmoothTwoForm.BubbleTreeLevels.compStrictMono_w, comp_def] using hi)
      (by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono, comp_def] using hj)
    simp only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
      SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
      SmoothTwoForm.BubbleTreeLevels.compStrictMono_w] at hlim
    have hv' := he_inj (tendsto_nhds_unique (hva k) hlim)
    exact ⟨hv', hv'.trans (hTa.apply_infty hij).symm⟩

end SymplecticGeometry.Floer.Trajectory

end

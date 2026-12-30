/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.AllChildren
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Order.Monotone.Extraction
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.SimplexPoint

/-!
# The merged trees of all the sphere components, down the forest

Let `x ν` be Floer trajectories whose sphere components form one forest `Fin k`, with parent map
`p`, through equivalences `f ν`, and let every component `a`, read through a Möbius map `g ν a`
that sends `∞` to its node toward its parent, have a limit `L a` that does not bubble at `∞`,
as `Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) provides along a subsequence. This file merges, for every
component `a`, the limit of `a` with those of all its descendants into one tree of spheres.

The proof is a well-founded induction from the leaves of the forest, since the parent map of the
domain of a trajectory has no cycles (`TrajectoryDomain.wellFounded_parent`). At a component `a`,
the children that already have a tree are merged with the limit of `a` by
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`
(`AllChildren.lean`); a child without a tree is left out, as all the spheres of the fixed trees of
its descendants are constant. The trees of the children are pseudoholomorphic for
the structure at the limit point of the simplex of the child, which is that of `a`, since a
component and each component below it are attached at the same point of the same cylinder
(`Trajectory.SphereBubbleTreeLimit.b₀_eq_of_isAncestor`).

A tree of spheres of every limit `L d`, with its trees at the bubbling points
(`Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`), is fixed once for the whole forest
and given to every merge step. The identification of `AllChildren.lean` then carries along: the
non-constant spheres of the merged tree of `a` are, maps included, those of the fixed trees of `a`
and of its descendants. Its step splits the descendants of `a` into `a` and the descendants of
each child, leaving out the children without a tree
(`SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_isAncestor`). For any function on maps
that vanishes on constant maps, such as the energy or the spherical class, it follows that its sum
over the merged tree of `a` is its sum over the spheres of the fixed trees of `a` and of its
descendants.

The embeddings of the merge step carry along too. At `a`, the levels of the fixed tree of `a` go
into the merged tree with their spheres, except perhaps its root when the limit sphere of `a` is
constant, and the merged tree of each child with a tree is a full subtree of it. So the embedding
of the fixed tree of a descendant `d` into the merged tree of the child above it, composed with the
embedding of that child's tree, embeds it into the merged tree of `a`. A descendant below a child
without a tree has only constant spheres. These embeddings are not sequences, so composing them
needs no subsequence either.

The energies are this identity at the energy for `σ.J (L a).b₀`, which vanishes on constant maps
(`SmoothTwoForm.energy_const`): every descendant `d` of `a` has `(L d).b₀ = (L a).b₀`, so
`Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the fixed
tree of `d` into `(L d).totalEnergy`.

The trees and the energies are data of the limits, which do not change along a subsequence, so
no further subsequence is needed for them.

Where the levels of the merged tree of `a` come from needs one. Every level of the merged tree is
then the image of a level of the fixed tree of `a` or of one of its descendants, or a constant
level of a tree of rescaled differences along a subsequence
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`), whose points are those of the
children of a component `d` below `a` on `d`, read in the chart at `∞` of `d` or at one level
of the fixed tree of `d`. The merge step at `a` refines a given subsequence, so the subsequence is
threaded through the induction: at `a`, it is first refined for the children of `a` in turn, and
then by the merge step at `a`, and in the end for all the components
(`WellFounded.exists_strictMono_forall_of_forall_exists_comp`). This works since a constant level
of a tree of rescaled differences stays one along a further subsequence
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`). The levels of
the tree of a child are carried into the merged tree by its embedding
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap`). The readings
and centres of the levels of the fixed tree of `d` come from the merge step at `d`, so the
source of such a level says only that there are some
(`Trajectory.SphereBubbleTreeLimit.IsLevelReadings`).

The identification is stated through `SymplecticGeometry.Floer.HasSameSpheres`, and the sums
follow from it by `SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sigma_subtype`
(`SphereSum.lean`). The statement that all the sums over the descendants of a component are `0`
is `SymplecticGeometry.Floer.HasSphereSum` over the empty family.

## Main definitions

* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings`: readings and centres of the levels of a tree
  of a limit, given by its trees at the bubbling points.

## Main results

* `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`: a tree of spheres of
  every limit, and for every component `a`, either a stable tree of smooth, pseudoholomorphic,
  attached spheres, whose root sphere takes the value of the limit sphere of `a` at `∞`, whose
  non-constant spheres are those of the fixed trees of `a` and its descendants, so that the sum
  over it of any function vanishing on constant maps is its sum over those fixed trees, and into
  which the levels of the fixed tree of each of them go with their spheres, except perhaps a root
  whose limit sphere is constant, unless all the spheres of that fixed tree are constant; or all the
  spheres of those fixed trees are constant, and the latter sums are all `0`.
* `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero_of_strictMono`: the
  same, with one subsequence for the whole forest, along which every level of the merged tree of
  `a` is the image of a level of the fixed tree of `a` or of a descendant, or a constant level of
  a tree of rescaled differences of the points of the children of `a` or of a descendant.
* `Trajectory.sum_isAncestor_sum_energy_eq_sum_totalEnergy`: the energies of the spheres of the
  fixed trees of `a` and its descendants add up to the energies of their limit spheres plus their
  masses.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation)
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- **Readings and centres of the levels of a tree of a limit.** Let `T`, with spheres `u`, be a
tree of the limit `L`. Functions `Rd` and `p` on the levels of `T` are readings and centres of
its levels if there are trees `SA z` and `SB z` of `L` at its bubbling points in the affine chart
and in the chart at `∞`, embedded in `T` by `fA z` and `fB z` (`SphereBubbleTreeLimit.IsTreeAt`),
such that `Rd c ν` reads a point of the domain in the affine chart at the root of `T` and in the
coordinates `SmoothTwoForm.BubbleTreeLevels.levelCoord` of `SA z` and `SB z` at their levels (in
the affine chart and in the chart at `∞` respectively), and `p c` is the centre `s'` of each
level `c` of these trees other than their roots, and, at their roots, the point `s + ε • s'`,
read back in the chart at `∞` for `SB z`.

These are the data of the trees of rescaled differences that
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`
(`AllChildren.lean`) builds at the levels of `T`. -/
def IsLevelReadings (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) :
    Prop :=
  ∃ (SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (v ν).property (g ν (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
  ∃ (SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (v ν).property
          (g ν (invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
    (fB : ∀ z, (SB z).ι ↪ T.ι),
    (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
      (SB z) (fB z)) ∧
    (∀ n y, Rd T.root n y = equivRealProdCLM (affineChart y)) ∧
    (∀ z i n y, Rd (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
    (∀ z i n y, Rd (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
    (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
    (∀ z ν, p (fA z (SA z).root) ν =
      (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
    (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
    (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹)

theorem isLevelReadings_def (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) :
    L.IsLevelReadings T u Rd p ↔
    ∃ (SA : (z : L.affine.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (v ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
      (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
    ∃ (SB : (z : L.atInfty.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (v ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
      (fB : ∀ z, (SB z).ι ↪ T.ι),
      (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
        (SB z) (fB z)) ∧
      (∀ n y, Rd T.root n y = equivRealProdCLM (affineChart y)) ∧
      (∀ z i n y, Rd (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
      (∀ z i n y, Rd (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
      (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
      (∀ z ν, p (fA z (SA z).root) ν =
        (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
      (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
      (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) :=
  Iff.rfl

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

open Classical in
/-- **The merged trees of all the sphere components, along one subsequence.** There is a positive
function `δ₀` on the simplex with the following property. Let `x ν`, `k`, `p`, `f ν`, `g ν a` and
`L a` be as in `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`. Then
there are, for every component `d`, a tree `T d` of `L d` with spheres `u d`, with its trees at the
bubbling points, and a strictly increasing `φ`, such that, for every component `a`, one of the
following holds:

* there are a tree `R` with spheres `U` with all the properties of that theorem, and such that
  every level `X` of `R` is either the image of a level of `T d`, for `d` equal to `a` or a
  descendant of it, under an embedding `ι` of the levels of a set `D` of levels of `T d` into `R`
  with their spheres, `U (ι c) = u d c`, a level of `T d` outside `D` being its root and `(L d).w₀`
  then being constant; or a constant level of a tree of rescaled differences along `φ`
  (`BubbleLevelTree.IsConstRescaledLevel`), whose points all come from one source `⟨d, s⟩`, for
  `d` equal to `a` or a descendant of it: for `s = none`, each of them is `0` or the point
  `invChart ((g ν d).symm y)`, in the coordinates `Complex.equivRealProdCLM`, of a child `b` of `d`,
  `y` being the point of `f ν b` on `f ν d`; for `s = some c`, a level `c` of `T d`, there are
  readings `Rd` and centres `q` of the levels of `T d` (`SphereBubbleTreeLimit.IsLevelReadings`)
  such that each of them is the reading `Rd c ν ((g ν d).symm y)` of such a point `y`, or the
  centre `q c'` of a child `c'` of `c` in `T d`;
* every sphere `u d c`, for `d` equal to `a` or a descendant of it, is constant, and so, for every
  function on maps that vanishes on constant maps, its sum over these spheres is `0`.

A constant level of a tree of rescaled differences along `φ` is one along `φ ∘ ψ` for every
strictly increasing `ψ` (`BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`), so all of this
also holds along every further subsequence.

The readings of the second case are given for each point on its own, so the points of one tree of
rescaled differences at a level of `T d` need not be read with the same readings. -/
theorem exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero_of_strictMono {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
      ⦃f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
      ∀ ⦃g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν a, g ν a ∞ =
          (flagPoint (x ν).domain.data ((x ν).domain.parentDart (f ν a))).2 ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g ν a)) →
      ∀ ⦃δ : ℝ⦄ ⦃η : Fin k → ℝ⦄ (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
        (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a)),
      (∀ a, η a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
      (∀ a, Tendsto (fun ν ↦ (x ν).sphereMap (f ν a).property (g ν a ∞)) atTop
        (𝓝 ((L a).w₀ ∞))) →
      ∃ (T : Fin k → BubbleLevelTree 0) (u : ∀ d, (T d).ι → OnePoint ℂ → M),
      (∀ d, (L d).IsBubbleLevelTreeOf (T d) (u d)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J (L a).b₀) U ((L a).w₀ ∞) ∧
          HasSameSpheres U (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d) ∧
          (∀ d, IsAncestor p a d →
            (∃ (D : Set (T d).ι) (ι : D ↪ R.ι), (∀ c, U (ι c) = u d c) ∧
              ∀ c ∉ D, c = (T d).root ∧ ∀ z z', (L d).w₀ z = (L d).w₀ z') ∨
            ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
          ∀ X, (∃ d, IsAncestor p a d ∧ ∃ (D : Set (T d).ι) (ι : D ↪ R.ι),
              (∀ c, U (ι c) = u d c) ∧
              (∀ c ∉ D, c = (T d).root ∧ ∀ z z', (L d).w₀ z = (L d).w₀ z') ∧ ∃ c, ι c = X) ∨
            R.IsConstRescaledLevel U φ (fun (s : Σ d, Option (T d).ι) z ↦ IsAncestor p a s.1 ∧
              s.2.elim (z = (fun _ ↦ 0) ∨ ∃ b, p b = Option.some s.1 ∧ z = fun ν ↦
                equivRealProdCLM (invChart ((g ν s.1).symm
                  ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))))
                fun c ↦ ∃ Rd q, (L s.1).IsLevelReadings (T s.1) (u s.1) Rd q ∧
                  ((∃ b, p b = Option.some s.1 ∧ z = fun ν ↦ Rd c ν ((g ν s.1).symm
                    ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))) ∨
                  ∃ c', (T s.1).parent c' = Option.some c ∧ z = q c')) X) ∨
        (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
        HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
          fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x k p f hp g hg δ η L hη hL0 hL ↦ ?_⟩
  have hpar {ν : ℕ} {a b : Fin k} (hab : p b = Option.some a) :
      (x ν).domain.parent (f ν b) = Option.some (f ν a) := by
    rw [hp, hab, Option.map_some]
  -- The forest has no cycles, as the parent map of the domain of `x 0` has none.
  have hwf : WellFounded fun i j : Fin k ↦ p i = Option.some j :=
    wellFounded_parent_of_parent_eq_map (f 0) (hp 0) (x 0).domain.wellFounded_parent
  -- A component and its parent have the same limit point of the simplex.
  have hb₀ {a b : Fin k} (hab : p b = Option.some a) : (L b).b₀ = (L a).b₀ :=
    (L a).b₀_eq_of_isAncestor (L b) fun _ ↦ isAncestor_of_parent_eq_some (hpar hab)
  -- One tree of spheres of every limit, for all the merge steps.
  choose T u hTu using fun d ↦ (L d).exists_bubbleLevelTree (hL0 d)
  refine ⟨T, u, hTu, ?_⟩
  -- The subsequence is refined down the forest: first for the children of a component, then for
  -- the merge step at the component. The claim at a component survives a further subsequence.
  refine hwf.exists_strictMono_forall_of_forall_exists_comp
    (fun a φ ψ hψ h ↦ h.imp (fun ⟨R, U, hRU, hsame, hemb, hcov⟩ ↦
      ⟨R, U, hRU, hsame, hemb, fun X ↦ (hcov X).imp id fun h ↦ h.comp_strictMono hψ⟩) id)
    fun a Ψ hΨ ih ↦ ?_
  -- The children of `a` with a tree: those below which not every sphere is constant.
  set P : Fin k → Prop := fun b ↦ ¬ ∀ d, IsAncestor p b d → ∀ c, ∃ m, u d c = fun _ ↦ m
  choose S V hV hVsame hVemb hVcov using
    fun b : {b // p b = Option.some a ∧ P b} ↦ (ih b.val b.property.1).resolve_right
      fun h ↦ b.property.2 h.1
  obtain ⟨φ, hφ, hres⟩ := H (a := fun ν ↦ f ν a) (b := fun b ν ↦ f ν b.val)
    (fun ν ↦ (f ν).injective.comp Subtype.val_injective) (fun b ν ↦ hpar b.property.1)
    (g := fun ν ↦ g ν a) (fun ν ↦ (hg ν a).2) (fun ν ↦ (hg ν a).1)
    (g' := fun b ν ↦ g ν b.val)
    (fun b ν ↦ (hg ν b.val).1)
    (v := fun b ↦ (L b.val).w₀ ∞) (fun b ↦ hL b.val) (L a) (hη a) (hL0 a)
    (y := fun b ν ↦ (g ν a).symm ((x ν).domain.flagPointToward (f ν a) (f ν b.val)))
    (fun b ↦ .of_forall fun ν ↦ (g ν a).apply_symm_apply _)
    (S := S) (V := V) (fun b ↦ hb₀ b.property.1 ▸ hV b) (hTu a) hΨ
  refine ⟨φ, hφ, ?_⟩
  -- The non-constant spheres of the fixed trees of `a` and of its descendants are those of the
  -- fixed tree of `a` and of the fixed trees of the descendants of the children with a tree: the
  -- descendants of a child without a tree have only constant spheres.
  have hsame := (HasSameSpheres.sumElim_sigma .rfl hVsame).trans
    (hasSameSpheres_sumElim_sigma_isAncestor hwf u a P fun b _ hPb ↦ not_not.1 hPb)
  rcases hres with ⟨-, -, -, -, -, -, -, -, -, -, -, R, U, -, hRU, hUsame, -, -, SA, fA, hTA, SB,
    fB, hTB, Rd, q, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, D, ιT, ιK, hιT, hD, hK, hcov⟩ | hsame0
  · have hRd : (L a).IsLevelReadings (T a) (u a) Rd q :=
      (SphereBubbleTreeLimit.isLevelReadings_def ..).2
        ⟨SA, fA, hTA, SB, fB, hTB, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀⟩
    refine .inl ⟨R, U, hRU, hUsame.trans hsame, fun d hd ↦ ?_, fun X ↦ ?_⟩
    · rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hd with rfl | ⟨b, hb, hbd⟩
      · -- The levels of the fixed tree of `a` itself go into `R` through `ιT`.
        exact .inl ⟨D, ιT, hιT, hD⟩
      by_cases hPb : P b
      · -- A descendant of a child with a tree: compose with the embedding of that child's tree.
        refine (hVemb ⟨b, hb, hPb⟩ d hbd).imp (fun ⟨D', ι', hι', hD'⟩ ↦
          ⟨D', ι'.trans (ιK ⟨b, hb, hPb⟩), fun c ↦ ?_, hD'⟩) id
        rw [Embedding.trans_apply, (hK ⟨b, hb, hPb⟩).sphere_eq, hι']
      · -- A descendant of a child without a tree has only constant spheres.
        exact .inr (not_not.1 hPb d hbd)
    rcases hcov X with ⟨c, rfl⟩ | ⟨⟨b, hb, hPb⟩, j, rfl⟩ | hX
    · -- A level of the fixed tree of `a`.
      exact .inl ⟨a, .rfl, D, ιT, hιT, hD, c, rfl⟩
    · -- A level of the tree of a child `b` with a tree: one of that tree's levels, carried along.
      have hab : IsAncestor p a b := isAncestor_of_parent_eq_some hb
      rcases hVcov ⟨b, hb, hPb⟩ j with ⟨d, hbd, D', ι', hι', hD', c, rfl⟩ | hj
      · refine .inl ⟨d, hab.trans hbd, D', ι'.trans (ιK ⟨b, hb, hPb⟩), fun c ↦ ?_, hD', c, rfl⟩
        rw [Embedding.trans_apply, (hK ⟨b, hb, hPb⟩).sphere_eq, hι']
      · exact .inr (((hj.comp_strictMono hφ).map_isLevelMap
          (hK ⟨b, hb, hPb⟩).toIsLevelMap).mono id fun _ _ h ↦ ⟨hab.trans h.1, h.2⟩)
    · -- A constant level of a tree of rescaled differences at `a`.
      refine .inr (hX.mono (fun s ↦ ⟨a, s⟩) fun s z hz ↦ ⟨.rfl, ?_⟩)
      rcases s with _ | c
      · exact hz.imp id fun ⟨b, h⟩ ↦ ⟨b.val, b.property.1, h⟩
      · exact ⟨Rd, q, hRd, hz.imp (fun ⟨b, h⟩ ↦ ⟨b.val, b.property.1, h⟩) id⟩
  · have hU := hsame0.trans hsame
    exact .inr ⟨fun d hd c ↦ hasSameSpheres_iff_of_isEmpty.1 hU.symm ⟨⟨d, hd⟩, c⟩,
      hU.hasSphereSum_sigma_subtype⟩

open Classical in
/-- **The merged trees of all the sphere components.** There is a positive function `δ₀` on the
simplex with the following property. Let `x ν` be trajectories whose sphere components form the
forest `Fin k` with parent map `p`, through equivalences `f ν`; let `g ν a` be pseudoholomorphic
Möbius maps sending `∞` to the node of `f ν a` toward its parent; and let `L a` be a limit of the
components `f ν a` read through `g ν a`, for gaps `η a < δ₀ (L a).b₀`, that does not bubble at
`∞`, such that the values of `f ν a` at that node tend to `(L a).w₀ ∞`.

Then there are, for every component `d`, a tree `T d` of `L d` with spheres `u d`, with its trees
at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such that, for every
component `a`, one of the following holds:

* there are a tree `R` with spheres `U` that are attached, smooth and `σ.J (L a).b₀`-holomorphic,
  whose root sphere takes the value `(L a).w₀ ∞` at `∞`, and on which every level with a constant
  sphere has at least two children, such that the non-constant spheres `U` correspond one to one,
  maps included, to the non-constant spheres `u d c` for `d` a descendant of `a` or `a` itself
  (`HasSameSpheres`), and so such that, for every function `φ` on maps `OnePoint ℂ → M`, with values
  in an additive commutative monoid, that vanishes on constant maps, the sum of `φ` over the
  spheres `U` is the sum, over `a` and its descendants `d`, of the sums of `φ` over the spheres
  `u d`; and such that, for `d` equal to `a` or a descendant of it, either the levels of a set
  `D` of levels of `T d` go into `R` through an embedding `ι` with their spheres,
  `U (ι c) = u d c`, a level of `T d` outside `D` being its root, and `(L d).w₀` then being
  constant, or every sphere `u d c` is constant;
* every sphere `u d c`, for `d` equal to `a` or a descendant of it, is constant, and so, for every
  such `φ`, the sum, over `a` and its descendants `d`, of the sums of `φ` over the spheres `u d`
  is `0`.

At the energy for `σ.J (L a).b₀`, the sum over `a` and its descendants is that of the energies of
the limit spheres `(L d).w₀` plus the masses of their bubbling points
(`Trajectory.sum_isAncestor_sum_energy_eq_sum_totalEnergy`). This does not say that the root
sphere of the tree is `(L a).w₀`. -/
theorem exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
      ⦃f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
      ∀ ⦃g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν a, g ν a ∞ =
          (flagPoint (x ν).domain.data ((x ν).domain.parentDart (f ν a))).2 ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g ν a)) →
      ∀ ⦃δ : ℝ⦄ ⦃η : Fin k → ℝ⦄ (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
        (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a)),
      (∀ a, η a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
      (∀ a, Tendsto (fun ν ↦ (x ν).sphereMap (f ν a).property (g ν a ∞)) atTop
        (𝓝 ((L a).w₀ ∞))) →
      ∃ (T : Fin k → BubbleLevelTree 0) (u : ∀ d, (T d).ι → OnePoint ℂ → M),
      (∀ d, (L d).IsBubbleLevelTreeOf (T d) (u d)) ∧
      ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J (L a).b₀) U ((L a).w₀ ∞) ∧
          HasSameSpheres U (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d) ∧
          ∀ d, IsAncestor p a d →
            (∃ (D : Set (T d).ι) (ι : D ↪ R.ι), (∀ c, U (ι c) = u d c) ∧
              ∀ c ∉ D, c = (T d).root ∧ ∀ z z', (L d).w₀ z = (L d).w₀ z') ∨
            ∀ c, ∃ m, u d c = fun _ ↦ m) ∨
        (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
        HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
          fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero_of_strictMono σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x k p f hp g hg δ η L hη hL0 hL ↦ ?_⟩
  obtain ⟨T, u, hTu, _, -, h⟩ := H hp hg L hη hL0 hL
  exact ⟨T, u, hTu, fun a ↦ (h a).imp (fun ⟨R, U, h₁, h₂, h₃, _⟩ ↦ ⟨R, U, h₁, h₂, h₃⟩) id⟩

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
open Classical in
/-- **The energies of the fixed trees of a component and its descendants.** Let the sphere
components of trajectories `x ν` form the forest `Fin k` with parent map `p`, through `f ν`, let
`L a` be a limit of the components `f ν a`, and let `T d` be a tree of `L d` with spheres `u d`,
for every component `d`. Then, for every component `a`, the energies for `σ.J (L a).b₀` of the
spheres `u d`, over `a` and its descendants `d`, add up to the sum of `(L d).totalEnergy`, the
energy of the limit sphere of `L d` plus the masses of its bubbling points. -/
theorem sum_isAncestor_sum_energy_eq_sum_totalEnergy {e : M → F} {x : ℕ → Trajectory σ γx γy β}
    {k : ℕ} {p : Fin k → Option (Fin k)} {f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}}
    (hp : ∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν))
    {g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ : ℝ} {η : Fin k → ℝ}
    (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ
      (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a))
    {T : Fin k → BubbleLevelTree 0} {u : ∀ d, (T d).ι → OnePoint ℂ → M}
    (hTu : ∀ d, (L d).IsBubbleLevelTreeOf (T d) (u d)) (a : Fin k) :
    ∑ d with IsAncestor p a d, ∑ c, ω.energy (σ.J (L a).b₀)
        OnePoint.almostComplexStructure
        (complexCurveOrientation ℂ (OnePoint ℂ)) (u d c) =
      ∑ d with IsAncestor p a d, (L d).totalEnergy := by
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have had : ∀ ν, IsAncestor (x ν).domain.parent (f ν a) (f ν d) := fun ν ↦
    (Finset.mem_filter.1 hd).2.map (f ν) fun a b hab ↦ by rw [hp, hab, Option.map_some]
  rw [← (L a).b₀_eq_of_isAncestor (L d) had, (hTu d).sum_energy]

end SymplecticGeometry.Floer.Trajectory

end

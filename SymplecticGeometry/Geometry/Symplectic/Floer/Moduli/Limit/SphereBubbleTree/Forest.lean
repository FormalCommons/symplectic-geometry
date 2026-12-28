/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.AllChildren
import SymplecticGeometry.Combinatorics.ParentForest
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
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero`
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
each child (`TauCeti.isAncestor_iff_eq_or_exists_parent_eq_some`); those of two children are
disjoint (`SymplecticGeometry.eq_of_isAncestor_of_parent_eq_some`), and `a` is none of them
(`SymplecticGeometry.not_isAncestor_of_parent_eq_some`). For any function on maps that vanishes
on constant maps, such as the energy or the spherical class, it follows that its sum over the
merged tree of `a` is its sum over the spheres of the fixed trees of `a` and of its descendants.

The energies are this identity at the energy for `σ.J (L a).b₀`, which vanishes on constant maps
(`SmoothTwoForm.energy_const`): every descendant `d` of `a` has `(L d).b₀ = (L a).b₀`, so
`Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the fixed
tree of `d` into `(L d).totalEnergy`.

The trees and the energies are data of the limits, which do not change along a subsequence, so
no further subsequence is needed.

These identities are stated through `SymplecticGeometry.Floer.HasSameSpheres` and
`SymplecticGeometry.Floer.HasSphereSum` (`SphereSum.lean`), and the statement that all the sums
over the descendants of a component are `0` is `HasSphereSum` over the empty family.

## Main results

* `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`: a tree of spheres of
  every limit, and for every component `a`, either a stable tree of smooth, pseudoholomorphic,
  attached spheres, whose root sphere takes the value of the limit sphere of `a` at `∞`, whose
  non-constant spheres are those of the fixed trees of `a` and its descendants, and over which the
  sum of any function vanishing on constant maps is its sum over those fixed trees; or all the
  spheres of those fixed trees are constant, and the latter sums are all `0`.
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
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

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
  (`HasSameSpheres`), and such that, for every function `φ` on maps `OnePoint ℂ → M`, with values
  in an additive commutative monoid, that vanishes on constant maps, the sum of `φ` over the
  spheres `U` is the sum, over `a` and its descendants `d`, of the sums of `φ` over the spheres
  `u d`;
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
          HasSphereSum.{0} U fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∨
        (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
        HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
          fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
  -- The universe given is that of the `HasSphereSum` conjuncts, which the proof does not use.
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero.{0} σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x k p f hp g hg δ η L hη hL0 hL ↦ ?_⟩
  have hpar {ν : ℕ} {a b : Fin k} (hab : p b = Option.some a) :
      (x ν).domain.parent (f ν b) = Option.some (f ν a) := by
    rw [hp, hab, Option.map_some]
  -- The forest has no cycles, as the parent map of the domain of `x 0` has none.
  have hwf : WellFounded fun i j : Fin k ↦ p i = Option.some j :=
    wellFounded_parent_of_parent_eq_some_imp (f 0) (fun _ _ ↦ hpar) (x 0).domain.wellFounded_parent
  -- A component and its parent have the same limit point of the simplex.
  have hb₀ {a b : Fin k} (hab : p b = Option.some a) : (L b).b₀ = (L a).b₀ :=
    (L a).b₀_eq_of_isAncestor (L b) fun _ ↦ isAncestor_of_parent_eq_some (hpar hab)
  -- One tree of spheres of every limit, for all the merge steps.
  choose T u hTu using fun d ↦ (L d).exists_bubbleLevelTree (hL0 d)
  refine ⟨T, u, hTu, ?_⟩
  -- The sum of a function over the spheres of the fixed trees of `a` and its descendants.
  have hsumD (a : Fin k) {γ : Type} [AddCommMonoid γ] (φ : (OnePoint ℂ → M) → γ) :
      ∑ x, φ (Sigma.uncurry (fun d : {d // IsAncestor p a d} ↦ u d) x) =
        ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
    rw [Fintype.sum_sigma]
    exact (Finset.sum_subtype _ (fun _ ↦ by simp) fun d ↦ ∑ c, φ (u d c)).symm
  intro a
  induction a using hwf.induction with
  | _ a ih =>
  -- The children of `a` that have a tree.
  set P : Fin k → Prop := fun b ↦ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsStablePseudoholomorphic (σ.J (L b).b₀) U ((L b).w₀ ∞) ∧
    HasSameSpheres U (Sigma.uncurry fun d : {d // IsAncestor p b d} ↦ u d) ∧
    HasSphereSum.{0} U fun φ ↦ ∑ d with IsAncestor p b d, ∑ c, φ (u d c)
  choose S V hV hVsame _ using
    fun b : {b // p b = Option.some a ∧ P b} ↦ b.property.2
  obtain ⟨-, -, hres⟩ := H (a := fun ν ↦ f ν a) (b := fun b ν ↦ f ν b.val)
    (fun ν ↦ (f ν).injective.comp Subtype.val_injective) (fun b ν ↦ hpar b.property.1)
    (g := fun ν ↦ g ν a) (fun ν ↦ (hg ν a).2) (g' := fun b ν ↦ g ν b.val)
    (fun b ν ↦ (hg ν b.val).1)
    (v := fun b ↦ (L b.val).w₀ ∞) (fun b ↦ hL b.val) (L a) (hη a) (hL0 a)
    (y := fun b ν ↦ (g ν a).symm ((x ν).domain.flagPointToward (f ν a) (f ν b.val)))
    (fun b ↦ .of_forall fun ν ↦ (g ν a).apply_symm_apply _)
    (S := S) (V := V) (fun b ↦ hb₀ b.property.1 ▸ hV b) (hTu a)
  -- The non-constant spheres of the fixed trees of `a` and of its descendants are those of the
  -- fixed tree of `a` and of the fixed trees of the descendants of the children with a tree: the
  -- descendants of a child without a tree have only constant spheres.
  have hdesc : HasSameSpheres
      (Sum.elim (u a) (Sigma.uncurry fun b : {b // p b = Option.some a ∧ P b} ↦
        Sigma.uncurry fun d : {d // IsAncestor p b.val d} ↦ u d))
      (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d) := by
    let G : (T a).ι ⊕ (Σ b : {b // p b = Option.some a ∧ P b},
        Σ d : {d // IsAncestor p b.val d}, (T d).ι) → Σ d : {d // IsAncestor p a d}, (T d).ι :=
      Sum.elim (fun c ↦ ⟨⟨a, .rfl⟩, c⟩)
        fun y ↦ ⟨⟨y.2.1, (isAncestor_of_parent_eq_some y.1.property.1).trans y.2.1.property⟩,
          y.2.2⟩
    convert hasSameSpheres_comp_of_injective
      (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d) (g := G) ?_ ?_ using 1
    · funext y
      rcases y with c | y <;> rfl
    · rintro (c | ⟨⟨b, hb⟩, ⟨d, hd⟩, c⟩) (c' | ⟨⟨b', hb'⟩, ⟨d', hd'⟩, c'⟩) h <;>
        simp only [G, Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
      · obtain ⟨-, h⟩ := h
        rw [eq_of_heq h]
      · -- `a` is no descendant of its child `b'`.
        obtain ⟨rfl, -⟩ := h
        exact (not_isAncestor_of_parent_eq_some hwf hb'.1 hd').elim
      · obtain ⟨rfl, -⟩ := h
        exact (not_isAncestor_of_parent_eq_some hwf hb.1 hd).elim
      · -- Two children of `a` have no common descendant.
        obtain ⟨rfl, h⟩ := h
        obtain rfl : b = b' := eq_of_isAncestor_of_parent_eq_some hwf hb.1 hb'.1 hd hd'
        rw [eq_of_heq h]
    · rintro ⟨⟨d, hd⟩, c⟩ hc
      rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hd with rfl | ⟨b, hb, hbd⟩
      · exact ⟨.inl c, rfl⟩
      · -- A non-constant sphere below the child `b` shows that `b` has a tree.
        have hPb : P b := by
          by_contra hPb
          obtain ⟨m, hm⟩ := ((ih b hb).resolve_left hPb).1 d hbd c
          exact hc m hm
        exact ⟨.inr ⟨⟨b, hb, hPb⟩, ⟨d, hbd⟩, c⟩, rfl⟩
  have hsame := (HasSameSpheres.sumElim_sigma .rfl hVsame).trans hdesc
  rcases hres with ⟨R, U, hRU, hUsame, -⟩ | ⟨hsame0, -⟩
  · have hU := hUsame.trans hsame
    exact .inl ⟨R, U, hRU, hU,
      hasSphereSum_iff.2 fun φ hφ ↦ (hU.hasSphereSum.sum_eq φ hφ).trans (hsumD a φ)⟩
  · have hU := hsame0.trans hsame
    refine .inr ⟨fun d hd c ↦ hasSameSpheres_iff_of_isEmpty.1 hU.symm ⟨⟨d, hd⟩, c⟩,
      hasSphereSum_iff.2 fun φ hφ ↦ (hU.hasSphereSum.sum_eq φ hφ).trans (hsumD a φ)⟩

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

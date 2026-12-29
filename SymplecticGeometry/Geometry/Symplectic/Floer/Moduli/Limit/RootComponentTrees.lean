/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointTree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootTreeJoin
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface
import SymplecticGeometry.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The trees of the sphere components at every point of every level of the chain

Let `x ν` be Floer trajectories with a chain of levels `j`: the cylinder `c ν j` of `x ν` with the
shift `τ ν j`, under which the shifted cylinders converge to a limit cylinder `v j` over a flow
line `ℓ j` off the translates of a finite set `Z j` of bubbling points with masses `m j`, and at
every bubbling point a stable, balanced, attached tree of spheres of the shifted cylinders, as
`CylinderBubbleTree/Sphere.lean` gives it. Let the sphere components of `x ν` form one forest
`Fin k`, each component on a level `i a` with shifted attachment coordinates tending to
`(s₀ a, t₀ a)`, with limits `L a` as `SphereComponentLimits.lean` gives them. At every point `z`
of every level `j`, this file gives the limit of the energies of the root components of the forest
that fall at `z` and of their descendants, and a tree of attached, smooth, pseudoholomorphic spheres
whose energies add up to that limit, plus the mass of `z` if `z` bubbles. If `z` bubbles, the root
sphere of the tree takes at `∞` the value of the root sphere of the tree of the limit cylinder at
`z`; otherwise it takes the value of the limit cylinder at `z`, and the tree may be missing, when
the limit energy of every component at `z` is `0`.

The statement also says which spheres the tree holds. It fixes, for every component `a`, a tree
`S a` of the limit `L a` with spheres `u a` (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), and
says that the spheres of the tree at `z`, apart from constant ones, are those of the trees `S d`
of the root components at `z` and their descendants `d`, together with those of the tree of the
limit cylinder at `z` if `z` bubbles, one to one and with the same maps. It also says this through
sums: for every function on maps `OnePoint ℂ → M` with values in an additive commutative monoid
that vanishes on constant maps, its sum over the spheres of the tree is the sum of its sums over
those trees.

The trees of the limit cylinders and the limits of the components are produced only along a
subsequence, while the gap for which the trees are balanced has to be fixed before that
subsequence is taken. So the threshold `η₁` of the theorem depends only on the sequence `x` and
its levels, and works for every strictly monotone `χ`: the trees of the limit cylinders, the
reparametrizations and the limits of the components are taken along `x ∘ χ`, while the forest,
the attachment limits and the values at the nodes are given along `x`, as in
`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`. The limit of the
energies of the components, their total energies
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.totalEnergy`, comes from
`SphereBubbleTreeLimit.tendsto_sphereEnergy_totalEnergy`.

## How the limit holds the components

As in the proof of Theorem 5.3.1 of McDuff and Salamon, nothing is attached to the limit cylinder
or to a limit sphere at a point where several components or bubbles meet: the trees are merged
there.

* A component and its descendants first become one tree, by induction down the forest
  (`Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`,
  `SphereBubbleTree/Forest.lean`). A child whose attachment point tends to a bubbling point of its
  parent becomes a level, or lies in a neck, of the tree of that bubbling point; children whose
  attachment points tend to one point that does not bubble hang under a new constant level, which
  has at least two children. A tree with a constant level of fewer than two children is
  contracted, so a component whose limit is constant does not break the stability of the tree.
* At a bubbling point `z` of the limit cylinder, the trees of the root components that fall at `z`
  are hung on the levels and in the necks of the tree of the cylinder at `z`
  (`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`,
  `BubblingPointTree.lean`).
* At a point `z` where the limit cylinder does not bubble, the trees of the root components that
  fall at `z` are joined under one root, a new constant level if there are several of them
  (`Trajectory.exists_bubbleLevelTree_or_forall_const_of_parent_eq_none`,
  `RootTreeJoin.lean`).

A component whose energy, with that of all its descendants, is `0` in the limit leaves no tree and
is left out. At a point that does not bubble, all the components there may be such, and then there
is no stable tree at that point: the theorem says so as a second alternative.

The coordinate `t` of an attachment point lies on the circle; the shifted attachment points are
lifted to the plane with `AddCircle.exists_coe_eq_tendsto_of_tendsto`. The trees of the
components are pseudoholomorphic for the structure of `σ` at the limit point of the simplex of
the component, which is that of the limit cylinder at `z`
(`Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_tendsto_sub`).

These sums are stated through `SymplecticGeometry.Floer.HasSphereSum` (`SphereSum.lean`), and the
statement that every such sum of a component is `0` is `HasSphereSum` over the empty family; the
energies are read off them by `SymplecticGeometry.Floer.HasSphereSum.sum_energy`. The
identification of the non-constant spheres is `SymplecticGeometry.Floer.HasSameSpheres`, also in
`SphereSum.lean`.

## Main results

* `Trajectory.exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`:
  along every subsequence `x ∘ χ`, with a gap threshold chosen before `χ`: at every point of every
  level, the energies of the components that fall there and of their descendants converge. At a
  bubbling point of the limit cylinder there is a stable tree of attached, smooth, pseudoholomorphic
  spheres whose energies add up to that limit plus the mass of the point. At any other point there
  is such a tree whose energies add up to that limit, or the
  limit energy of every component there, with its descendants, is `0` and their fixed trees have
  only constant spheres. The non-constant spheres of such a tree are those of the fixed trees of
  the limits of the root components there and their descendants, and of the tree of the limit
  cylinder at a bubbling point, with the same maps; so every sum, over its spheres, of a function
  that vanishes on constant maps is the sum of its sums over those trees.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.Trajectory

open MeasureTheory Metric TauCeti NodalGluing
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
/-- **The energies of the sphere components and a tree of spheres at every point of every
level.** There is a positive function `δ₀` on the simplex with the following property.

Let `x ν` be trajectories with levels `j : Fin N`, the level `j` on the cylinder `c ν j` with the
shift `τ ν j`, such that the points `(x ν).flowLine (c ν j) (τ ν j)` tend to the point `ℓ j 0` of
a flow line, and the shifted cylinders `(s, t) ↦ (x ν).cylinderMap (c ν j) (τ ν j + s, t)`
converge to `v j`, locally uniformly after `e`, off the translates of a finite set `Z j` of points
of `ℝ × [0, 1)`, with masses `m j` at these points as in `Limit/CylinderBubbling.lean`. Then there
are positive `η₁ j` with the following property, for every strictly monotone `χ : ℕ → ℕ`.

Let `T j z`, for `z ∈ Z j`, be trees of spheres of the shifted cylinders of the level `j` of
`x (χ ν)` at `z`, balanced for some `η j < η₁ j`, stable and attached. Let the sphere components
of `x ν` form the forest `Fin k` with parent map `p` through `f ν`, let `g ν a` be
pseudoholomorphic Möbius maps sending `∞` to the node of `f (χ ν) a` toward its parent, and let
`L a` be a limit of the components `f (χ ν) a` read through `g ν a`, for gaps below
`δ₀ (L a).b₀`, that does not bubble at `∞`, and such that the values of `f ν a` at that node
tend to `(L a).w₀ ∞` along the whole sequence. Let the component `a` be attached
to the cylinder `c ν (i a)` at points whose coordinates `(s, t)` satisfy `s - τ ν (i a) → s₀ a`
and `t → t₀ a`. Write `D a` for the sum, over `a` and its descendants `d`, of the energy of the
limit sphere `(L d).w₀` plus the masses of the bubbling points of `L d`; and, for a level `j` and
a point `z`, write `A` for the set of root components `a` of the forest with `i a = j`,
`s₀ a = z.1` and `t₀ a` the class of `z.2`.

Then there are, for every component `d`, a tree `S d` of `L d` with spheres `u d`, with its
trees at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such that, for every
level `j` and point `z`, writing `Σ φ`, for a function `φ` on maps `OnePoint ℂ → M` with
values in an additive commutative monoid, for the sum over `a ∈ A`, and over `a` and its
descendants `d`, of the sums of `φ` over the spheres `u d`:

* the sum over `a ∈ A` of the energies of `f (χ ν) a` and of its descendants tends to
  `∑ a ∈ A, D a`;
* if `z ∈ Z j`, there is a tree rooted at `z` of attached, smooth,
  `σ.J ((ℓ j).curve z.1)`-holomorphic spheres, whose root sphere takes at `∞` the value of the root
  sphere of `T j z` there, on which every level with a constant sphere has at least two children
  (`BubbleLevelTree.IsStablePseudoholomorphic`),
  whose energies add up to `m j z + ∑ a ∈ A, D a`, whose non-constant spheres correspond one to
  one, maps included, to those of `T j z` together with those of the `u d`, for `a ∈ A` and its
  descendants `d` (`HasSameSpheres`), and such that, for every `φ` that vanishes on constant maps,
  the sum of `φ` over its spheres is the sum of `φ` over the spheres of `T j z` plus `Σ φ`;
* if `(z.1, fract z.2) ∉ Z j`, either there is such a tree whose root sphere takes the value
  `v j z` at `∞`, whose energies add up to `∑ a ∈ A, D a`, whose non-constant spheres correspond
  one to one, maps included, to those of the `u d`, for `a ∈ A` and its descendants `d`, and over
  whose spheres the sum of every `φ` that vanishes on constant maps is `Σ φ`; or, for every
  `a ∈ A`, `D a = 0`, every sphere `u d` of `a` and its descendants `d` is constant, and the sum
  over `a` and its descendants `d` of the sums of every such `φ` over the spheres `u d` is `0`. -/
theorem exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃N : ℕ⦄
        ⦃c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)⦄ ⦃τ : ℕ → Fin N → ℝ⦄
        ⦃ℓ : Fin N → SimplexFlowLine n⦄ ⦃Z : Fin N → Finset (ℝ × ℝ)⦄ ⦃v : Fin N → ℝ × ℝ → M⦄
        ⦃m : Fin N → ℝ × ℝ → ℝ⦄,
      (∀ j, Tendsto (fun ν ↦ (x ν).flowLine (c ν j) (τ ν j)) atTop (𝓝 (ℓ j 0))) →
      (∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) → (∀ j s t, v j (s, t + 1) = v j (s, t)) →
      (∀ j, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j))
        (univ ×ˢ Ico 0 1)) →
      (∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
            (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop
        (𝓝 (m j z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y))) →
      (∀ j, TendstoLocallyUniformlyOn
        (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) (e ∘ v j)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) →
      ∃ η₁ : Fin N → ℝ, (∀ j, 0 < η₁ j) ∧ ∀ ⦃η : Fin N → ℝ⦄, (∀ j, η j < η₁ j) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ (T : ∀ j, ∀ z ∈ Z j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun ν w ↦ σ.flowLineHamiltonian ((x (χ ν)).flowLine (c (χ ν) j))
            (τ (χ ν) j + w.1, w.2))
          (σ.J ((ℓ j).curve z.1)) e
          (fun ν w ↦ (x (χ ν)).cylinderMap (c (χ ν) j) (τ (χ ν) j + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z)),
      (∀ j z hz, (T j z hz).IsBalanced (η j) ∧ (T j z hz).IsStable ∧
        (T j z hz).IsAttached (T j z hz).sphere) →
      ∀ ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
        ⦃f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
      ∀ ⦃i : Fin k → Fin N⦄ ⦃s₀ : Fin k → ℝ⦄ ⦃t₀ : Fin k → AddCircle (1 : ℝ)⦄,
      (∀ a, (∀ ν, (x ν).domain.attachedIndex (f ν a) = c ν (i a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))) →
      ∀ ⦃g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν a, g ν a ∞ =
          (flagPoint (x (χ ν)).domain.data ((x (χ ν)).domain.parentDart (f (χ ν) a))).2 ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g ν a)) →
      ∀ ⦃δ : ℝ⦄ ⦃η' : Fin k → ℝ⦄ (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
        (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η' a) (fun ν ↦ x (χ ν)) (fun ν ↦ f (χ ν) a)
        (fun ν ↦ g ν a)),
      (∀ a, η' a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
      (∀ a, Tendsto (fun ν ↦ (x ν).sphereMap (f ν a).property
        (flagPoint (x ν).domain.data ((x ν).domain.parentDart (f ν a))).2) atTop
        (𝓝 ((L a).w₀ ∞))) →
      ∃ (S : Fin k → BubbleLevelTree 0) (u : ∀ d, (S d).ι → OnePoint ℂ → M),
      (∀ d, (L d).IsBubbleLevelTreeOf (S d) (u d)) ∧ ∀ j (z : ℝ × ℝ),
      Tendsto (fun ν ↦ ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, (x (χ ν)).sphereEnergy (f (χ ν) d).property) atTop
        (𝓝 (∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, (L d).totalEnergy)) ∧
      (∀ hz : z ∈ Z j, ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U
          ((T j z hz).sphere (T j z hz).root ∞) ∧
        ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          m j z + ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
            ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
        HasSameSpheres U (Sum.elim (T j z hz).sphere (Sigma.uncurry
          fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
            Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)) ∧
        HasSphereSum.{0} U fun φ ↦ ∑ X, φ ((T j z hz).sphere X) +
            ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∧
      ((z.1, Int.fract z.2) ∉ Z j →
        (∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
          ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
              OnePoint.almostComplexStructure
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
            ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
          HasSameSpheres U (Sigma.uncurry
            fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
              Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d) ∧
          HasSphereSum.{0} U fun φ ↦ ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∨
        ∀ a, p a = none → i a = j → s₀ a = z.1 → t₀ a = z.2 →
          ∑ d with IsAncestor p a d, (L d).totalEnergy = 0 ∧
          (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
          HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
            fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ₀, hδ₀, HF⟩ :=
    exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero σ (γx := γx) (γy := γy) (β := β)
      he he_inj
  refine ⟨δ₀, hδ₀, fun x N c τ ℓ Z v m hℓ hZ hvper hvint hm hw ↦ ?_⟩
  -- The shifted cylinders converge pointwise off the translates of `Z j`, as `e` is an embedding.
  have hind : Topology.IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  have hv (j : Fin N) : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j},
      Tendsto (fun ν ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) atTop (𝓝 (v j y)) :=
    fun y hy ↦ hind.tendsto_nhds_iff.2 ((hw j).tendsto_at hy)
  -- The thresholds of the trees of the bubbling points, level by level.
  have HB (j : Fin N) := exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none
    (σ := σ) (γx := γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x) (i := fun ν ↦ c ν j)
    (c := fun ν ↦ τ ν j) he he_inj (hℓ j) (hZ j) (hvper j) (hvint j) (hm j) (hv j)
  choose η₁ hη₁ HB using HB
  refine ⟨η₁, hη₁, fun η hη χ hχ T hT k p f hp i s₀ t₀ hlev g hg δ η' L hη' hL0 hL ↦ ?_⟩
  have hχ' : Tendsto χ atTop atTop := hχ.tendsto_atTop
  -- The merged tree of every component and its descendants along `x ∘ χ`, or sums `0`.
  obtain ⟨S, u, hSu, hF₀⟩ := HF (x := fun ν ↦ x (χ ν)) (f := fun ν ↦ f (χ ν))
    (fun ν ↦ hp (χ ν)) hg L hη' hL0
    fun a ↦ ((hL a).comp hχ').congr fun ν ↦ by rw [comp_apply, (hg ν a).1]
  refine ⟨S, u, hSu, fun j z ↦ ?_⟩
  -- The root components at `z`.
  set A : Finset (Fin k) := {a | p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} with hA
  have hAmem {a : Fin k} (ha : a ∈ A) : p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2 := by
    simpa [hA] using ha
  -- The spheres of the root components at `z` and their descendants, indexed through `A`.
  have hAW : HasSameSpheres (Sigma.uncurry
      fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
        Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)
      (Sigma.uncurry fun a : A ↦ Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d) :=
    hasSameSpheres_comp_equiv
      (Sigma.uncurry fun a : A ↦ Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)
      (Equiv.sigmaCongrLeft (β := fun a : A ↦ Σ d : {d // IsAncestor p a.val d}, (S d).ι)
        (Equiv.subtypeEquivRight (q := (· ∈ A)) fun a ↦ ⟨fun h ↦ by simpa [hA] using h, hAmem⟩))
  have hroot (a : A) (ν : ℕ) : (x ν).domain.parent (f ν a) = none := by
    rw [hp, (hAmem a.property).1, Option.map_none]
  have hidx (a : A) (ν : ℕ) : (x ν).domain.attachedIndex (f ν a) = c ν j := by
    rw [(hlev a).1 ν, (hAmem a.property).2.1]
  have hs (a : A) : Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν j) atTop (𝓝 z.1) := by
    have h := (hlev a).2.1
    rwa [(hAmem a.property).2.1, (hAmem a.property).2.2.1] at h
  have ht (a : A) : Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (z.2 : AddCircle (1 : ℝ))) := by
    have h := (hlev a).2.2
    rwa [(hAmem a.property).2.2.2] at h
  -- The limit points of the simplex of the components at `z` are that of the level at `z`.
  have hb₀ (a : A) : (L a).b₀ = (ℓ j).curve z.1 :=
    (L a).b₀_eq_curve_of_tendsto_sub (fun ν ↦ hidx a (χ ν)) ((hℓ j).comp hχ') ((hs a).comp hχ')
  set D : Fin k → ℝ := fun a ↦ ∑ d with IsAncestor p a d, (L d).totalEnergy
  -- The energy summed over the fixed trees of a component and its descendants is `D a`.
  have hD (a : A) : ∑ d with IsAncestor p a d, ∑ c, ω.energy (σ.J ((ℓ j).curve z.1))
      OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) (u d c) = D a := by
    rw [← hb₀ a]
    exact sum_isAncestor_sum_energy_eq_sum_totalEnergy σ (fun ν ↦ hp (χ ν)) L hSu a
  refine ⟨tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun d _ ↦
      (L d).tendsto_sphereEnergy_totalEnergy,
    fun hz ↦ ?_, fun hz ↦ ?_⟩
  · -- At a bubbling point: hang the trees on the tree of the limit cylinder at `z`.
    choose y hy hyz using fun a : A ↦ AddCircle.exists_coe_eq_tendsto_of_tendsto (ht a)
    obtain ⟨hTb, hTs, hTa⟩ := hT j z hz
    obtain ⟨R, U, hU, hUsum, hUW, hUφ⟩ := HB j (hη j) hχ hz (T j z hz)
      hTb hTs hTa (κ := A) (a := fun a ν ↦ f ν a)
      (fun ν ↦ (f ν).injective.comp Subtype.val_injective) hroot hidx
      (y := fun a ν ↦ ((OnePoint.cylinderCoord ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν j,
        y a ν))
      (fun a ν ↦ Prod.ext (by simp) (hy a ν).symm) (fun a ↦ (hs a).prodMk_nhds (hyz a))
      (q := fun a ↦ (L a).w₀ ∞) (fun a ↦ hL a)
      (g := fun a ν ↦ g ν a) (L := fun a ↦ L a)
      (Φ := fun a _ _ φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))
      (W := fun a ↦ Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)
      fun a ↦ (hF₀ a).imp (fun ⟨R, U, h, h'⟩ ↦ ⟨R, U, h, h', h'.hasSphereSum_sigma_subtype⟩)
        fun h ↦ ⟨fun ⟨⟨d, hd⟩, c⟩ ↦ h.1 d hd c, h.2⟩
    refine ⟨R, U, hU, ?_, hUW.trans (HasSameSpheres.rfl.sumElim hAW.symm),
      hasSphereSum_iff.2 fun φ hφ ↦ ?_⟩
    · rw [hUsum, ← Finset.sum_coe_sort A D]
      exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ hD a)
    · rw [hUφ.sum_eq φ hφ]
      exact congrArg _ (Finset.sum_coe_sort A fun a ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))
  · -- At a point that does not bubble: join the trees under one root.
    -- Smoothness and pseudoholomorphy for the structure of the level at `z`.
    set Q : (OnePoint ℂ → M) → Prop := fun u ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic OnePoint.almostComplexStructure (σ.J ((ℓ j).curve z.1)) u
    have hQ (w : M) : Q fun _ ↦ w := ⟨contMDiff_const, isPseudoholomorphic_const _ _ w⟩
    have hS (a : A) := hb₀ a ▸ hF₀ a
    rcases exists_bubbleLevelTree_or_forall_const_of_parent_eq_none
        (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := fun ν ↦ x (χ ν))
        (s := A) (v := fun a ν ↦ f (χ ν) a) (g := fun a ν ↦ g ν a) (fun a ↦ L a) (fun a ↦ hL0 a)
        (fun a ν ↦ (hg ν a).1) (fun a ν ↦ hroot a (χ ν)) (fun a ν ↦ hidx a (χ ν))
        (fun a ↦ (hs a).comp hχ') (fun a ↦ (ht a).comp hχ') he.continuous he_inj
        ((hw j).comp_tendsto hχ') rfl hz (Q := Q) hQ
        (W := fun a ↦ Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d)
        (fun a ↦ (hS a).imp (fun ⟨R, U, h, h6⟩ ↦
          ⟨R, U, h.toIsStableAttached, fun X ↦ ⟨h.contMDiff X, h.isPseudoholomorphic X⟩, h6⟩)
          fun h ⟨⟨d, hd⟩, c⟩ ↦ h.1 d hd c) with
      ⟨R, U, hU, hUQ, hUW⟩ | h0
    · -- The sums over the joined tree, regrouped over the components and their descendants.
      have hUsum : HasSphereSum.{0} U fun φ ↦ ∑ a : A, ∑ d with IsAncestor p a d, ∑ c, φ (u d c) :=
        hUW.hasSphereSum.trans <| hasSphereSum_iff.2 fun φ hφ ↦ by
          rw [Fintype.sum_sigma]
          exact Fintype.sum_congr _ _ fun a ↦ HasSphereSum.sum_eq
            (HasSameSpheres.hasSphereSum_sigma_subtype
              (.refl (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d))) φ hφ
      refine .inl ⟨R, U, ⟨hU, fun X ↦ (hUQ X).1, fun X ↦ (hUQ X).2⟩, ?_, hUW.trans hAW.symm,
        hasSphereSum_iff.2 fun φ hφ ↦ (hUsum.sum_eq φ hφ).trans
          (Finset.sum_coe_sort A fun a ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))⟩
      rw [hUsum.sum_energy, ← Finset.sum_coe_sort A D]
      exact Finset.sum_congr rfl fun a _ ↦ hD a
    · refine .inr fun a ha hi hs₀ ht₀ ↦ ?_
      have ha' : a ∈ A := by simp [hA, ha, hi, hs₀, ht₀]
      -- Every sphere of the fixed trees of `a` and its descendants is constant.
      have h0' : HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
          fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c) :=
        (hasSameSpheres_of_forall_const isEmptyElim (h0 ⟨a, ha'⟩)
          (V := Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d)).hasSphereSum_sigma_subtype
      exact ⟨(hD ⟨a, ha'⟩).symm.trans (h0'.eq_zero_of_isEmpty _ SmoothTwoForm.energy_const),
        fun d hd c ↦ h0 ⟨a, ha'⟩ ⟨⟨d, hd⟩, c⟩, h0'⟩

end SymplecticGeometry.Floer.Trajectory

end

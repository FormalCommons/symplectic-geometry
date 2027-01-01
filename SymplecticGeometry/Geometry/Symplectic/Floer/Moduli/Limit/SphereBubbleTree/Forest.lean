/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.AllChildren
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ConstRescaledLevels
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
the children that already have a tree are merged with the limit of `a` by the merge step
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`
(`AllChildren.lean`), whose data `Trajectory.SphereBubbleTreeLimit.AllChildrenMerge` this file
reads by their fields; a child without a tree is left out, as all the spheres of the fixed trees
of its descendants are constant. The trees of the children are pseudoholomorphic for the structure
at the limit point of the simplex of the child, which is that of `a`, since a component and each
component below it are attached at the same point of the same cylinder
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
the tree of a child are carried into the merged tree by its embedding as a full subtree
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel.map_isFullSubtreeEmbedding`).
The readings and centres of the levels of the fixed tree of `d` come from the merge step at
`d`, so the source of such a level says only that there are some
(`Trajectory.SphereBubbleTreeLimit.IsLevelReadings`, `AllChildren.lean`).

The identification is stated through `SymplecticGeometry.Floer.HasSameSpheres`, and the sums
follow from it by `SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sigma_subtype`
(`SphereSum.lean`). The statement that all the sums over the descendants of a component are `0`
is `SymplecticGeometry.Floer.HasSphereSum` over the empty family.

## Main definitions

* `BubbleLevelTree.IsMergedTree`: a merged tree of a component of a forest, whose non-constant
  spheres are those of the trees of the component and of its descendants, through given
  embeddings of sets of levels of these trees into it that keep the spheres, each set missing at
  most the root of its tree, and then only when the map of that tree is constant, unless all the
  spheres of the tree are constant.
* `Trajectory.IsMergedTreePoint`: the sequences of points that the trees of rescaled differences
  in the merged tree of a component are built from, at a component below it or at a level of the
  tree of such a component.
* `Trajectory.MergedTreeSource`: the sources of these points: a component, alone or with a level
  of its tree and one pair of readings and centres of the levels of that tree.
* `Trajectory.IsOutsideChildBubbles`: a relation between a source with a level `c₀` and a set of
  points, saying that the node of a child of its component, read at a child `c'` of `c₀`, tends
  to infinity wherever the set holds both the centre of `c'` and the reading of that node at `c₀`.

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`:
  a tree of spheres of every limit, a subsequence for the whole forest, and for every component
  `a`, either a stable tree of smooth, pseudoholomorphic, attached spheres, whose root sphere takes
  the value of the limit sphere of `a` at `∞`, whose non-constant spheres are those of the fixed
  trees of `a` and its descendants, into which the levels of the fixed tree of each of them go with
  their spheres, except perhaps a root whose limit sphere is constant, unless all the spheres of
  that fixed tree are constant, and every level of which is the image of a level of one of these
  fixed trees or, along the subsequence, a constant level of a tree of rescaled differences of the
  points of the children of `a` or of a descendant; or all the spheres of those fixed trees are
  constant, and the sums over them of functions vanishing on constant maps are all `0`.
* `Trajectory.sum_isAncestor_sum_energy_eq_sum_totalEnergy`: the energies of the spheres of the
  fixed trees of `a` and its descendants add up to the energies of their limit spheres plus their
  masses.
* `Trajectory.IsMergedTreePoint.compStrictMono`: a point of the merged tree of a component,
  read along a subsequence, is one for the data and the limits read along it.
* `Trajectory.isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint`: a constant
  level whose points come from given sources or from merged trees stays one when it is read along
  a further subsequence, in the indexing of that subsequence, with the relation of the value of
  its constant sphere to its source, and with the relation of the set of the points of its
  witness to its source carried to the sources read along the subsequence
  (`BubbleLevelTree.IsConstRescaledLevelWithPoints`).
* `Trajectory.isConstRescaledLevels_reindex_sumElim_isMergedTreePoint`: the same for a set of
  constant levels with one choice of witnesses (`BubbleLevelTree.IsConstRescaledLevels`), with
  each source kept, up to an injective relabelling, and the map along which the points of a merged
  tree are read from it composed with the subsequence.
* `Trajectory.isConstRescaledLevelsAcross_reindex_sumElim_isMergedTreePoint`: the same for one
  choice of witnesses that also relates trees with distinct sources
  (`BubbleLevelTree.IsConstRescaledLevelsAcross`).
* `Trajectory.isConstRescaledLevelsWithPoints_reindex_sumElim_isMergedTreePoint`: the same for one
  choice of witnesses that also records the points of its trees
  (`BubbleLevelTree.IsConstRescaledLevelsWithPoints`).
* `Trajectory.isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint`: the same
  for one choice of witnesses that does both
  (`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`); the two forms above are derived
  from it.
* `Trajectory.IsOutsideChildBubbles.comp`: the relation `Trajectory.IsOutsideChildBubbles` is
  kept along a subsequence; in the form of the hypothesis on the points of the lemmas above,
  `sumElim_isOutsideChildBubbles_comp` and, with the merged-tree sources kept,
  `sumElim_isOutsideChildBubbles_comp_comp`.
* `Trajectory.IsOutsideChildBubbles.tendsto_div_scale_of_isAncestor`: for a tree of rescaled
  differences whose points are in that relation with a source with level `c₀`, one of them the
  centre of a child `c'` of `c₀`, the scale of `c'` relative to `c₀` is infinitely smaller than
  the scales of the constant levels above that centre, where the readings at `c'` are affine in
  those at `c₀`; with the cases of a child level of a tree in the affine chart or in the chart at
  `∞` (`Trajectory.IsOutsideChildBubbles.tendsto_ε'_div_scale_of_isAncestor_fA`,
  `Trajectory.IsOutsideChildBubbles.tendsto_ε'_div_scale_of_isAncestor_fB`) and of the root of a
  tree in the affine chart below the root
  (`Trajectory.IsOutsideChildBubbles.tendsto_mul_ε'_root_div_scale_of_isAncestor`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation)
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **A merged tree of a component of a forest.** Let `p` be the parent map of a forest `Fin k`,
and let every component `d` come with a tree `T d`, with spheres `u d`, with a map `w d`, and with
an embedding `ι d` of the levels of a set `D d` of levels of `T d` into the levels of a tree `R`.
The tree `R` with spheres `U` is a merged tree of the component `a` through these embeddings, for
the structure `J` and the root value `m`, if:

* the spheres `U` are attached, smooth and `J`-holomorphic, the root sphere takes the value `m`
  at `∞`, and every level with a constant sphere has at least two children
  (`BubbleLevelTree.IsStablePseudoholomorphic`);
* the non-constant spheres `U` correspond one to one, maps included, to the non-constant spheres
  `u d c`, for `d` equal to `a` or a descendant of it (`HasSameSpheres`);
* for `d` equal to `a` or a descendant of it, the embedding `ι d` keeps the spheres,
  `U (ι d c) = u d c`, and either a level of `T d` outside `D d` is its root and `w d` is then
  constant, or every sphere `u d c` is constant.

Nothing is asked of `ι d` for the other components `d`. -/
structure IsMergedTree (R : BubbleLevelTree 0) (J : SmoothAlmostComplexStructure I M)
    (U : R.ι → OnePoint ℂ → M) (m : M) {k : ℕ} (p : Fin k → Option (Fin k)) (a : Fin k)
    {T : Fin k → BubbleLevelTree 0} (u : ∀ d, (T d).ι → OnePoint ℂ → M)
    (w : Fin k → OnePoint ℂ → M) (D : ∀ d, Set (T d).ι) (ι : ∀ d, D d ↪ R.ι) : Prop
    extends R.IsStablePseudoholomorphic J U m where
  /-- The non-constant spheres are those of the trees of `a` and of its descendants. -/
  hasSameSpheres : HasSameSpheres U (Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d)
  /-- The embedding of the levels of the tree of `a` or of a descendant keeps the spheres. -/
  sphere_eq (d : Fin k) (hd : IsAncestor p a d) (c : D d) : U (ι d c) = u d c
  /-- The embedding of the levels of the tree of `a` or of a descendant misses at most the root
  of that tree, and then `w d` is constant, unless all the spheres of that tree are constant. -/
  root_or_forall_const (d : Fin k) (hd : IsAncestor p a d) :
    (∀ c ∉ D d, c = (T d).root ∧ ∀ z z', w d z = w d z') ∨ ∀ c, ∃ m, u d c = fun _ ↦ m

end SymplecticGeometry.Floer.BubbleLevelTree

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

section IsMergedTreePoint

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

/-- **The sources of the points of merged trees.** For trees `T d` of the components `d` of a
forest, a source is a component `d` with `none`, for the points of the children of `d`, or with
a level `c` of `T d` and a pair `(Rd, q)` of readings and centres of the levels of `T d`, for the
readings and centres of the children of `c` through that one pair
(`Trajectory.IsMergedTreePoint`). -/
abbrev MergedTreeSource {k : ℕ} (T : Fin k → BubbleLevelTree 0) : Type :=
  Σ d, Option ((T d).ι × ((T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) × ((T d).ι → ℕ → ℝ × ℝ))

/-- A source of points of merged trees read along `χ`: the readings and centres that it carries
are taken along `χ`, and its component and level are kept. -/
def MergedTreeSource.comp {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ : ℕ → ℕ)
    (s : MergedTreeSource T) : MergedTreeSource T :=
  ⟨s.1, s.2.map fun r ↦ (r.1, fun c ν ↦ r.2.1 c (χ ν), fun c ν ↦ r.2.2 c (χ ν))⟩

/-- The source `s` read along `χ` has the component of `s`, and the level of `s`, if any, with its
readings and centres precomposed with `χ` in the sequence index. -/
theorem MergedTreeSource.comp_def {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ : ℕ → ℕ)
    (s : MergedTreeSource T) :
    s.comp χ = ⟨s.1, s.2.map fun r ↦ (r.1, fun c ν ↦ r.2.1 c (χ ν), fun c ν ↦ r.2.2 c (χ ν))⟩ :=
  (rfl)

/-- A source read along `χ` keeps its component. -/
@[simp]
theorem MergedTreeSource.fst_comp {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ : ℕ → ℕ)
    (s : MergedTreeSource T) : (s.comp χ).1 = s.1 :=
  (rfl)

@[simp]
theorem MergedTreeSource.comp_mk_none {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ : ℕ → ℕ)
    (d : Fin k) : MergedTreeSource.comp (T := T) χ ⟨d, none⟩ = ⟨d, none⟩ :=
  (rfl)

@[simp]
theorem MergedTreeSource.comp_mk_some {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ : ℕ → ℕ)
    (d : Fin k) (c : (T d).ι) (Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : (T d).ι → ℕ → ℝ × ℝ) :
    MergedTreeSource.comp χ ⟨d, Option.some (c, Rd, q)⟩ =
      ⟨d, Option.some (c, fun c ν ↦ Rd c (χ ν), fun c ν ↦ q c (χ ν))⟩ :=
  (rfl)

/-- A source read along the identity is the source itself. -/
@[simp]
theorem MergedTreeSource.comp_id {k : ℕ} {T : Fin k → BubbleLevelTree 0} (s : MergedTreeSource T) :
    s.comp id = s := by
  obtain ⟨d, _ | _⟩ := s <;> rfl

/-- A source read along `χ₀` and then along `χ` is the source read along `χ₀ ∘ χ`. -/
@[simp]
theorem MergedTreeSource.comp_comp {k : ℕ} {T : Fin k → BubbleLevelTree 0} (χ₀ χ : ℕ → ℕ)
    (s : MergedTreeSource T) : (s.comp χ₀).comp χ = s.comp (χ₀ ∘ χ) := by
  obtain ⟨d, _ | _⟩ := s <;> rfl

variable {σ} in
/-- **The points of the merged tree of a component.** For components `a` and `d` of a forest with
parent map `p`, whose components are `f ν` on the trajectories `x ν`, read through the
diffeomorphisms `g ν` of the sphere, with limits `L` and trees `T d` with spheres `u d`, the
predicate says that `d` is `a` or a descendant of it and that the sequence `w` is a point of the
merged tree of `a` from a source with component `d` (`Trajectory.MergedTreeSource`):

* from `⟨d, none⟩`, `w` is `0`, or is the point `invChart ((g ν d).symm y)`, in the coordinates
  `Complex.equivRealProdCLM`, of a child `b` of `d`, where `y` is the point of `f ν b` on `f ν d`;
* from `⟨d, some (c, Rd, q)⟩`, for a level `c` of `T d`, `Rd` and `q` are readings and centres of
  the levels of `T d` (`SphereBubbleTreeLimit.IsLevelReadings`), and `w` is the reading
  `Rd c ν ((g ν d).symm y)` of such a point `y`, or the centre `q c'` of a child `c'` of `c` in
  `T d`.

So all the points from one source are read through one pair of readings and centres. -/
def IsMergedTreePoint {e : M → F} {δ : ℝ} {k : ℕ} {η : Fin k → ℝ} (x : ℕ → Trajectory σ γx γy β)
    (p : Fin k → Option (Fin k)) (f : ∀ ν, Fin k → {v // v ∉ range (x ν).domain.cylinders})
    (g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ)
    (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ
      (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a))
    (T : Fin k → BubbleLevelTree 0) (u : ∀ d, (T d).ι → OnePoint ℂ → M) (a : Fin k)
    (s : MergedTreeSource T) (w : ℕ → ℝ × ℝ) : Prop :=
  IsAncestor p a s.1 ∧
    s.2.elim (w = (fun _ ↦ 0) ∨ ∃ b, p b = Option.some s.1 ∧ w = fun ν ↦
      equivRealProdCLM (invChart ((g ν s.1).symm
        ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))))
      fun r ↦ (L s.1).IsLevelReadings (T s.1) (u s.1) r.2.1 r.2.2 ∧
        ((∃ b, p b = Option.some s.1 ∧ w = fun ν ↦ r.2.1 r.1 ν ((g ν s.1).symm
          ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))) ∨
        ∃ c', (T s.1).parent c' = Option.some r.1 ∧ w = r.2.2 c')

variable {σ} {e : M → F} {δ : ℝ} {k : ℕ} {η : Fin k → ℝ} {x : ℕ → Trajectory σ γx γy β}
  {p : Fin k → Option (Fin k)} {f : ∀ ν, Fin k → {v // v ∉ range (x ν).domain.cylinders}}
  {g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  {L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ
    (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a)}
  {T : Fin k → BubbleLevelTree 0} {u : ∀ d, (T d).ι → OnePoint ℂ → M} {a d : Fin k}
  {w : ℕ → ℝ × ℝ}

@[simp]
theorem isMergedTreePoint_mk_none_iff :
    IsMergedTreePoint x p f g L T u a ⟨d, none⟩ w ↔ IsAncestor p a d ∧
      (w = (fun _ ↦ 0) ∨ ∃ b, p b = Option.some d ∧ w = fun ν ↦
        equivRealProdCLM (invChart ((g ν d).symm
          ((x ν).domain.flagPointToward (f ν d) (f ν b))))) :=
  Iff.rfl

@[simp]
theorem isMergedTreePoint_mk_some_iff {c : (T d).ι} {Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : (T d).ι → ℕ → ℝ × ℝ} :
    IsMergedTreePoint x p f g L T u a ⟨d, Option.some (c, Rd, q)⟩ w ↔ IsAncestor p a d ∧
      (L d).IsLevelReadings (T d) (u d) Rd q ∧
        ((∃ b, p b = Option.some d ∧ w = fun ν ↦ Rd c ν ((g ν d).symm
          ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∨
        ∃ c', (T d).parent c' = Option.some c ∧ w = q c') :=
  Iff.rfl

/-- A point of the merged tree of a descendant `b` of `a` is one of the merged tree of `a`, from
the same source. -/
theorem IsMergedTreePoint.of_isAncestor {b : Fin k} {s : MergedTreeSource T}
    (h : IsMergedTreePoint x p f g L T u b s w) (hab : IsAncestor p a b) :
    IsMergedTreePoint x p f g L T u a s w :=
  ⟨hab.trans h.1, h.2⟩

/-- **A point of the merged tree along a subsequence.** If `w` is a point of the merged tree of
`a` from the source `s`, then, for a strictly increasing `χ`, the sequence `w (χ ν)` is one for the
trajectories, components, maps and limits taken along `χ` (`SphereBubbleTreeLimit.compStrictMono`),
from the source `s` with its readings and centres read along `χ` (`MergedTreeSource.comp`,
`SphereBubbleTreeLimit.IsLevelReadings.compStrictMono`). -/
theorem IsMergedTreePoint.compStrictMono {s : MergedTreeSource T}
    (h : IsMergedTreePoint x p f g L T u a s w) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
      (fun a ↦ (L a).compStrictMono hχ) T u a (s.comp χ) (fun ν ↦ w (χ ν)) := by
  obtain ⟨d, _ | ⟨c, Rd, q⟩⟩ := s
  · obtain ⟨had, rfl | ⟨b, hb, rfl⟩⟩ := isMergedTreePoint_mk_none_iff.1 h
    · exact isMergedTreePoint_mk_none_iff.2 ⟨had, .inl rfl⟩
    · exact isMergedTreePoint_mk_none_iff.2 ⟨had, .inr ⟨b, hb, rfl⟩⟩
  · obtain ⟨had, hRd, ⟨b, hb, rfl⟩ | ⟨c', hc', rfl⟩⟩ := isMergedTreePoint_mk_some_iff.1 h
    · exact isMergedTreePoint_mk_some_iff.2
        ⟨had, hRd.compStrictMono hχ, .inl ⟨b, hb, rfl⟩⟩
    · exact isMergedTreePoint_mk_some_iff.2
        ⟨had, hRd.compStrictMono hχ, .inr ⟨c', hc', rfl⟩⟩

/-- **A constant level with points of merged trees and its points recorded, in the indexing of a
subsequence.** Let a level `X` of a tree `R` be a constant level of a tree of rescaled differences
along `ψ` whose points come from sources `A`, or from the merged tree of a component `r a` of the
forest, with the set of its points related to its source by `W`
(`BubbleLevelTree.IsConstRescaledLevelWithPoints`). Let `χ = ψ ∘ χ'` with `χ'` and `χ` strictly
increasing. If the source `A' s` allows the points `w ∘ χ` for the points `w` that `A s` allows,
and `r' (ρ a) = r a`, then `X` is such a level along the whole sequence for the sources `A'` and
the merged trees of the components `r' a` of the data read along `χ`. If the relation `V` between
a source, the base point and the value of the constant sphere implies the relation `V'` for that
source read along `χ`, the level keeps it; if `W s Z` implies `W'` of that source read along `χ`
and of the readings along `χ` of the sequences of `Z`, the set of the points of the new witness
satisfies `W'`. It combines `BubbleLevelTree.IsConstRescaledLevelWithPoints.comp_strictMono`,
`BubbleLevelTree.IsConstRescaledLevelWithPoints.reindex` and
`Trajectory.IsMergedTreePoint.compStrictMono`. -/
theorem isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {X : R.ι}
    {σ' κ κ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop} {r : κ → Fin k} {r' : κ' → Fin k}
    {ψ χ' χ : ℕ → ℕ} {V : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {V' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {W : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    {W' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    (hX : R.IsConstRescaledLevelWithPoints U ψ (Sum.elim A fun s : Σ _ : κ, MergedTreeSource T ↦
      IsMergedTreePoint x p f g L T u (r s.1) s.2) V W X)
    (hχ' : StrictMono χ') (hχ : StrictMono χ) (hψχ : ψ ∘ χ' = χ)
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) (ρ : κ → κ') (hρ : ∀ a, r' (ρ a) = r a)
    (hV : ∀ s w m, V s w m → V' (Sum.map id (fun s ↦ ⟨ρ s.1, s.2.comp χ⟩) s) w m)
    (hW : ∀ s Z, W s Z →
      W' (Sum.map id (fun s ↦ ⟨ρ s.1, s.2.comp χ⟩) s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelWithPoints U id (Sum.elim A' fun s : Σ _ : κ', MergedTreeSource T ↦
      IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
        (fun a ↦ (L a).compStrictMono hχ) T u (r' s.1) s.2) V' W' X := by
  subst hψχ
  -- The level holds along `ψ ∘ χ'`; it is read in the indexing of `ψ ∘ χ'`, with the sources
  -- read along `ψ ∘ χ'`.
  refine (hX.comp_strictMono hχ').reindex (χ := ψ ∘ χ') (φ := id)
    (Sum.map id fun s ↦ ⟨ρ s.1, s.2.comp (ψ ∘ χ')⟩) (fun s w hw ↦ ?_) hV hW
  rcases s with s | s
  · exact hA s w hw
  · rw [Sum.map_inr, Sum.elim_inr, hρ]
    exact hw.compStrictMono hχ

/-- **Constant levels with one choice of witnesses that relates distinct sources and records the
points of the trees, and points of merged trees, in the indexing of a subsequence.** The same as
`Trajectory.isConstRescaledLevels_reindex_sumElim_isMergedTreePoint` below, for one choice of
witnesses that moreover relates levels of trees with distinct sources by `D` and the set of the
points of each tree to its source by `W`
(`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`): the levels of `G` keep such a choice,
relating distinct sources by `D'` and the points by `W'`, if `D` implies `D'` for the sources
moved by `ρ` and the centres and scales of both levels read along `χ'`, and `W s Z` implies `W'`
of the same source moved by `ρ` and of the readings along `χ` of the sequences of `Z`. For the
relation `IsOutsideChildBubbles` on the merged-tree sources read along `χ₀`,
`Trajectory.sumElim_isOutsideChildBubbles_comp_comp` gives the hypothesis on `W`. -/
theorem isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {G : Set R.ι}
    {σ' κ κ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop} {r : κ → Fin k} {r' : κ' → Fin k}
    {χ₀ ψ χ' χ : ℕ → ℕ} {V : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {V' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {D : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ →
      σ' ⊕ (Σ _ : κ, MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {D' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ →
      σ' ⊕ (Σ _ : κ', MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {W : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    {W' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    (hG : R.IsConstRescaledLevelsAcrossWithPoints U ψ
      (Sum.elim A fun s : Σ _ : κ, MergedTreeSource T ↦
        IsMergedTreePoint x p f g L T u (r s.1) (s.2.comp χ₀)) V D W G)
    (hχ' : StrictMono χ') (hχ : StrictMono χ) (hψχ : ψ ∘ χ' = χ)
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) {ρ : κ → κ'} (hρ_inj : Injective ρ)
    (hρ : ∀ a, r' (ρ a) = r a)
    (hV : ∀ s w m, V s w m → V' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) w m)
    (hD : ∀ s c ε w s₁ c₁ ε₁ w₁, D s c ε w s₁ c₁ ε₁ w₁ →
      D' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) (c ∘ χ') (ε ∘ χ') w
        (Sum.map id (Sigma.map ρ fun _ ↦ id) s₁) (c₁ ∘ χ') (ε₁ ∘ χ') w₁)
    (hW : ∀ s Z, W s Z →
      W' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelsAcrossWithPoints U id
      (Sum.elim A' fun s : Σ _ : κ', MergedTreeSource T ↦
        IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
          (fun a ↦ (L a).compStrictMono hχ) T u (r' s.1) (s.2.comp (χ₀ ∘ χ))) V' D' W' G := by
  subst hψχ
  -- The levels hold along `ψ ∘ χ'`, relating distinct sources by `D'` after these are moved by
  -- `ρ`; they are read in the indexing of `ψ ∘ χ'`, with the same sources, moved by `ρ`.
  refine (hG.comp_strictMono hχ' (D' := fun s c ε w s₁ c₁ ε₁ w₁ ↦
      D' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) c ε w
        (Sum.map id (Sigma.map ρ fun _ ↦ id) s₁) c₁ ε₁ w₁) hD).reindex (χ := ψ ∘ χ') (φ := id)
    (Sum.map_injective.2 ⟨injective_id, hρ_inj.sigma_map fun _ ↦ injective_id⟩)
    (fun s w hw ↦ ?_) hV (fun _ _ _ _ _ _ _ _ h ↦ h) hW
  rcases s with s | s
  · exact hA s w hw
  · rw [Sum.map_inr, Sum.elim_inr, Sigma.map, hρ, ← MergedTreeSource.comp_comp]
    exact hw.compStrictMono hχ

/-- **Constant levels with one choice of witnesses that relates distinct sources, and points of
merged trees, in the indexing of a subsequence.** The same as
`Trajectory.isConstRescaledLevels_reindex_sumElim_isMergedTreePoint` below, for one choice of
witnesses that moreover relates levels of trees with distinct sources by `D`
(`BubbleLevelTree.IsConstRescaledLevelsAcross`): the levels of `G` keep such a choice, relating
distinct sources by `D'`, if `D` implies `D'` for the sources moved by `ρ` and the centres and
scales of both levels read along `χ'`. -/
theorem isConstRescaledLevelsAcross_reindex_sumElim_isMergedTreePoint
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {G : Set R.ι}
    {σ' κ κ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop} {r : κ → Fin k} {r' : κ' → Fin k}
    {χ₀ ψ χ' χ : ℕ → ℕ} {V : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {V' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {D : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ →
      σ' ⊕ (Σ _ : κ, MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {D' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ →
      σ' ⊕ (Σ _ : κ', MergedTreeSource T) → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    (hG : R.IsConstRescaledLevelsAcross U ψ (Sum.elim A fun s : Σ _ : κ, MergedTreeSource T ↦
      IsMergedTreePoint x p f g L T u (r s.1) (s.2.comp χ₀)) V D G)
    (hχ' : StrictMono χ') (hχ : StrictMono χ) (hψχ : ψ ∘ χ' = χ)
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) {ρ : κ → κ'} (hρ_inj : Injective ρ)
    (hρ : ∀ a, r' (ρ a) = r a)
    (hV : ∀ s w m, V s w m → V' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) w m)
    (hD : ∀ s c ε w s₁ c₁ ε₁ w₁, D s c ε w s₁ c₁ ε₁ w₁ →
      D' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) (c ∘ χ') (ε ∘ χ') w
        (Sum.map id (Sigma.map ρ fun _ ↦ id) s₁) (c₁ ∘ χ') (ε₁ ∘ χ') w₁) :
    R.IsConstRescaledLevelsAcross U id (Sum.elim A' fun s : Σ _ : κ', MergedTreeSource T ↦
      IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
        (fun a ↦ (L a).compStrictMono hχ) T u (r' s.1) (s.2.comp (χ₀ ∘ χ))) V' D' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_across.1 <|
    isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint
      (isConstRescaledLevelsAcrossWithPoints_true_iff_across.2 hG) hχ' hχ hψχ hA hρ_inj hρ hV hD
      fun _ _ _ ↦ trivial

/-- **Constant levels with one choice of witnesses and points of merged trees, in the indexing of
a subsequence.** Let a set `G` of levels of a tree `R` be constant levels of trees of rescaled
differences along `ψ` with one choice of witnesses (`BubbleLevelTree.IsConstRescaledLevels`),
whose points come from sources `A`, or from the merged tree of a component `r a` of the forest
from a source `s` read along a map `χ₀` of the sequence index (`Trajectory.MergedTreeSource.comp`).
Let `χ = ψ ∘ χ'` with `χ'` and `χ` strictly increasing. If the source `A' s` allows the points
`w ∘ χ` for the points `w` that `A s` allows, and `r' (ρ a) = r a` for an injective `ρ`, then the
levels of `G` are such levels along the whole sequence, for the sources `A'` and, from the source
`⟨ρ a, s⟩`, the points of the merged tree of `r' (ρ a)` of the data read along `χ` from the
source `s` read along `χ₀ ∘ χ`. If the relation `V` between a source, the base point and the
value of the constant sphere implies `V'` for the same source moved by `ρ`, the levels keep it.

Unlike `Trajectory.isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint`, the sources
are not replaced by their readings, and only the map `χ₀` along which they are read changes: two
distinct sources may have the same readings and centres along `χ`, and the trees of rescaled
differences from these two sources need not have rescalings that are not equivalent. -/
theorem isConstRescaledLevels_reindex_sumElim_isMergedTreePoint
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {G : Set R.ι}
    {σ' κ κ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop} {r : κ → Fin k} {r' : κ' → Fin k}
    {χ₀ ψ χ' χ : ℕ → ℕ} {V : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {V' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → ℝ × ℝ → M → Prop}
    (hG : R.IsConstRescaledLevels U ψ (Sum.elim A fun s : Σ _ : κ, MergedTreeSource T ↦
      IsMergedTreePoint x p f g L T u (r s.1) (s.2.comp χ₀)) V G)
    (hχ' : StrictMono χ') (hχ : StrictMono χ) (hψχ : ψ ∘ χ' = χ)
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) {ρ : κ → κ'} (hρ_inj : Injective ρ)
    (hρ : ∀ a, r' (ρ a) = r a)
    (hV : ∀ s w m, V s w m → V' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) w m) :
    R.IsConstRescaledLevels U id (Sum.elim A' fun s : Σ _ : κ', MergedTreeSource T ↦
      IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
        (fun a ↦ (L a).compStrictMono hχ) T u (r' s.1) (s.2.comp (χ₀ ∘ χ))) V' G :=
  isConstRescaledLevelsAcross_true_iff.1 <|
    isConstRescaledLevelsAcross_reindex_sumElim_isMergedTreePoint
      (isConstRescaledLevelsAcross_true_iff.2 hG) hχ' hχ hψχ hA hρ_inj hρ hV
      fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- **Constant levels with one choice of witnesses that records the points of the trees, and
points of merged trees, in the indexing of a subsequence.** The same as
`Trajectory.isConstRescaledLevels_reindex_sumElim_isMergedTreePoint`, for one choice of witnesses
that moreover relates the set of the points of each tree to its source by `W`
(`BubbleLevelTree.IsConstRescaledLevelsWithPoints`): the levels of `G` keep such a choice, with
the points related by `W'`, if `W s Z` implies `W'` of the same source moved by `ρ` and of the
readings along `χ` of the sequences of `Z`. For the relation `IsOutsideChildBubbles` on the
merged-tree sources read along `χ₀`, `Trajectory.sumElim_isOutsideChildBubbles_comp_comp` gives
this hypothesis. -/
theorem isConstRescaledLevelsWithPoints_reindex_sumElim_isMergedTreePoint
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {G : Set R.ι}
    {σ' κ κ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop} {r : κ → Fin k} {r' : κ' → Fin k}
    {χ₀ ψ χ' χ : ℕ → ℕ} {V : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {V' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → ℝ × ℝ → M → Prop}
    {W : σ' ⊕ (Σ _ : κ, MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    {W' : σ' ⊕ (Σ _ : κ', MergedTreeSource T) → Set (ℕ → ℝ × ℝ) → Prop}
    (hG : R.IsConstRescaledLevelsWithPoints U ψ (Sum.elim A fun s : Σ _ : κ, MergedTreeSource T ↦
      IsMergedTreePoint x p f g L T u (r s.1) (s.2.comp χ₀)) V W G)
    (hχ' : StrictMono χ') (hχ : StrictMono χ) (hψχ : ψ ∘ χ' = χ)
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) {ρ : κ → κ'} (hρ_inj : Injective ρ)
    (hρ : ∀ a, r' (ρ a) = r a)
    (hV : ∀ s w m, V s w m → V' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) w m)
    (hW : ∀ s Z, W s Z →
      W' (Sum.map id (Sigma.map ρ fun _ ↦ id) s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelsWithPoints U id (Sum.elim A' fun s : Σ _ : κ', MergedTreeSource T ↦
      IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν))
        (fun a ↦ (L a).compStrictMono hχ) T u (r' s.1) (s.2.comp (χ₀ ∘ χ))) V' W' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1 <|
    isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint
      (isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 hG) hχ' hχ hψχ hA hρ_inj hρ hV
      (fun _ _ _ _ _ _ _ _ _ ↦ trivial) hW

/-- Let `d` be `a` or a descendant of it, let `Rd` and `q` be readings and centres of the levels of
`T d`, and let `j i` be children of `d`. A point of the merged tree of the single component `d`
from the source `s`, for these readings and centres and for the points of the children `j i` on
`d` (`BubbleLevelTree.IsMergedLevelPoint`), is a point of the merged tree of `a` from the source
with component `d` that carries the level `s`, if any, with `Rd` and `q`. -/
theorem isMergedTreePoint_of_isMergedLevelPoint {κ : Type*} {j : κ → Fin k}
    (hj : ∀ i, p (j i) = Option.some d) (had : IsAncestor p a d)
    {Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : (T d).ι → ℕ → ℝ × ℝ}
    (hRd : (L d).IsLevelReadings (T d) (u d) Rd q) {s : Option (T d).ι}
    (h : (T d).IsMergedLevelPoint (fun i ν ↦ (g ν d).symm
      ((x ν).domain.flagPointToward (f ν d) (f ν (j i)))) Rd q s w) :
    IsMergedTreePoint x p f g L T u a ⟨d, s.map fun c ↦ (c, Rd, q)⟩ w := by
  cases s with
  | none =>
    exact isMergedTreePoint_mk_none_iff.2
      ⟨had, (isMergedLevelPoint_none_iff.1 h).imp id fun ⟨i, h⟩ ↦ ⟨j i, hj i, h⟩⟩
  | some c =>
    exact isMergedTreePoint_mk_some_iff.2
      ⟨had, hRd, (isMergedLevelPoint_some_iff.1 h).imp (fun ⟨i, h⟩ ↦ ⟨j i, hj i, h⟩) id⟩

end IsMergedTreePoint

section IsOutsideChildBubbles

omit [I.Boundaryless] [CompactSpace M]

variable {σ} in
/-- **Points of a merged-tree source outside the bubbles of the children of its level.** For a
source `⟨d, some (c₀, Rd, q)⟩` and a set `Z` of sequences, the relation says: for every child
`c'` of `c₀` in `T d`, every child `b` of `d` in the forest, and any two sequences `w, w'` of
`Z`, the reading at `c'` of the node of `b` on `d`, `Rd c' ν ((g ν d).symm y)`, tends to infinity
in norm along the indices `ν` at which `w ν` is the centre `q c' ν` and `w' ν` is the reading
`Rd c₀ ν ((g ν d).symm y)` of that node at `c₀`. For a source `⟨d, none⟩` it is `True`.

So if both the centre `q c'` and the reading at `c₀` of the node of `b` lie in `Z`, that node,
read at `c'`, tends to infinity (`IsOutsideChildBubbles.tendsto_of_mem`): the node of `b` does
not fall into the bubble at `c'`. The relation asks for the limit along the indices
where two points of `Z` agree with the centre and the node reading, and not only when they are
these sequences, so that it passes to subsequences (`IsOutsideChildBubbles.comp`): a sequence
`w ∘ χ` can equal `q c' ∘ χ` where `w` is not `q c'`. It has no clause for the centres `q c''`
of the other children of `c₀`: it is kept this weak, and such a clause can be added where a use
needs it. -/
def IsOutsideChildBubbles {k : ℕ} (x : ℕ → Trajectory σ γx γy β) (p : Fin k → Option (Fin k))
    (f : ∀ ν, Fin k → {v // v ∉ range (x ν).domain.cylinders})
    (g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ)
    (T : Fin k → BubbleLevelTree 0) (s : MergedTreeSource T) (Z : Set (ℕ → ℝ × ℝ)) : Prop :=
  s.2.elim True fun r ↦ ∀ c', (T s.1).parent c' = Option.some r.1 → ∀ b, p b = Option.some s.1 →
    ∀ w ∈ Z, ∀ w' ∈ Z, Tendsto (fun ν ↦ ‖r.2.1 c' ν ((g ν s.1).symm
        ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))‖)
      (atTop ⊓ 𝓟 {ν | w ν = r.2.2 c' ν ∧ w' ν = r.2.1 r.1 ν ((g ν s.1).symm
        ((x ν).domain.flagPointToward (f ν s.1) (f ν b)))}) atTop

variable {σ} {k : ℕ} {x : ℕ → Trajectory σ γx γy β}
  {p : Fin k → Option (Fin k)} {f : ∀ ν, Fin k → {v // v ∉ range (x ν).domain.cylinders}}
  {g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  {T : Fin k → BubbleLevelTree 0} {d : Fin k} {Z : Set (ℕ → ℝ × ℝ)}

@[simp]
theorem isOutsideChildBubbles_mk_none : IsOutsideChildBubbles x p f g T ⟨d, none⟩ Z :=
  trivial

theorem isOutsideChildBubbles_mk_some_iff {c₀ : (T d).ι}
    {Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : (T d).ι → ℕ → ℝ × ℝ} :
    IsOutsideChildBubbles x p f g T ⟨d, Option.some (c₀, Rd, q)⟩ Z ↔
      ∀ c', (T d).parent c' = Option.some c₀ → ∀ b, p b = Option.some d →
        ∀ w ∈ Z, ∀ w' ∈ Z, Tendsto (fun ν ↦ ‖Rd c' ν ((g ν d).symm
            ((x ν).domain.flagPointToward (f ν d) (f ν b)))‖)
          (atTop ⊓ 𝓟 {ν | w ν = q c' ν ∧ w' ν = Rd c₀ ν ((g ν d).symm
            ((x ν).domain.flagPointToward (f ν d) (f ν b)))}) atTop :=
  Iff.rfl

/-- The relation holds for the empty set of points, from every source. -/
theorem isOutsideChildBubbles_empty (s : MergedTreeSource T) :
    IsOutsideChildBubbles x p f g T s ∅ := by
  obtain ⟨d, _ | ⟨c₀, Rd, q⟩⟩ := s
  · exact isOutsideChildBubbles_mk_none
  · exact isOutsideChildBubbles_mk_some_iff.2 fun _ _ _ _ _ h ↦ h.elim

/-- The relation holds for every subset of a set for which it holds. -/
theorem IsOutsideChildBubbles.mono {s : MergedTreeSource T} {Z' : Set (ℕ → ℝ × ℝ)}
    (h : IsOutsideChildBubbles x p f g T s Z) (hZ : Z' ⊆ Z) :
    IsOutsideChildBubbles x p f g T s Z' := by
  obtain ⟨d, _ | ⟨c₀, Rd, q⟩⟩ := s
  · exact isOutsideChildBubbles_mk_none
  · exact isOutsideChildBubbles_mk_some_iff.2 fun c' hc' b hb w hw w' hw' ↦
      isOutsideChildBubbles_mk_some_iff.1 h c' hc' b hb w (hZ hw) w' (hZ hw')

/-- **A node outside the bubble of a child.** If the centre `q c'` of a child `c'` of `c₀` and the
reading at `c₀` of the node of a child `b` of `d` both lie in a set `Z` in relation with the
source `⟨d, some (c₀, Rd, q)⟩`, then the reading of that node at `c'` tends to infinity in
norm. -/
theorem IsOutsideChildBubbles.tendsto_of_mem {c₀ c' : (T d).ι}
    {Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : (T d).ι → ℕ → ℝ × ℝ}
    (h : IsOutsideChildBubbles x p f g T ⟨d, Option.some (c₀, Rd, q)⟩ Z)
    (hc' : (T d).parent c' = Option.some c₀) (hq : q c' ∈ Z) {b : Fin k}
    (hb : p b = Option.some d)
    (hR : (fun ν ↦ Rd c₀ ν ((g ν d).symm ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∈ Z) :
    Tendsto (fun ν ↦ ‖Rd c' ν ((g ν d).symm
      ((x ν).domain.flagPointToward (f ν d) (f ν b)))‖) atTop atTop := by
  simpa using isOutsideChildBubbles_mk_some_iff.1 h c' hc' b hb _ hq _ hR

/-- **Along a subsequence.** If a set `Z` is in relation with a source `s`, then, for `χ` tending
to infinity, the set of the sequences of `Z` read along `χ` is in relation with the source `s`
read along `χ` (`MergedTreeSource.comp`), for the trajectories, components and maps read along
`χ`. `Trajectory.sumElim_isOutsideChildBubbles_comp` puts it in the form of the hypothesis on
the points of `BubbleLevelTree.IsConstRescaledLevelWithPoints.reindex`. -/
theorem IsOutsideChildBubbles.comp {s : MergedTreeSource T}
    (h : IsOutsideChildBubbles x p f g T s Z) {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop) :
    IsOutsideChildBubbles (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν)) T (s.comp χ)
      ((fun w ν ↦ w (χ ν)) '' Z) := by
  obtain ⟨d, _ | ⟨c₀, Rd, q⟩⟩ := s
  · exact isOutsideChildBubbles_mk_none
  rw [MergedTreeSource.comp_mk_some]
  refine isOutsideChildBubbles_mk_some_iff.2 fun c' hc' b hb _ ⟨w, hw, hwχ⟩ _ ⟨w', hw', hwχ'⟩ ↦ ?_
  subst hwχ hwχ'
  -- The indices at which the sequences read along `χ` agree are sent by `χ` to indices at which
  -- the sequences themselves agree.
  refine (isOutsideChildBubbles_mk_some_iff.1 h c' hc' b hb w hw w' hw').comp ?_
  exact tendsto_inf.2 ⟨hχ.mono_left inf_le_left, tendsto_principal.2 (mem_inf_of_right
    (mem_principal_self _))⟩

/-- **Along a subsequence, with other sources.** For sources that are either of a type `σ'`, whose
sets of points are in relation `A`, or merged-tree sources, whose sets of points are in the
relation `IsOutsideChildBubbles`, the relation is carried along `χ`, tending to infinity, by the
map that relabels the merged-tree sources by `ρ` and reads them along `χ`
(`MergedTreeSource.comp`), if `A s` implies `A' s` of the sequences read along `χ`. This is
the hypothesis on the points of `BubbleLevelTree.IsConstRescaledLevelWithPoints.reindex` for the
sources of `Trajectory.isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint`. -/
theorem sumElim_isOutsideChildBubbles_comp {σ' κ κ' : Type*}
    {A A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop)
    (hA : ∀ s Z, A s Z → A' s ((fun w ν ↦ w (χ ν)) '' Z)) (ρ : κ → κ')
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource T)) (Z : Set (ℕ → ℝ × ℝ))
    (h : Sum.elim A (fun s : Σ _ : κ, MergedTreeSource T ↦ IsOutsideChildBubbles x p f g T s.2)
      s Z) :
    Sum.elim A' (fun s : Σ _ : κ', MergedTreeSource T ↦ IsOutsideChildBubbles
      (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν)) T s.2)
      (Sum.map id (fun s ↦ ⟨ρ s.1, s.2.comp χ⟩) s) ((fun w ν ↦ w (χ ν)) '' Z) := by
  rcases s with s | s
  · exact hA s Z h
  · exact IsOutsideChildBubbles.comp h hχ

/-- **Along a subsequence, with other sources kept.** The same as
`Trajectory.sumElim_isOutsideChildBubbles_comp`, for merged-tree sources read along a map `χ₀`
(`MergedTreeSource.comp`) and relabelled by `ρ`, but not replaced by their readings along `χ`:
the relation for the source `s` read along `χ₀` gives the relation, for the trajectories,
components and maps read along `χ`, for `s` read along `χ₀ ∘ χ` (`MergedTreeSource.comp_comp`).
This is the hypothesis on the points of
`Trajectory.isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint` and
`Trajectory.isConstRescaledLevelsWithPoints_reindex_sumElim_isMergedTreePoint`. -/
theorem sumElim_isOutsideChildBubbles_comp_comp {σ' κ κ' : Type*}
    {A A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {χ₀ χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop)
    (hA : ∀ s Z, A s Z → A' s ((fun w ν ↦ w (χ ν)) '' Z)) (ρ : κ → κ')
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource T)) (Z : Set (ℕ → ℝ × ℝ))
    (h : Sum.elim A (fun s : Σ _ : κ, MergedTreeSource T ↦
      IsOutsideChildBubbles x p f g T (s.2.comp χ₀)) s Z) :
    Sum.elim A' (fun s : Σ _ : κ', MergedTreeSource T ↦ IsOutsideChildBubbles
      (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) (fun ν ↦ g (χ ν)) T (s.2.comp (χ₀ ∘ χ)))
      (Sum.map id (Sigma.map ρ fun _ ↦ id) s) ((fun w ν ↦ w (χ ν)) '' Z) := by
  rcases s with s | s
  · exact hA s Z h
  · rw [Sum.map_inr, Sum.elim_inr, Sigma.map, ← MergedTreeSource.comp_comp]
    exact IsOutsideChildBubbles.comp h hχ

/-- **The scale of a child level is small against the constant levels above its centre.** Let
`Q` be a tree of rescaled differences of points `zQ` along `φ`, tending to infinity, whose set of
points is in relation with the source `⟨d, some (c₀, Rd, q)⟩`, and let `c'` be a child of `c₀`
whose centre `q c'` is the point `zQ a₀`. Let the readings at `c'` be, eventually, those at `c₀`
minus `q c'`, divided by `δ`. If every other point of `Q` is the reading at `c₀` of the node of a
child of `d`, or is already far from `zQ a₀` at the scale `δ`, then for each constant level `xQ`
of `Q` above `zQ a₀`, the ratio `δ (φ ν) / εQ xQ (φ ν)` tends to `0`.

The relation places the nodes of the children of `d` far from `q c'` at the scale `δ`, which is
the hypothesis of `BubbleLevelTree.IsRescalingTree.tendsto_div_scale_of_isAncestor`. The relation
says nothing of the centres of the other children of `c₀`, so a point of `Q` that is one of them
has to be far from `zQ a₀` at the scale `δ` by the second alternative. -/
theorem IsOutsideChildBubbles.tendsto_div_scale_of_isAncestor {w₀ : ℝ × ℝ} {s : Type*}
    {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ} {φ : ℕ → ℕ} {eQ : s ↪ Q.ι}
    {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ)
    (hφ : Tendsto φ atTop atTop) {c₀ c' : (T d).ι} {Rd : (T d).ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : (T d).ι → ℕ → ℝ × ℝ}
    (h : IsOutsideChildBubbles x p f g T ⟨d, Option.some (c₀, Rd, q)⟩ (range zQ))
    (hc' : (T d).parent c' = Option.some c₀) {δ : ℕ → ℝ}
    (hR : ∀ᶠ ν in atTop, ∀ y, Rd c' ν y = (δ ν)⁻¹ • (Rd c₀ ν y - q c' ν)) {a₀ : s}
    (ha₀ : zQ a₀ = q c')
    (hZ : ∀ a ≠ a₀, (∃ b, p b = Option.some d ∧ zQ a = fun ν ↦ Rd c₀ ν ((g ν d).symm
        ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∨
      Tendsto (fun ν ↦ ‖(δ ν)⁻¹ • (zQ a ν - zQ a₀ ν)‖) atTop atTop)
    {xQ : Q.ι} (hx : xQ ∉ range eQ) (hxa : IsAncestor Q.parent xQ (eQ a₀)) :
    Tendsto (fun ν ↦ δ (φ ν) / εQ xQ (φ ν)) atTop (𝓝 0) := by
  refine hQ.tendsto_div_scale_of_isAncestor (δ := fun ν ↦ δ (φ ν)) (fun a ha ↦ ?_) hx hxa
  refine Tendsto.comp (g := fun ν ↦ ‖(δ ν)⁻¹ • (zQ a ν - zQ a₀ ν)‖) ?_ hφ
  rcases hZ a ha with ⟨b, hb, ha'⟩ | h'
  · -- The point `zQ a` is the reading at `c₀` of the node of `b`, which, read at `c'`, tends to
    -- infinity by the relation.
    refine (h.tendsto_of_mem hc' (ha₀ ▸ mem_range_self a₀) hb (ha' ▸ mem_range_self a)).congr' ?_
    filter_upwards [hR] with ν hν
    rw [hν, ha₀, ha']
  · exact h'

omit [NormedSpace ℝ F]

variable {A B : Type*} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)} {fA : ∀ z, (SA z).ι → (T d).ι}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)} {fB : ∀ z, (SB z).ι → (T d).ι}
  {w₀ : ℝ × ℝ} {s : Type*} {Q : BubbleLevelTree w₀} {zQ : s → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ}
  {φ : ℕ → ℕ} {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}

/-- **The scale of a child level of a tree in the affine chart.** Let `D` be readings and centres
of the levels of `T d` (`BubbleLevelTree.ReadingsAndCentres`), and let `j` be a child of a level
`i` of a tree `SA z` at a bubbling point in the affine chart, where the composed scales of `i` are
eventually nonzero, with `fA z j` a child of `fA z i` in `T d`. Let the set of points of a tree
`Q` of rescaled differences along `φ`, tending to infinity, be in relation with the source
`⟨d, some (fA z i, D.R, D.p)⟩`, with `zQ a₀` the centre `D.p (fA z j)`, and let every other point
of `Q` be the reading at `fA z i` of the node of a child of `d`, or be far from `zQ a₀` at the
scale `(SA z).ε' j`. Then for each constant level `xQ` of `Q` above `zQ a₀`, the ratio
`(SA z).ε' j (φ ν) / εQ xQ (φ ν)` tends to `0`. -/
theorem IsOutsideChildBubbles.tendsto_ε'_div_scale_of_isAncestor_fA
    (D : (T d).ReadingsAndCentres SA fA SB fB) (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ)
    (hφ : Tendsto φ atTop atTop) {z : A} {i j : (SA z).ι} (hij : (SA z).parent j = Option.some i)
    (hc' : (T d).parent (fA z j) = Option.some (fA z i))
    (hε : ∀ᶠ ν in atTop, (SA z).ε i ν * (SA z).ε' i ν ≠ 0)
    (h : IsOutsideChildBubbles x p f g T ⟨d, Option.some (fA z i, D.R, D.p)⟩ (range zQ))
    {a₀ : s} (ha₀ : zQ a₀ = D.p (fA z j))
    (hZ : ∀ a ≠ a₀, (∃ b, p b = Option.some d ∧ zQ a = fun ν ↦ D.R (fA z i) ν ((g ν d).symm
        ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∨
      Tendsto (fun ν ↦ ‖((SA z).ε' j ν)⁻¹ • (zQ a ν - zQ a₀ ν)‖) atTop atTop)
    {xQ : Q.ι} (hx : xQ ∉ range eQ) (hxa : IsAncestor Q.parent xQ (eQ a₀)) :
    Tendsto (fun ν ↦ (SA z).ε' j (φ ν) / εQ xQ (φ ν)) atTop (𝓝 0) :=
  h.tendsto_div_scale_of_isAncestor hQ hφ hc' (hε.mono fun _ hν ↦ D.R_fA_of_parent_eq_some hij hν)
    ha₀ hZ hx hxa

/-- **The scale of a child level of a tree in the chart at `∞`.** The same as
`Trajectory.IsOutsideChildBubbles.tendsto_ε'_div_scale_of_isAncestor_fA` for a child `j` of a level
`i` of a tree `SB z` at a bubbling point in the chart at `∞`: the readings at `fB z j` are those
at `fB z i`, recentred at `(SB z).s' j` and divided by `(SB z).ε' j`. -/
theorem IsOutsideChildBubbles.tendsto_ε'_div_scale_of_isAncestor_fB
    (D : (T d).ReadingsAndCentres SA fA SB fB) (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ)
    (hφ : Tendsto φ atTop atTop) {z : B} {i j : (SB z).ι} (hij : (SB z).parent j = Option.some i)
    (hc' : (T d).parent (fB z j) = Option.some (fB z i))
    (hε : ∀ᶠ ν in atTop, (SB z).ε i ν * (SB z).ε' i ν ≠ 0)
    (h : IsOutsideChildBubbles x p f g T ⟨d, Option.some (fB z i, D.R, D.p)⟩ (range zQ))
    {a₀ : s} (ha₀ : zQ a₀ = D.p (fB z j))
    (hZ : ∀ a ≠ a₀, (∃ b, p b = Option.some d ∧ zQ a = fun ν ↦ D.R (fB z i) ν ((g ν d).symm
        ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∨
      Tendsto (fun ν ↦ ‖((SB z).ε' j ν)⁻¹ • (zQ a ν - zQ a₀ ν)‖) atTop atTop)
    {xQ : Q.ι} (hx : xQ ∉ range eQ) (hxa : IsAncestor Q.parent xQ (eQ a₀)) :
    Tendsto (fun ν ↦ (SB z).ε' j (φ ν) / εQ xQ (φ ν)) atTop (𝓝 0) :=
  h.tendsto_div_scale_of_isAncestor hQ hφ hc' (hε.mono fun _ hν ↦ D.R_fB_of_parent_eq_some hij hν)
    ha₀ hZ hx hxa

/-- **The scale of the root of a tree in the affine chart, below the root.** Let `D` be readings
and centres of the levels of `T d` (`BubbleLevelTree.ReadingsAndCentres`), and let the image
`fA z (SA z).root` of the root of a tree `SA z` at a bubbling point in the affine chart be a child
of the root of `T d`. Let the set of points of a tree `Q` of rescaled differences along `φ`,
tending to infinity, be in relation with the source `⟨d, some ((T d).root, D.R, D.p)⟩`, with
`zQ a₀` the centre `D.p (fA z (SA z).root)`, and let every other point of `Q` be the reading at
the root of `T d` of the node of a child of `d`, or be far from `zQ a₀` at the scale
`ε₀A z ν * (SA z).ε' (SA z).root ν`. Then for each constant level `xQ` of `Q` above `zQ a₀`, the
ratio of that scale at `φ ν` to `εQ xQ (φ ν)` tends to `0`.

For the trees of `SphereBubbleTreeLimit.IsLevelReadings`, `ε₀A z` is `1`. -/
theorem IsOutsideChildBubbles.tendsto_mul_ε'_root_div_scale_of_isAncestor
    (D : (T d).ReadingsAndCentres SA fA SB fB) (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ)
    (hφ : Tendsto φ atTop atTop) {z : A}
    (hc' : (T d).parent (fA z (SA z).root) = Option.some (T d).root)
    (h : IsOutsideChildBubbles x p f g T ⟨d, Option.some ((T d).root, D.R, D.p)⟩ (range zQ))
    {a₀ : s} (ha₀ : zQ a₀ = D.p (fA z (SA z).root))
    (hZ : ∀ a ≠ a₀, (∃ b, p b = Option.some d ∧ zQ a = fun ν ↦ D.R (T d).root ν ((g ν d).symm
        ((x ν).domain.flagPointToward (f ν d) (f ν b)))) ∨
      Tendsto (fun ν ↦ ‖(ε₀A z ν * (SA z).ε' (SA z).root ν)⁻¹ • (zQ a ν - zQ a₀ ν)‖) atTop atTop)
    {xQ : Q.ι} (hx : xQ ∉ range eQ) (hxa : IsAncestor Q.parent xQ (eQ a₀)) :
    Tendsto (fun ν ↦ ε₀A z (φ ν) * (SA z).ε' (SA z).root (φ ν) / εQ xQ (φ ν)) atTop (𝓝 0) :=
  h.tendsto_div_scale_of_isAncestor hQ hφ hc' (.of_forall (D.R_fA_root z)) ha₀ hZ hx hxa

end IsOutsideChildBubbles

open Classical in
/-- **The merged trees of all the sphere components, along one subsequence.** There is a positive
function `δ₀` on the simplex with the following property. Let `x ν` be trajectories whose sphere
components form the forest `Fin k` with parent map `p`, through equivalences `f ν`; let `g ν a` be
pseudoholomorphic Möbius maps sending `∞` to the node of `f ν a` toward its parent; and let `L a`
be a limit of the components `f ν a` read through `g ν a`, for gaps `η a < δ₀ (L a).b₀`, that does
not bubble at `∞`, such that the values of `f ν a` at that node tend to `(L a).w₀ ∞`. Then
there are, for every component `d`, a tree `T d` of `L d` with spheres `u d`, with its trees at the
bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), and a strictly increasing `φ`, such
that, for every component `a`, one of the following holds:

* there are a tree `R` with spheres `U` and, for every component `d`, an embedding `ι d` of the
  levels of a set `D d` of levels of `T d` into `R`, such that `R` is a merged tree of `a` through
  these embeddings, for the structure `σ.J (L a).b₀` and the root value `(L a).w₀ ∞`
  (`BubbleLevelTree.IsMergedTree`): its spheres are attached, smooth and
  `σ.J (L a).b₀`-holomorphic, the root sphere takes the value `(L a).w₀ ∞` at `∞`, every level
  with a constant sphere has at least two children, its non-constant spheres are those of the
  `u d` for `d` equal to `a` or a descendant of it, `ι d` keeps the spheres for these `d`, and a
  level of `T d` outside `D d` is its root, with `(L d).w₀` constant, unless every sphere of `u d`
  is constant; and such that every
  level `X` of `R` is either `ι d c` for a level
  `c` of `T d`, for `d` equal to `a` or a descendant of it; or a constant level of a tree of
  rescaled differences along `φ` (`BubbleLevelTree.IsConstRescaledLevel`), whose points all come
  from one source `⟨d, s⟩` (`Trajectory.IsMergedTreePoint`, `Trajectory.MergedTreeSource`), for
  `d` equal to `a` or a descendant of it: for `s = none`, each of
  them is `0` or the point `invChart ((g ν d).symm y)`, in the coordinates
  `Complex.equivRealProdCLM`, of a child `b` of `d`, `y` being the point of `f ν b` on `f ν d`;
  for `s = some (c, Rd, q)`, `c` is a level of `T d` and `Rd`, `q` are readings and centres of the
  levels of `T d` (`SphereBubbleTreeLimit.IsLevelReadings`), one pair for all these points, and each
  of them is the reading
  `Rd c ν ((g ν d).symm y)` of such a point `y`, or the centre `q c'` of a child `c'` of `c` in
  `T d`;
* every sphere `u d c`, for `d` equal to `a` or a descendant of it, is constant, and so, for every
  function on maps that vanishes on constant maps, its sum over these spheres is `0`.

The embeddings `ι d` that make `R` a merged tree are the ones that cover its levels, so the levels
of `R` that do not come from a tree of rescaled differences are the images of the levels of the
trees `T d` under these embeddings.

A constant level of a tree of rescaled differences along `φ` is one along `φ ∘ ψ` for every
strictly increasing `ψ` (`BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`), so all of this
also holds along every further subsequence.

The readings of the second case are given for each point on its own, so the points of one tree of
rescaled differences at a level of `T d` need not be read with the same readings. -/
theorem exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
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
      ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M) (D : ∀ d, Set (T d).ι)
          (ι : ∀ d, D d ↪ R.ι),
          R.IsMergedTree (σ.J (L a).b₀) U ((L a).w₀ ∞) p a u (fun d ↦ (L d).w₀) D ι ∧
          ∀ X, (∃ d, IsAncestor p a d ∧ ∃ c, ι d c = X) ∨
            R.IsConstRescaledLevel U φ
              (IsMergedTreePoint x p (fun ν ↦ f ν) g L T u a) (fun _ _ _ ↦ True) X) ∨
        (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
        HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
          fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
  obtain ⟨δ₀, hδ₀, H⟩ :=
    exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const σ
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
    (fun a φ ψ hψ h ↦ h.imp (fun ⟨R, U, D, ι, hR, hcov⟩ ↦
      ⟨R, U, D, ι, hR, fun X ↦ (hcov X).imp id fun h ↦ h.comp_strictMono hψ⟩) id)
    fun a Ψ hΨ ih ↦ ?_
  -- The children of `a` with a tree: those below which not every sphere is constant.
  set P : Fin k → Prop := fun b ↦ ¬ ∀ d, IsAncestor p b d → ∀ c, ∃ m, u d c = fun _ ↦ m
  choose S V DV ιV hV hVcov using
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
    (S := S) (V := V)
    (fun b ↦ hb₀ b.property.1 ▸ (hV b).toIsStablePseudoholomorphic) (hTu a) hΨ
  refine ⟨φ, hφ, ?_⟩
  -- The non-constant spheres of the fixed trees of `a` and of its descendants are those of the
  -- fixed tree of `a` and of the fixed trees of the descendants of the children with a tree: the
  -- descendants of a child without a tree have only constant spheres.
  have hsame := (HasSameSpheres.sumElim_sigma .rfl fun b ↦ (hV b).hasSameSpheres).trans
    (hasSameSpheres_sumElim_sigma_isAncestor hwf u a P fun b _ hPb ↦ not_not.1 hPb)
  rcases hres with hm | hsame0
  · obtain ⟨m⟩ := hm
    -- One embedding of the levels of each fixed tree into the merged tree `m.R` of the merge
    -- step for `a`: that of the merge step for `a`, that of the tree of the child above it,
    -- composed with the embedding of that child's tree, for a descendant of a child with a
    -- tree, and the empty one otherwise. Each contains the levels of `m.R` that the merge step at
    -- `a`, or the claim at that child, gives for it.
    have hι : ∀ d, ∃ (D' : Set (T d).ι) (ι' : D' ↪ m.R.ι), (∀ c, m.U (ι' c) = u d c) ∧
        (IsAncestor p a d → (∀ c ∉ D', c = (T d).root ∧ ∀ z z', (L d).w₀ z = (L d).w₀ z') ∨
          ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
        (d = a → ∀ c, ∃ c', ι' c' = m.ιT c) ∧
        ∀ b (hb : p b = Option.some a ∧ P b), IsAncestor p b d →
          ∀ c, ∃ c', ι' c' = m.ιK ⟨b, hb⟩ (ιV ⟨b, hb⟩ d c) := by
      intro d
      by_cases hda : d = a
      · subst hda
        exact ⟨m.D, m.ιT, m.U_ιT, fun _ ↦ .inl m.of_notMem_D, fun _ c ↦ ⟨c, rfl⟩,
          fun b hb hbd ↦ (not_isAncestor_of_parent_eq_some hwf hb.1 hbd).elim⟩
      by_cases hb : ∃ b : {b // p b = Option.some a ∧ P b}, IsAncestor p b.val d
      · -- A descendant of a child with a tree: compose with the embedding of that child's tree.
        obtain ⟨b, hbd⟩ := hb
        refine ⟨DV b d, (ιV b d).trans (m.ιK b), fun c ↦ ?_,
          fun _ ↦ (hV b).root_or_forall_const d hbd, fun h ↦ (hda h).elim,
          fun b' hb' hb'd c ↦ ?_⟩
        · rw [Embedding.trans_apply, (m.isFullSubtreeEmbedding_ιK b).sphere_eq,
            (hV b).sphere_eq d hbd]
        · obtain rfl : b' = b.val := eq_of_isAncestor_of_parent_eq_some hwf hb'.1 b.property.1
            hb'd hbd
          exact ⟨c, rfl⟩
      · -- Otherwise the embedding is empty: a descendant of `a` other than `a` lies below a child
        -- without a tree, and has only constant spheres.
        refine ⟨∅, Embedding.ofIsEmpty, fun c ↦ c.property.elim, fun had ↦ .inr ?_,
          fun h ↦ (hda h).elim, fun b' hb' hb'd ↦ (hb ⟨⟨b', hb'⟩, hb'd⟩).elim⟩
        obtain rfl | ⟨b', hb', hb'd⟩ := isAncestor_iff_eq_or_exists_parent_eq_some.1 had
        · exact (hda rfl).elim
        exact not_not.1 (fun hP ↦ hb ⟨⟨b', hb', hP⟩, hb'd⟩) d hb'd
    choose D' ι' hι'U hι'D hι'T hι'K using hι
    refine .inl ⟨m.R, m.U, D', ι', ⟨m.isStablePseudoholomorphic, m.hasSameSpheres.trans hsame,
      fun d _ ↦ hι'U d, hι'D⟩, fun X ↦ ?_⟩
    rcases m.levels X with ⟨c, rfl⟩ | ⟨⟨b, hb, hPb⟩, j, rfl⟩ | hX
    · -- A level of the fixed tree of `a`.
      obtain ⟨c', hc'⟩ := hι'T a rfl c
      exact .inl ⟨a, .rfl, c', hc'⟩
    · -- A level of the tree of a child `b` with a tree: one of that tree's levels, carried along.
      have hab : IsAncestor p a b := isAncestor_of_parent_eq_some hb
      rcases hVcov ⟨b, hb, hPb⟩ j with ⟨d, hbd, c, rfl⟩ | hj
      · obtain ⟨c', hc'⟩ := hι'K d b ⟨hb, hPb⟩ hbd c
        exact .inl ⟨d, hab.trans hbd, c', hc'⟩
      · exact .inr (((hj.comp_strictMono hφ).map_isFullSubtreeEmbedding
          (m.isFullSubtreeEmbedding_ιK ⟨b, hb, hPb⟩)).mono id
          (fun _ _ h ↦ h.of_isAncestor hab) fun _ _ _ _ ↦ trivial)
    · -- A constant level of a tree of rescaled differences at `a`.
      exact .inr (hX.mono (fun s ↦ ⟨a, s.map fun c ↦ (c, m.Rd, m.q)⟩) (fun _ _ hz ↦
        isMergedTreePoint_of_isMergedLevelPoint (j := Subtype.val) (fun b ↦ b.property.1) .rfl
          m.isLevelReadings hz) fun _ _ _ _ ↦ trivial)
  · have hU := hsame0.trans hsame
    exact .inr ⟨fun d hd c ↦ hasSameSpheres_iff_of_isEmpty.1 hU.symm ⟨⟨d, hd⟩, c⟩,
      hU.hasSphereSum_sigma_subtype⟩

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

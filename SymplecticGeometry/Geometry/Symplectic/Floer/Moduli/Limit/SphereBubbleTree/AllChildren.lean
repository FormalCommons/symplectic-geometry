/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Merge
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ReplaceLeavesEmbedding
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RescalingTreeJoin
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import TauCeti.Logic.Function.Extend

/-!
# One sphere component's limit, merged with the trees of all its children

`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` merges a tree of the
limit `L` of a sphere component `a ν` with the trees `S k` of those of its children whose
points on `a ν` do not tend to `∞`, into a tree `R₀` that may be a single constant level that is
not stable. This file gives a merge step that leaves out no child and always has a stable tree, so
that it can be applied again at the parent of `a ν`.

The point of a child `k` that tends to `∞` gives `v k = L.w₀ ∞`: the values of the child at its
node toward `a ν` are those of `a ν` at the point of the child, and these tend to `L.w₀ ∞` since
`∞` does not bubble (`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`, as in
`SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_some`). So `R₀` and the trees `S k` of these
children all have root spheres with the value `L.w₀ ∞` at `∞`.

These trees are joined where they meet in the limit. Read in the chart at `∞` of `a ν`
(`OnePoint.invChart`), the points `y k ν` of these children tend to `0`, which stands for the
point `∞` and so for `R₀`. The points are eventually pairwise distinct and distinct
from `0` (`SymplecticGeometry.Floer.TrajectoryDomain.injective_optionElim_invChart`):
distinct children are attached at distinct points
(`SymplecticGeometry.Floer.TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward`), and
no child at the node of `a ν` along its `parentDart`, which `g ν` sends `∞` to
(`SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward`). With at
least two trees, along a further subsequence, the points form a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), and the trees are put in place of its
leaves, with the constant sphere `L.w₀ ∞` on its other levels
(`SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding`):
these constant levels are the ghost spheres between the limit of `a ν` and the children whose
points come together at `∞`, as in the proof of Theorem 5.3.1 of [McDuffSalamon2012]. With one
tree, that tree is kept. Either way each joined tree is a full subtree of the result, and with
several trees the result is the tree of rescaled differences with its leaves replaced
(`SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding`).

The tree `R₀` is left out when it is a single constant level: then the spheres of the
tree of `L` and of the trees of the children whose points do not tend to `∞` are all constant,
and only the points of the children are joined. If nothing is then left, every sphere of a tree
of `L` and of the trees of the children is constant. This is stated as an identification of their
non-constant spheres with those of the empty family
(`SymplecticGeometry.Floer.hasSameSpheres_of_forall_const`).

In both cases the theorem identifies the non-constant spheres with their maps
(`SymplecticGeometry.Floer.HasSameSpheres`): those of the joined tree are those of the tree of
`L` and of the trees of all the children. This is the identification of the spheres of `R₀`
together with that of the join, regrouped by
`SymplecticGeometry.Floer.hasSameSpheres_sumElim_sigma_option` and
`SymplecticGeometry.Floer.hasSameSpheres_sigma_subtype_of_forall_const`. It gives the sums of
functions that vanish on constant maps
(`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sumElim_sigma`). The energy is one
(`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is `L.totalEnergy`,
the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`).

The merge step takes a strictly increasing `Ψ` and chooses its subsequence inside it. It is
proved by applying `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` to
the sequences read along `Ψ`
(`SphereBubbleTreeLimit.compStrictMono`,
`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.compStrictMono`), with the trees of `L` at its
bubbling points read along `Ψ` (`SphereBubbleTreeLimit.IsTreeAt.compStrictMono`). Its readings
at the levels of these trees are those of `L` at the steps of `Ψ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono`), and they are extended to
every step (`Function.extend`, `Function.extend_mem`) by readings and centres for `L`
itself, which `SymplecticGeometry.Floer.BubbleLevelTree.exists_readingsAndCentres` gives for the
trees of `L` at its bubbling points, since these map jointly injectively into `T` and miss its
root (`Trajectory.SphereBubbleTreeLimit.injective_sumElim_sigma`,
`SymplecticGeometry.Floer.BubbleLevelTree.root_notMem_range_sumElim_sigma`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.optionSpheres`: the spheres of a tree and of a family
  of trees, as one family over `Option`, as the joined trees carry them.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings`: readings and centres of the levels of a tree
  of a limit, given by its trees at the bubbling points, as the merge step gives them.
* `Trajectory.SphereBubbleTreeLimit.AllChildrenMerge`: a tree of spheres merging the tree of a
  limit with the trees of all the children, with the trees it joins, the readings and centres of
  the levels of the limit's tree, and where each of its levels comes from: the first alternative
  of the merge step.

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`: along a
  subsequence `Ψ ∘ φ` of a given subsequence `Ψ`, where `φ` depends on a given tree of spheres of
  `L`, either a stable tree of smooth, pseudoholomorphic, attached spheres whose root sphere
  takes the value `L.w₀ ∞` at `∞` and whose non-constant spheres are those of the tree of `L` and
  of the trees of all the children, in which
  the tree `R₀`, unless it is a single constant level, and the trees of the children
  whose points tend to `∞` are full subtrees, and which, when there are several of these, is the
  tree of rescaled differences of their points in the chart at `∞` with its leaves replaced by
  them, and each level of which is a level of the tree of `L`, a level of the tree of a child, or
  a constant level of a tree of rescaled differences whose points are all read in the chart at
  `∞` of `a ν` or all at one level of the tree of `L`; or every sphere of these trees is constant.
  The readings of the points and the trees at the bubbling points in this account are those of
  `L` itself, so that merge steps at several components can refine one subsequence in turn.
* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_embedding_or_forall_const`: the
  parts of the merge step that its callers use, namely the subsequence, the stable tree, its
  spheres, the embeddings of the tree of `L` and of the trees of the children into it, the
  readings and centres of the levels of the tree of `L`
  (`Trajectory.SphereBubbleTreeLimit.IsLevelReadings`), and where each level of the stable tree
  comes from.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w : ℝ × ℝ} {M : Type*} {κ : Type*}

/-- The spheres of a tree `R₀` and of trees `S k` as one family over `Option κ`, the tree of an
index `i` being `i.elim R₀ S`: the spheres `U₀` of `R₀` at `none`, and the spheres `V k` of
`S k` at `some k`. -/
def optionSpheres (R₀ : BubbleLevelTree w) (S : κ → BubbleLevelTree w)
    (U₀ : R₀.ι → OnePoint ℂ → M) (V : ∀ k, (S k).ι → OnePoint ℂ → M) :
    ∀ i : Option κ, (i.elim R₀ S).ι → OnePoint ℂ → M :=
  fun i ↦ @Option.rec κ (fun i ↦ (i.elim R₀ S).ι → OnePoint ℂ → M) U₀ V i

variable (R₀ : BubbleLevelTree w) (S : κ → BubbleLevelTree w) (U₀ : R₀.ι → OnePoint ℂ → M)
  (V : ∀ k, (S k).ι → OnePoint ℂ → M)

@[simp]
theorem optionSpheres_none : optionSpheres R₀ S U₀ V none = U₀ := (rfl)

@[simp]
theorem optionSpheres_some (k : κ) : optionSpheres R₀ S U₀ V (Option.some k) = V k := (rfl)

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

omit [I.Boundaryless] [TopologicalSpace M] [CompactSpace M] in
/-- **Where the levels of a joined tree come from.** Let `R₀` be a tree with spheres `U₀`, in
which the trees `S k`, `k ∈ s`, are full subtrees through `ι k`, with an account `C` of its
levels from a tree `T` (`BubbleLevelTree.LevelSources`), whose trees of rescaled differences are
along `ψ₁` and have, at a level `c` of `T`, points that are sequences `z ∘ φ₁` with `Y (some c) z`,
and which has every level of `T` but its root. Let `R` be a tree with spheres `U` in which `R₀`,
indexed by `none`, and the trees `S k`, `k ∉ s`, indexed by `some k`, are full subtrees through
`ιS`, for the indices of a set `A` that has every `some k` and has `none` unless `R₀` is a single
level with a constant sphere. Let every level of `R` be a level of one of these trees, or a
constant level of a tree of rescaled differences along `Φ ∘ φ'`, with `Φ = φ₁ ∘ ψ₁`, whose points
all satisfy `Y s` for one source `s` (`BubbleLevelTree.IsConstRescaledLevel`).

If the levels of `T` other than its root and the trees `S k` are stable, then the levels of `T`
that `C` has, when `none ∈ A`, and all the trees `S k` sit in `R` with their spheres, a level of
`T` left out is its root, and every level of `R` is one of these, or a constant level of such a
tree of rescaled differences. -/
private theorem exists_levels_of_join {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
    (hT : ∀ c, c ≠ T.root → (∀ z z', u c z = u c z') →
      2 ≤ Nat.card {d // T.parent d = Option.some c})
    {κ : Type} {s : Finset κ} {S : κ → BubbleLevelTree 0} {V : ∀ k, (S k).ι → OnePoint ℂ → M}
    (hS : ∀ k, (S k).IsStable (V k)) {R₀ : BubbleLevelTree 0} {U₀ : R₀.ι → OnePoint ℂ → M}
    {ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R₀.ι}
    (hι : ∀ k : {k // k ∈ s}, R₀.IsFullSubtreeEmbedding U₀ (S k) (V k) (ι k))
    {φ₁ ψ₁ Φ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hΦ : Φ = φ₁ ∘ ψ₁) {Z : T.ι → Set (ℕ → ℝ × ℝ)}
    (C : R₀.LevelSources U₀ T u (fun k : {k // k ∈ s} ↦ S k) ι ψ₁ Z)
    (hCD : ∀ c ∉ C.D, c = T.root) {Y : Option T.ι → (ℕ → ℝ × ℝ) → Prop}
    (hZ : ∀ c, ∀ z ∈ Z c, ∃ z', z = (fun ν ↦ z' (φ₁ ν)) ∧ Y (Option.some c) z')
    {A : Set (Option {k // k ∉ s})} (hsomeA : ∀ k, Option.some k ∈ A)
    (hnoneA : none ∉ A → (∀ c, c = R₀.root) ∧ ∀ z z', U₀ R₀.root z = U₀ R₀.root z')
    {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    {ιS : ∀ i : A, (i.val.elim R₀ fun k ↦ S k).ι ↪ R.ι}
    (hfull : ∀ i : A, R.IsFullSubtreeEmbedding U (i.val.elim R₀ fun k ↦ S k)
      (optionSpheres R₀ (fun k : {k // k ∉ s} ↦ S k) U₀ (fun k ↦ V k) i.val) (ιS i))
    {φ' : ℕ → ℕ} (hφ' : StrictMono φ')
    (hcov : ∀ X, (∃ i j, ιS i j = X) ∨ R.IsConstRescaledLevel U (Φ ∘ φ') Y X) :
    ∃ (D : Set T.ι) (ιT : D ↪ R.ι) (ιK : ∀ k, (S k).ι ↪ R.ι),
      (∀ c, U (ιT c) = u c) ∧ (∀ c ∉ D, c = T.root ∧ (c ∉ C.D ∨ none ∉ A)) ∧
      (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)) ∧
      ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨ R.IsConstRescaledLevel U (Φ ∘ φ') Y X := by
  classical
  -- A child whose point does not tend to `∞` makes the merged tree more than one constant
  -- level, so that tree is joined.
  have hnone (k : {k // k ∈ s}) : none ∈ A := by
    by_contra h
    obtain ⟨hone, hc⟩ := hnoneA h
    have h2 := (hS k).two_le_natCard (S k).root fun z z' ↦ by
      rw [← (hι k).sphere_eq, hone (ι k _)]; exact hc z z'
    have : Subsingleton {d // (S k).parent d = Option.some (S k).root} :=
      ⟨fun d d' ↦ Subtype.ext ((ι k).injective ((hone _).trans (hone _).symm))⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  -- The joined trees with their spheres: `R₀` at `none`, and `S k` at `some k`.
  have hfull_none (h : none ∈ A) : R.IsFullSubtreeEmbedding U R₀ U₀ (ιS ⟨none, h⟩) := by
    have := hfull ⟨none, h⟩
    rwa [optionSpheres_none] at this
  have hfull_some (k : {k // k ∉ s}) :
      R.IsFullSubtreeEmbedding U (S k) (V k) (ιS ⟨Option.some k, hsomeA k⟩) := by
    have := hfull ⟨Option.some k, hsomeA k⟩
    rwa [optionSpheres_some] at this
  -- The levels of `T` that the merged tree has, when it is joined.
  let D : Set T.ι := {c | c ∈ C.D ∧ none ∈ A}
  let ιT : D ↪ R.ι := ⟨fun c ↦ ιS ⟨none, c.property.2⟩ (C.ιT ⟨c, c.property.1⟩), fun c c' h ↦
    Subtype.ext (Subtype.mk.inj (C.ιT.injective ((ιS _).injective h)))⟩
  have hιT (c : D) : U (ιT c) = u c :=
    ((hfull_none c.property.2).sphere_eq _).trans (C.sphere_ιT _)
  -- A level of `T` that is lost is its root.
  have hD (c : T.ι) (hc : c ∉ D) : c = T.root ∧ (c ∉ C.D ∨ none ∉ A) := by
    by_cases hcD : c ∈ C.D
    · have hA : none ∉ A := fun h ↦ hc ⟨hcD, h⟩
      obtain ⟨hone, hc'⟩ := hnoneA hA
      refine ⟨by_contra fun hcr ↦ ?_, .inr hA⟩
      have h2 := hT c hcr fun z z' ↦ by
        rw [← C.sphere_ιT ⟨c, hcD⟩, hone (C.ιT _)]; exact hc' z z'
      have hd (d : {d // T.parent d = Option.some c}) : d.val ∈ C.D :=
        by_contra fun h' ↦ T.ne_root_of_parent_eq_some d.property (hCD d.val h')
      have : Subsingleton {d // T.parent d = Option.some c} :=
        ⟨fun d d' ↦ Subtype.ext (Subtype.mk.inj (C.ιT.injective
          ((hone (C.ιT ⟨d, hd d⟩)).trans (hone (C.ιT ⟨d', hd d'⟩)).symm)))⟩
      have := Finite.card_le_one_iff_subsingleton.2 this
      omega
    · exact ⟨hCD c hcD, .inl hcD⟩
  -- The trees of all the children in the joined tree.
  let ιK (k : κ) : (S k).ι ↪ R.ι :=
    if hk : k ∈ s then (ι ⟨k, hk⟩).trans (ιS ⟨none, hnone ⟨k, hk⟩⟩)
    else ιS ⟨Option.some ⟨k, hk⟩, hsomeA _⟩
  have hιK_mem (k : κ) (hk : k ∈ s) :
      ιK k = (ι ⟨k, hk⟩).trans (ιS ⟨none, hnone ⟨k, hk⟩⟩) := dite_eq_left hk
  have hιK_not (k : κ) (hk : k ∉ s) : ιK k = ιS ⟨Option.some ⟨k, hk⟩, hsomeA _⟩ := dite_eq_right hk
  have hK (k : κ) : R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k) := by
    by_cases hk : k ∈ s
    · rw [hιK_mem k hk]; exact (hι ⟨k, hk⟩).trans (hfull_none (hnone ⟨k, hk⟩))
    · rw [hιK_not k hk]; exact hfull_some ⟨k, hk⟩
  -- Each level of a joined tree is a level of `T`, of a tree `S k`, or a constant level of a
  -- tree of rescaled differences of `C`, whose points are read along `φ₁` and which stays such a
  -- tree along `φ₁ ∘ ψ₁ ∘ φ'`.
  have hSij (i : A) (j) : (∃ c, ιT c = ιS i j) ∨ (∃ k j', ιK k j' = ιS i j) ∨
      R.IsConstRescaledLevel U (Φ ∘ φ') Y (ιS i j) := by
    obtain ⟨_ | k, hi⟩ := i
    · rcases C.exists_eq j with ⟨c, rfl⟩ | ⟨k, j', rfl⟩ | ⟨k, x, rfl⟩
      · exact .inl ⟨⟨c, c.property, hi⟩, rfl⟩
      · refine .inr (.inl ⟨k, j', ?_⟩)
        rw [hιK_mem k k.property]
        rfl
      · subst hΦ
        exact .inr (.inr ((((C.isConstRescaledLevel_ιP k x).of_comp hφ₁.injective Option.some
          hZ).comp_strictMono hφ').map_isLevelMap (hfull_none hi).toIsLevelMap))
    · refine .inr (.inl ⟨k, j, ?_⟩)
      rw [hιK_not k k.property]
      rfl
  refine ⟨D, ιT, ιK, hιT, hD, hK, fun X ↦ ?_⟩
  rcases hcov X with ⟨i, j, rfl⟩ | h
  · exact hSij i j
  · exact .inr (.inr h)

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **Readings along a subsequence, extended to every step.** Let `SA z` and `SB z` be trees of
`L` at its bubbling points in the two charts, embedded in `T` by `fA z` and `fB z`, and let `D₀`
be readings and centres of the levels of `T` for them (`BubbleLevelTree.ReadingsAndCentres`). Let
`D'` be readings and centres for the same trees read along a strictly increasing `Ψ`, as trees of
`L.compStrictMono hΨ`. Then there are readings and centres `D` for the trees `SA z` and `SB z`
that are those of `D'` at the steps of `Ψ`. -/
private theorem exists_readings_extend {e : M → F} {x : ℕ → Trajectory σ γx γy β}
    {a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ η : ℝ}
    {L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ η x a g}
    {T : BubbleLevelTree 0}
    {SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)}
    {fA : ∀ z, (SA z).ι ↪ T.ι}
    {SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)}
    {fB : ∀ z, (SB z).ι ↪ T.ι}
    (D₀ : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
      (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z))
    {Ψ : ℕ → ℕ} (hΨ : StrictMono Ψ)
    (hA' : ∀ z : (L.compStrictMono hΨ).affine.bubblingZ, z.val ∈ L.affine.bubblingZ)
    (hB' : ∀ z : (L.compStrictMono hΨ).atInfty.bubblingZ, z.val ∈ L.atInfty.bubblingZ)
    (D' : T.ReadingsAndCentres
      (fun z ↦ ((SA ⟨z.val, hA' z⟩).compStrictMono hΨ
        (IsConvergentRoot.comp_strictMono hΨ)).toBubbleTreeLevels)
      (fun z ↦ fA ⟨z.val, hA' z⟩)
      (fun z ↦ ((SB ⟨z.val, hB' z⟩).compStrictMono hΨ
        (IsConvergentRoot.comp_strictMono hΨ)).toBubbleTreeLevels)
      (fun z ↦ fB ⟨z.val, hB' z⟩)) :
    ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
        (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z),
      (∀ c m, D.R c (Ψ m) = D'.R c m) ∧ ∀ c m, D.p c (Ψ m) = D'.p c m := by
  classical
  obtain ⟨Rd₀, p₀, hR₀, hRA₀, hRB₀, hpA₀, hpA₀₀, hpB₀, hpB₀₀⟩ := D₀
  obtain ⟨Rd', p', hR', hRA', hRB', hpA', hpA₀', hpB', hpB₀'⟩ := D'
  let eA (z : L.affine.bubblingZ) : (L.compStrictMono hΨ).affine.bubblingZ :=
    ⟨z.val, (L.affine.compStrictMono_bubblingZ hΨ).symm ▸ z.property⟩
  let eB (z : L.atInfty.bubblingZ) : (L.compStrictMono hΨ).atInfty.bubblingZ :=
    ⟨z.val, (L.atInfty.compStrictMono_bubblingZ hΨ).symm ▸ z.property⟩
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hΨ
  -- The equations of the readings and centres along `Ψ`, for the trees of `L` read along `Ψ`.
  -- These trees are indexed by the bubbling points of the limit along `Ψ`, which are those of `L`
  -- (`eA`, `eB`), and their levels are those of the trees of `L`; a rewrite cannot change the
  -- index, since the types of the levels depend on it, so the steps are given as terms.
  have hRdA (z : L.affine.bubblingZ) (i : (SA z).ι) (m : ℕ) (w : OnePoint ℂ) :
      Rd' (fA z i) m w = (SA z).levelCoord i (Ψ m) (equivRealProdCLM (affineChart w)) :=
    (hRA' (eA z) i m w).trans (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono
      (SA z).toBubbleTreeLevels hΨ (hP z.val) i m _)
  have hRdB (z : L.atInfty.bubblingZ) (i : (SB z).ι) (m : ℕ) (w : OnePoint ℂ) :
      Rd' (fB z i) m w = (SB z).levelCoord i (Ψ m) (equivRealProdCLM (invChart w)) :=
    (hRB' (eB z) i m w).trans (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono
      (SB z).toBubbleTreeLevels hΨ (hP z.val) i m _)
  have hpA'' (z : L.affine.bubblingZ) (j : (SA z).ι) (hj : j ≠ (SA z).root) (m : ℕ) :
      p' (fA z j) m = (SA z).s' j (Ψ m) :=
    (congrFun (hpA' (eA z) j hj) m).trans (congrFun
      (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SA z).toBubbleTreeLevels hΨ (hP z.val) j)
      m)
  have hpB'' (z : L.atInfty.bubblingZ) (j : (SB z).ι) (hj : j ≠ (SB z).root) (m : ℕ) :
      p' (fB z j) m = (SB z).s' j (Ψ m) :=
    (congrFun (hpB' (eB z) j hj) m).trans (congrFun
      (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SB z).toBubbleTreeLevels hΨ (hP z.val) j)
      m)
  have hpA₀'' (z : L.affine.bubblingZ) (m : ℕ) : p' (fA z (SA z).root) m =
      (SA z).s (SA z).root (Ψ m) + (SA z).ε (SA z).root (Ψ m) • (SA z).s' (SA z).root (Ψ m) :=
    hpA₀' (eA z) m
  have hpB₀'' (z : L.atInfty.bubblingZ) (m : ℕ) : p' (fB z (SB z).root) m =
      equivRealProdCLM (equivRealProdCLM.symm ((SB z).s (SB z).root (Ψ m) +
        (SB z).ε (SB z).root (Ψ m) • (SB z).s' (SB z).root (Ψ m)))⁻¹ :=
    hpB₀' (eB z) m
  -- The readings and centres of `L`: those along `Ψ` at the steps of `Ψ`, and those for `L`
  -- itself at the other steps.
  set Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ := fun c ↦ extend Ψ (Rd' c) (Rd₀ c)
  set p : T.ι → ℕ → ℝ × ℝ := fun c ↦ extend Ψ (p' c) (p₀ c)
  have hRdΨ (c : T.ι) (m : ℕ) : Rd c (Ψ m) = Rd' c m := hΨ.injective.extend_apply _ _ m
  have hpΨ (c : T.ι) (m : ℕ) : p c (Ψ m) = p' c m := hΨ.injective.extend_apply _ _ m
  have hR (n : ℕ) (w : OnePoint ℂ) : Rd T.root n w = equivRealProdCLM (affineChart w) :=
    extend_mem Ψ (u := Rd' T.root) (v := Rd₀ T.root)
      (S := fun _ ↦ {f | ∀ w, f w = equivRealProdCLM (affineChart w)})
      hR' hR₀ n w
  have hRA (z : L.affine.bubblingZ) (i : (SA z).ι) (n : ℕ) (w : OnePoint ℂ) :
      Rd (fA z i) n w = (SA z).levelCoord i n (equivRealProdCLM (affineChart w)) :=
    extend_mem Ψ (u := Rd' (fA z i)) (v := Rd₀ (fA z i))
      (S := fun n ↦ {f | ∀ w, f w = (SA z).levelCoord i n (equivRealProdCLM (affineChart w))})
      (hRdA z i) (hRA₀ z i) n w
  have hRB (z : L.atInfty.bubblingZ) (i : (SB z).ι) (n : ℕ) (w : OnePoint ℂ) :
      Rd (fB z i) n w = (SB z).levelCoord i n (equivRealProdCLM (invChart w)) :=
    extend_mem Ψ (u := Rd' (fB z i)) (v := Rd₀ (fB z i))
      (S := fun n ↦ {f | ∀ w, f w = (SB z).levelCoord i n (equivRealProdCLM (invChart w))})
      (hRdB z i) (hRB₀ z i) n w
  have hpA (z : L.affine.bubblingZ) (j : (SA z).ι) (hj : j ≠ (SA z).root) :
      p (fA z j) = (SA z).s' j :=
    funext <| extend_mem Ψ (u := p' (fA z j)) (v := p₀ (fA z j))
      (S := fun n ↦ {w | w = (SA z).s' j n})
      (hpA'' z j hj) (congrFun (hpA₀ z j hj))
  have hpA₀ (z : L.affine.bubblingZ) (ν : ℕ) : p (fA z (SA z).root) ν =
      (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν :=
    extend_mem Ψ (u := p' (fA z (SA z).root)) (v := p₀ (fA z (SA z).root))
      (S := fun n ↦ {w |
        w = (SA z).s (SA z).root n + (SA z).ε (SA z).root n • (SA z).s' (SA z).root n})
      (hpA₀'' z) (hpA₀₀ z) ν
  have hpB (z : L.atInfty.bubblingZ) (j : (SB z).ι) (hj : j ≠ (SB z).root) :
      p (fB z j) = (SB z).s' j :=
    funext <| extend_mem Ψ (u := p' (fB z j)) (v := p₀ (fB z j))
      (S := fun n ↦ {w | w = (SB z).s' j n})
      (hpB'' z j hj) (congrFun (hpB₀ z j hj))
  have hpB₀ (z : L.atInfty.bubblingZ) (ν : ℕ) : p (fB z (SB z).root) ν =
      equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹ :=
    extend_mem Ψ (u := p' (fB z (SB z).root)) (v := p₀ (fB z (SB z).root))
      (S := fun n ↦ {w | w = equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root n + (SB z).ε (SB z).root n • (SB z).s' (SB z).root n))⁻¹})
      (hpB₀'' z) (hpB₀₀ z) ν
  exact ⟨⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀⟩, hRdΨ, hpΨ⟩

omit [I.Boundaryless] in
/-- **The children whose points tend to `∞`.** Let `b k ν` be distinct children of a sphere
component `a ν`, for `k` in a finite type, `g ν` Möbius maps sending `∞` to the node of `a ν`
along its `parentDart`, `g' k ν` parametrizations of the children sending `∞` to their nodes
toward `a ν`, along which the children tend to `v k` at these nodes, `L` a limit of the
components `a ν` read through `g ν` that does not bubble at `∞`, and `y k ν` the point of the
child `b k ν` on `a ν`, read through `g ν`. If, along a strictly increasing `χ`, the points of the
children outside a finite set `s` tend to `∞`, then for these children `v k = L.w₀ ∞`, their
points read in the chart at `∞` tend to `0`, and eventually these readings and `0` are pairwise
distinct. -/
private theorem forall_eq_w₀_infty_and_eventually_injective {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {x : ℕ → Trajectory σ γx γy β}
    {a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}} {κ : Type} [Finite κ]
    {b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}} (hb : ∀ ν, Injective (b · ν))
    (hab : ∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν))
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hginf : ∀ ν, g ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (a ν))).2)
    {g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg' : ∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2)
    {v : κ → M} (hv : ∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
      (𝓝 (v k))) {δ η : ℝ}
    (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ η x a g)
    (hL0 : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {y : κ → ℕ → OnePoint ℂ}
    (hy : ∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {s : Finset κ}
    (hinf : ∀ k ∉ s, Tendsto (fun ν ↦ y k (χ ν)) atTop (𝓝 ∞)) :
    (∀ k ∉ s, v k = L.w₀ ∞) ∧
      (∀ k : {k // k ∉ s},
        Tendsto (fun ν ↦ equivRealProdCLM (invChart (y k (χ ν)))) atTop (𝓝 0)) ∧
      ∀ᶠ ν in atTop, Injective fun i : Option {k // k ∉ s} ↦
        i.elim (0 : ℝ × ℝ) fun k ↦ equivRealProdCLM (invChart (y k (χ ν))) := by
  refine ⟨fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
  · -- The values of the child at its node are those of `a ν` at the point of the child, and
    -- these tend to `L.w₀ ∞`, since `∞` does not bubble.
    have : T2Space M := (he.continuous.isClosedEmbedding he_inj).isEmbedding.t2Space
    have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
    have hlim := (L.compStrictMono hχ).tendsto_sphereMap_of_tendsto_invChart_symm hind
      (y := fun ν ↦ y k (χ ν)) (z := 0) (by rw [invChart_symm_zero]; exact hinf k hk)
      (by simp) (by rwa [map_zero])
    rw [invChart_symm_zero, SphereBubbleTreeLimit.compStrictMono_w₀] at hlim
    refine tendsto_nhds_unique ((hv k).comp hχ.tendsto_atTop) (hlim.congr' ?_)
    filter_upwards [hχ.tendsto_atTop.eventually (hy k)] with ν hν
    simp only [comp_apply]
    rw [hν, hg', (x (χ ν)).sphereMap_flagPoint_parentDart_of_parent_eq_some (hab k (χ ν))]
  · -- The points tend to `0`, the point `∞` read in the chart at `∞`.
    have h := (equivRealProdCLM.continuous.tendsto _).comp
      (tendsto_invChart_of_tendsto_infty (hinf k k.property))
    rwa [map_zero] at h
  · -- A child is attached neither at the point of another child nor at the node of `a ν`
    -- toward its parent, which is `g ν ∞`.
    filter_upwards [eventually_all.2 fun k : {k // k ∉ s} ↦
      ((hinf k k.property).eventually_ne (infty_ne_coe 0)).and
        (hχ.tendsto_atTop.eventually (hy k))] with ν hν
    exact TrajectoryDomain.injective_optionElim_invChart (b := fun k : {k // k ∉ s} ↦ b k (χ ν))
      (fun k k' h ↦ Subtype.ext (hb (χ ν) h)) (fun k ↦ hab k (χ ν)) (hginf _)
      (fun k ↦ (hν k).1) fun k ↦ (hν k).2

end SymplecticGeometry.Floer.Trajectory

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
tree of the limit `L`. Functions `Rd` and `q` on the levels of `T` are readings and centres of
its levels if there are trees `SA z` and `SB z` of `L` at its bubbling points in the affine chart
and in the chart at `∞`, embedded in `T` by `fA z` and `fB z` (`SphereBubbleTreeLimit.IsTreeAt`),
for which `Rd` and `q` are the readings and the centres of some `BubbleLevelTree.ReadingsAndCentres`
of the levels of `T`: `Rd c ν` reads a point of the domain in the affine chart at the root of `T`
and in the coordinates `SmoothTwoForm.BubbleTreeLevels.levelCoord` of `SA z` and `SB z` at their
levels (in the affine chart and in the chart at `∞` respectively), and `p c` is the centre `s'`
of each level `c` of these trees other than their roots, and, at their roots, the point
`s + ε • s'`, read back in the chart at `∞` for `SB z`.

These are the data of the trees of rescaled differences that
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const` builds at the
levels of `T`. -/
def IsLevelReadings (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ) :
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
    ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
      (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z), D.R = Rd ∧ D.p = q

theorem isLevelReadings_def (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ) :
    L.IsLevelReadings T u Rd q ↔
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
      ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
        (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z), D.R = Rd ∧ D.p = q :=
  Iff.rfl

/-- **The merge step at a sphere component, with all its children.** Let `L` be a limit of the
components `v ν`, let the children `k` of `v ν` have points `y k ν` on `v ν`, read through `g ν`,
and trees `S k` with spheres `V k`, let `T`, with spheres `u`, be a tree of `L`, and let `Φ` be a
sequence of indices. These are the data of the first alternative of
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`, along `Φ`:

* a finite set `t` of children, every child outside `t` having points `y k (Φ ν)` that tend to
  `∞`, and a tree `R₀` with spheres `U₀` merging `T` with the trees `S k` for `k ∈ t`, as
  `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` builds it: attached,
  with root sphere `L.w₀`, or with `L.w₀` constant and root sphere taking the value `L.w₀ ∞` at
  `∞`, in which each `S k` for `k ∈ t` is a full subtree with its spheres
  (`BubbleLevelTree.IsFullSubtreeEmbedding`), and whose non-constant spheres correspond one to
  one, with the same maps, to the non-constant spheres `u` and those of the trees `S k` for
  `k ∈ t`;
* with `R₀` indexed by `none` and `S k`, for `k ∉ t`, by `some k`, a set `A` of these indices,
  holding every `some k`, and holding `none` unless `R₀` is a single level whose sphere is `L.w₀`,
  which is constant;
* a tree `R` with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic, whose root
  sphere takes the value `L.w₀ ∞` at `∞`, on which every level with a constant sphere has at least
  two children, whose non-constant spheres correspond one to one, with the same maps, to the
  non-constant spheres `u` and those of all the trees `S k`, and of which every tree of `A` is a
  full subtree with its spheres, through `ιS`;
* either `A` has one element and every level of `R` is a level of its tree; or `A` has at least
  two elements, and there is a tree `P` of rescaled differences (`BubbleLevelTree.IsRescalingTree`),
  along `Φ`, of the points of `A`, read in the chart at `∞` and in the coordinates
  `Complex.equivRealProdCLM` (`0` for `none`, the image of `invChart (y k ν)` for `some k`), such
  that `R` is `P` with the leaf of each index replaced by its tree and the constant sphere
  `L.w₀ ∞` on the other levels of `P` (`BubbleLevelTree.IsReplaceLeavesEmbedding`);
* readings `Rd` and centres `q` of the levels of `T`, given by trees of `L` at its bubbling
  points in the two charts (`SphereBubbleTreeLimit.IsLevelReadings`);
* a set `D` of levels of `T` that go into `R` through `ιT` with their spheres, a level of `T`
  outside `D` being its root and `L.w₀` then being constant, and embeddings `ιK k` through which
  every tree `S k` is a full subtree of `R` with its spheres, such that every level of `R` is
  `ιT c`, `ιK k j`, or the image of a level other than a leaf of a tree `Q` of rescaled
  differences along `Φ`, whose levels other than its leaves go into `R` with their parents and a
  constant sphere (`BubbleLevelTree.IsConstRescaledLevel`), and whose points come from one source:
  either each of them is `0` or one of the points `invChart (y k ν)` in the coordinates
  `Complex.equivRealProdCLM`, as for the tree `P`; or, for one level `c` of `T`, each of them is
  one of the readings `Rd c ν (y k ν)` or one of the centres `q c'` of the children `c'` of
  `c`, as for the trees of rescaled differences of `R₀` at `c`. -/
structure AllChildrenMerge (L : SphereBubbleTreeLimit e δ η x v g) {κ : Type}
    (y : κ → ℕ → OnePoint ℂ) (S : κ → BubbleLevelTree 0) (V : ∀ k, (S k).ι → OnePoint ℂ → M)
    (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M) (Φ : ℕ → ℕ) where
  /-- A finite set of children such that the points `y k (Φ ν)` of every child outside it tend
  to `∞`; the trees `S k` for `k ∈ t` are merged into `R₀`. -/
  t : Finset κ
  /-- A tree merging `T` with the trees `S k` for `k ∈ t`, such as
  `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` gives. -/
  R₀ : BubbleLevelTree 0
  /-- The spheres of the tree `R₀`. -/
  U₀ : R₀.ι → OnePoint ℂ → M
  tendsto_infty : ∀ k ∉ t, Tendsto (fun ν ↦ y k (Φ ν)) atTop (𝓝 ∞)
  root_U₀ : U₀ R₀.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U₀ R₀.root ∞ = L.w₀ ∞
  isAttached_U₀ : R₀.IsAttached U₀
  /-- The embeddings of the trees `S k`, for `k ∈ t`, into `R₀`. -/
  ι₀ : ∀ k : {k // k ∈ t}, (S k).ι ↪ R₀.ι
  isFullSubtreeEmbedding_ι₀ : ∀ k : {k // k ∈ t}, R₀.IsFullSubtreeEmbedding U₀ (S k) (V k) (ι₀ k)
  hasSameSpheres_U₀ : HasSameSpheres U₀ (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ t} ↦ V k))
  /-- The joined trees: `none` for `R₀`, `some k` for `S k` with `k ∉ t`. -/
  A : Set (Option {k // k ∉ t})
  some_mem_A : ∀ k, Option.some k ∈ A
  of_none_notMem_A :
    none ∉ A → (∀ c, c = R₀.root) ∧ U₀ R₀.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z'
  /-- The merged tree. -/
  R : BubbleLevelTree 0
  /-- The spheres of the merged tree. -/
  U : R.ι → OnePoint ℂ → M
  /-- The embeddings of the joined trees into the merged tree. -/
  ιS : ∀ i : A, (i.val.elim R₀ fun k ↦ S k).ι ↪ R.ι
  isStablePseudoholomorphic : R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞)
  hasSameSpheres : HasSameSpheres U (Sum.elim u (Sigma.uncurry V))
  isFullSubtreeEmbedding_ιS : ∀ i : A, R.IsFullSubtreeEmbedding U (i.val.elim R₀ fun k ↦ S k)
    (optionSpheres R₀ (fun k : {k // k ∉ t} ↦ S k) U₀ (fun k ↦ V k) i.val) (ιS i)
  join : (Subsingleton A ∧ ∃ i, ∀ X, ∃ j, X = ιS i j) ∨
    Nontrivial A ∧ ∃ (P : BubbleLevelTree 0) (eP : A ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
      (ε : P.ι → ℕ → ℝ),
      P.IsRescalingTree (fun i ν ↦ i.val.elim 0 fun k ↦
        equivRealProdCLM (invChart (y k ν))) 0 Φ eP c ε ∧
      ∃ ιP, R.IsReplaceLeavesEmbedding U P eP (L.w₀ ∞)
        (fun i ↦ optionSpheres R₀ (fun k : {k // k ∉ t} ↦ S k) U₀ (fun k ↦ V k) i.val) ιS ιP
  /-- The readings of the levels of `T`. -/
  Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ
  /-- The centres of the levels of `T`. -/
  q : T.ι → ℕ → ℝ × ℝ
  isLevelReadings : L.IsLevelReadings T u Rd q
  /-- The levels of `T` that go into the merged tree. -/
  D : Set T.ι
  /-- The embedding of the levels of `D` into the merged tree. -/
  ιT : D ↪ R.ι
  /-- The embeddings of the trees of all the children into the merged tree. -/
  ιK : ∀ k, (S k).ι ↪ R.ι
  U_ιT : ∀ c, U (ιT c) = u c
  of_notMem_D : ∀ c ∉ D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z'
  isFullSubtreeEmbedding_ιK : ∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)
  levels : ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨
    R.IsConstRescaledLevel U Φ (fun (src : Option T.ι) z ↦ src.elim
      (z = (fun _ ↦ 0) ∨ ∃ k, z = fun ν ↦ equivRealProdCLM (invChart (y k ν)))
      fun c ↦ (∃ k, z = fun ν ↦ Rd c ν (y k ν)) ∨
        ∃ c', T.parent c' = Option.some c ∧ z = q c') X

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

/-- **A sphere component's limit, merged with the trees of all its children.** There is a
positive function `δ₀` on the simplex with the following property. Let `x ν` be trajectories,
`a ν` a sphere component with distinct children `b k ν`, for `k` in a finite type, `g ν` Möbius
maps sending `∞` to the node of `a ν` along its `parentDart`, toward its parent or its attached
cylinder, `g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along
which the children tend to `v k` at these nodes, and `L` a limit of the reparametrized components
`a ν`, for `η < δ₀ L.b₀`, that does not bubble at `∞`. Let `y k ν` be the point of the child
`b k ν` on `a ν`, read through `g ν`, and let each child `k` come with a tree `S k` of attached
spheres `V k` whose root sphere takes the value `v k` at `∞`, on which every level with a
constant sphere has at least two children, and whose spheres are smooth and
`σ.J L.b₀`-holomorphic. Let `T`, with spheres `u`, be a tree of `L` with its trees at the bubbling
points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), and let `Ψ` be a strictly increasing
sequence of indices.

Then, along a subsequence `Ψ ∘ φ` of `Ψ`, one of the following holds:

* the data `SphereBubbleTreeLimit.AllChildrenMerge` of the merge step along `Ψ ∘ φ`: the tree `R₀`
  merging `T` with the trees of the children whose points do not tend to `∞`, the set `A` of
  the trees that are joined, and a tree `R` of attached, smooth and `σ.J L.b₀`-holomorphic
  spheres `U`, whose root sphere takes the value `L.w₀ ∞` at `∞`, on which
  every level with a constant sphere has at least two children, whose non-constant spheres
  correspond one to one, with the same maps, to the non-constant spheres `u` and those of all the
  trees `S k`, with an account of where each level of `R` comes from. So, for every function `f`
  on maps `OnePoint ℂ → M`, with values in an additive commutative monoid, that vanishes on
  constant maps, the sum of `f` over the spheres `U` is its sum over the spheres `u` plus its sum
  over the spheres of all the trees `S k`;
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

All of this is about the given sequences: the readings and centres `Rd`, `q` of these data are
given by trees of `L` itself at its bubbling points, and only the subsequence `Ψ ∘ φ` of `Ψ`
along which the trees of rescaled differences are taken is new. So a merge step for one component
can refine the subsequence chosen for another (`Ψ = id` gives a subsequence of the whole sequence).

For the energy, `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the
spheres `u` into `L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points
of both charts of `L`.

Unlike `exists_pos_forall_exists_strictMono_bubbleLevelTree_children`, this does not say that the
root sphere of `R` is `L.w₀`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Fintype κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
      (∀ ν, g ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (a ν))).2) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStablePseudoholomorphic (σ.J L.b₀) (V k) (v k)) →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∀ ⦃Ψ : ℕ → ℕ⦄, StrictMono Ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (Nonempty (L.AllChildrenMerge y S V T u (Ψ ∘ φ)) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg hginf g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT Ψ hΨ ↦ ?_⟩
  -- Trees of `L` at its bubbling points, the same for the two merges below.
  choose SA fA hTA using fun z : L.affine.bubblingZ ↦ hT.exists_affine z.val z.property
  choose SB fB hTB using fun z : L.atInfty.bubblingZ ↦ hT.exists_atInfty z.val z.property
  -- Readings and centres of the levels of `T` for `L` itself, at every step.
  obtain ⟨Rd₀, -⟩ := T.exists_readingsAndCentres (zA := Subtype.val) (zB := Subtype.val)
    (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ (SB z).toBubbleTreeLevels)
    (L.injective_sumElim_sigma hL0 (SA := fun z ↦ (SA z).toBubbleLevelTree)
      (SB := fun z ↦ (SB z).toBubbleLevelTree) (fun z ↦ (fA z).injective)
      (fun z ↦ (fB z).injective) (fun z ↦ (hTA z).isFullSubtreeEmbedding.parent_eq)
      (fun z ↦ (hTB z).isFullSubtreeEmbedding.parent_eq) (fun z ↦ (hTA z).parent_root)
      (fun z ↦ (hTB z).parent_root) (fun z ↦ (hTA z).w_root) fun z ↦ (hTB z).w_root)
    (T.root_notMem_range_sumElim_sigma (S := fun z ↦ (SA z).toBubbleLevelTree)
      (S' := fun z ↦ (SB z).toBubbleLevelTree)
      (fun z ↦ (hTA z).isFullSubtreeEmbedding.parent_eq)
      (fun z ↦ (hTB z).isFullSubtreeEmbedding.parent_eq) (fun z ↦ ⟨_, (hTA z).parent_root⟩)
      fun z ↦ ⟨_, (hTB z).parent_root⟩)
    (fun z ↦ (hTA z).w_root) (fun z ↦ (hTA z).isFullSubtreeEmbedding.w_eq)
    fun z ↦ (hTB z).isFullSubtreeEmbedding.w_eq
  -- The limit along `Ψ` has the same bubbling points, and its trees are those of `L` read along
  -- `Ψ`.
  have hA' (z : (L.compStrictMono hΨ).affine.bubblingZ) : z.val ∈ L.affine.bubblingZ :=
    L.affine.compStrictMono_bubblingZ hΨ ▸ z.property
  have hB' (z : (L.compStrictMono hΨ).atInfty.bubblingZ) : z.val ∈ L.atInfty.bubblingZ :=
    L.atInfty.compStrictMono_bubblingZ hΨ ▸ z.property
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hΨ
  -- The merge of `T` and the trees of the children for the sequences read along `Ψ`, with the
  -- trees of `L` read along `Ψ`. The types of these trees depend on the limit along `Ψ`, whose
  -- data are those of `L` by definition (`SphereBubbleTreeLimit.compStrictMono`), so they are
  -- given as they are.
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, ι, hι, hsame, Rd', φ₁, ψ₁, hφ₁, -,
    hφeq, C, hCD⟩ :=
    H (x := fun ν ↦ x (Ψ ν)) (a := fun ν ↦ a (Ψ ν)) (b := fun k ν ↦ b k (Ψ ν))
      (fun ν ↦ hb (Ψ ν)) (fun k ν ↦ hab k (Ψ ν)) (g := fun ν ↦ g (Ψ ν)) (fun ν ↦ hg (Ψ ν))
      (g' := fun k ν ↦ g' k (Ψ ν)) (fun k ν ↦ hg' k (Ψ ν))
      (fun k ↦ (hv k).comp hΨ.tendsto_atTop) (L.compStrictMono hΨ)
      (by rwa [SphereBubbleTreeLimit.compStrictMono_b₀])
      (by rwa [SphereBubbleTreeLimit.compStrictMono_atInfty,
        ChartBubbleTreeLimit.compStrictMono_Z])
      (y := fun k ν ↦ y k (Ψ ν)) (fun k ↦ hΨ.tendsto_atTop.eventually (hy k))
      (by rwa [SphereBubbleTreeLimit.compStrictMono_b₀]) (hT.compStrictMono hΨ)
      (SA := fun z ↦ (SA ⟨z.val, hA' z⟩).compStrictMono hΨ (hP z.val))
      (fA := fun z ↦ fA ⟨z.val, hA' z⟩) (fun z ↦ (hTA ⟨z.val, hA' z⟩).compStrictMono hΨ)
      (SB := fun z ↦ (SB ⟨z.val, hB' z⟩).compStrictMono hΨ (hP z.val))
      (fB := fun z ↦ fB ⟨z.val, hB' z⟩) (fun z ↦ (hTB ⟨z.val, hB' z⟩).compStrictMono hΨ)
  simp only [SphereBubbleTreeLimit.compStrictMono_w₀, SphereBubbleTreeLimit.compStrictMono_b₀]
    at hroot hUJ hstab hCD
  -- The readings and centres of `L`: those along `Ψ` at the steps of `Ψ`, and those for `L`
  -- itself at the other steps.
  obtain ⟨Rd, hRdΨ, hpΨ⟩ := exists_readings_extend σ Rd₀ hΨ hA' hB' Rd'
  -- The root sphere of the merged tree takes the value `L.w₀ ∞` at `∞`.
  have hUinf : U R.root ∞ = L.w₀ ∞ := hroot.elim (fun h ↦ by rw [h]) And.right
  -- The root spheres of the trees of the children whose points tend to `∞` take that value too,
  -- and the points of these children, read in the chart at `∞`, tend to `0` and are eventually
  -- distinct from each other and from `0`.
  obtain ⟨hvinf, hw0, hz⟩ := forall_eq_w₀_infty_and_eventually_injective σ he he_inj hb hab hginf
    hg' hv L hL0 hy (hΨ.comp hφ) hinf
  set w : {k // k ∉ s} → ℕ → ℝ × ℝ := fun k ν ↦ equivRealProdCLM (invChart (y k ν))
  -- The spheres of `u` and of all the trees `S k` are those of `u` and of the trees with `k ∈ s`,
  -- followed by those of the trees with `k ∉ s`.
  have hsplit : HasSameSpheres
      (Sum.elim (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k))
        (Sigma.uncurry fun k : {k // k ∉ s} ↦ V k)) (Sum.elim u (Sigma.uncurry V)) :=
    (hasSameSpheres_sumElim_assoc _ _ _).trans
      (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_subtype V (· ∈ s)))
  -- The merged tree and the trees of the children outside `s`, with `none` for the merged tree.
  let S' : Option {k // k ∉ s} → BubbleLevelTree 0 := fun i ↦ i.elim R fun k ↦ S k
  let V' : ∀ i, (S' i).ι → OnePoint ℂ → M :=
    optionSpheres R (fun k : {k // k ∉ s} ↦ S k) U fun k ↦ V k
  have hV'none : V' none = U := optionSpheres_none ..
  have hV'some (k : {k // k ∉ s}) : V' (Option.some k) = V k := optionSpheres_some ..
  -- The trees that are joined: the merged tree is left out when it is not stable, and then it is
  -- a single constant level.
  set A : Set (Option {k // k ∉ s}) := {i | i ≠ none ∨
    ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}}
  have hsomeA (k : {k // k ∉ s}) : Option.some k ∈ A := .inl (Option.some_ne_none k)
  have hnoneA (h : none ∉ A) : (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z' :=
    hstab.resolve_left fun hex ↦ h (.inr hex)
  -- The trees left out have only constant spheres.
  have hconst (i : Option {k // k ∉ s}) (hi : i ∉ A) : ∀ X, ∃ m, V' i X = fun _ ↦ m := by
    obtain rfl : i = none := by simpa [A] using (not_or.1 hi).1
    obtain ⟨hone, hW, hc⟩ := hnoneA hi
    exact fun X ↦ ⟨L.w₀ ∞, by rw [hV'none, hone X, hW]; exact funext fun z ↦ hc z ∞⟩
  -- The spheres of the trees of `A` are those of `u` and of all the trees `S k`.
  have hsameA : HasSameSpheres (Sigma.uncurry fun i : A ↦ V' i) (Sum.elim u (Sigma.uncurry V)) := by
    have hV's : (fun k : {k // k ∉ s} ↦ V' (Option.some k)) = fun k : {k // k ∉ s} ↦ V k :=
      funext hV'some
    have h := hasSameSpheres_sumElim_sigma_option V'
    rw [hV'none, hV's] at h
    exact (hasSameSpheres_sigma_subtype_of_forall_const V' hconst).trans <|
      h.symm.trans <| (hsame.sumElim .rfl).trans hsplit
  by_cases hA : Nonempty A
  · -- Join the trees of `A`, through the tree of rescaled differences of their points in the
    -- chart at `∞`, with `0` for the merged tree.
    obtain ⟨φ', hφ', R', U', ιS, hR', hsame', hlev, hfull, halt⟩ :=
      exists_isStableAttached_isFullSubtreeEmbedding (s := A)
        (z := fun i ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k (Ψ (φ ν)))
        (hz.mono fun _ h ↦ h.comp Subtype.val_injective) (q := 0)
        (fun i ↦ by
          obtain ⟨_ | k, -⟩ := i
          exacts [tendsto_const_nhds, hw0 k])
        0 (S := fun i ↦ S' i.val) (V := fun i ↦ V' i.val) (m := L.w₀ ∞) fun i ↦ by
          obtain ⟨_ | k, hi⟩ := i
          · rw [hV'none]
            exact ⟨hUA, hUinf, ⟨hi.resolve_left fun h ↦ h rfl⟩⟩
          · rw [hV'some]
            exact ⟨(hV k).isAttached, (hV k).apply_root_infty.trans (hvinf k k.property),
            (hV k).isStable⟩
    -- Every sphere of the join is a sphere of a joined tree or constant, so it is smooth and
    -- pseudoholomorphic.
    have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure (σ.J L.b₀) (U' X) := by
      rcases hlev X with ⟨⟨_ | k, _⟩, j, h⟩ | h
      · rw [h, hV'none]; exact ⟨hUs j, hUJ j⟩
      · rw [h, hV'some]; exact ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
      · rw [h]; exact ⟨contMDiff_const, isPseudoholomorphic_const _ _ _⟩
    -- The points of the trees of rescaled differences, from one source each: the tree of the
    -- join (`none`), or the trees of `C` at a level `c` of `T`.
    let Y : Option T.ι → (ℕ → ℝ × ℝ) → Prop := fun src z ↦ src.elim
      (z = (fun _ ↦ 0) ∨ ∃ k, z = fun ν ↦ equivRealProdCLM (invChart (y k ν)))
      fun c ↦ (∃ k, z = fun ν ↦ Rd.R c ν (y k ν)) ∨ ∃ c', T.parent c' = Option.some c ∧ z = Rd.p c'
    obtain ⟨D, ιT, ιK, hιT, hD, hK, hcov⟩ := exists_levels_of_join hT.two_le_natCard
      (fun k ↦ (hV k).isStable) hι (hΨ.comp hφ₁) (Φ := Ψ ∘ φ) (by rw [hφeq]; rfl) C
      (fun c hc ↦ (hCD c hc).1) (Y := Y)
      (fun c z hz ↦ hz.elim
        (fun ⟨j, _, h⟩ ↦ ⟨fun m ↦ Rd.R c m (y j m),
          h.trans (funext fun ν ↦ (congrFun (hRdΨ c (φ₁ ν)) _).symm), Or.inl ⟨j, rfl⟩⟩)
        fun ⟨c', hc', h⟩ ↦ ⟨Rd.p c', h.trans (funext fun ν ↦ (hpΨ c' (φ₁ ν)).symm),
          Or.inr ⟨c', hc', rfl⟩⟩)
      hsomeA (fun h ↦ ⟨(hnoneA h).1, (hnoneA h).2.1 ▸ (hnoneA h).2.2⟩) hfull hφ' fun X ↦ by
        rcases halt with ⟨-, i, hi⟩ | ⟨-, P, eP, c, ε, hP, ιP, hRP⟩
        · obtain ⟨j, rfl⟩ := hi X
          exact .inl ⟨i, j, rfl⟩
        · rcases hRP.exists_eq X with ⟨i, j, rfl⟩ | ⟨x, rfl⟩
          · exact .inl ⟨i, j, rfl⟩
          · refine .inr (hRP.toIsConstLevelsMap.isConstRescaledLevel (IsRescalingTree.of_comp
              (z := fun (i : A) ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k ν) (hΨ.comp hφ).injective
              hP)
              (s := none) (fun i ↦ ?_) x)
            obtain ⟨_ | k, -⟩ := i
            exacts [Or.inl rfl, Or.inr ⟨k.val, rfl⟩]
    refine ⟨φ ∘ φ', hφ.comp hφ', .inl ⟨{
      t := s
      R₀ := R
      U₀ := U
      tendsto_infty := fun k hk ↦ (hinf k hk).comp hφ'.tendsto_atTop
      root_U₀ := hroot
      isAttached_U₀ := hUA
      ι₀ := ι
      isFullSubtreeEmbedding_ι₀ := hι
      hasSameSpheres_U₀ := hsame
      A := A
      some_mem_A := hsomeA
      of_none_notMem_A := hnoneA
      R := R'
      U := U'
      ιS := ιS
      isStablePseudoholomorphic := isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩
      hasSameSpheres := hsame'.trans hsameA
      isFullSubtreeEmbedding_ιS := hfull
      join := ?_
      Rd := Rd.R
      q := Rd.p
      isLevelReadings := (SphereBubbleTreeLimit.isLevelReadings_def ..).2
        ⟨SA, fA, hTA, SB, fB, hTB, Rd, rfl, rfl⟩
      D := D
      ιT := ιT
      ιK := ιK
      U_ιT := hιT
      of_notMem_D := fun c hc ↦
        ⟨(hD c hc).1, (hD c hc).2.elim (fun h ↦ (hCD c h).2) fun h ↦ (hnoneA h).2.2⟩
      isFullSubtreeEmbedding_ιK := hK
      levels := hcov }⟩⟩
    rcases halt with h | ⟨hA2, P, eP, c, ε, hP, ιP, hRP⟩
    · exact .inl h
    · exact .inr ⟨hA2, P, eP, _, _, IsRescalingTree.of_comp (φ₀ := Ψ ∘ φ)
        (z := fun (i : A) ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k ν) (hΨ.comp hφ).injective hP, ιP,
        hRP⟩
  · -- No tree is left, so every sphere is constant.
    have h0 : HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M)
        (Sum.elim u (Sigma.uncurry V)) :=
      (hasSameSpheres_of_forall_const isEmptyElim fun x ↦ (hA ⟨x.1⟩).elim).trans hsameA
    exact ⟨φ, hφ, .inr h0⟩

/-- **The merge step, with the embeddings of the trees and the sources of the levels.** There is
a positive function `δ₀` on the simplex with the following property. Let `x ν`, `a ν`, `b k ν`,
`g ν`, `g' k ν`, `v k`, `L`, `y k ν`, the trees `S k` with spheres `V k`, the tree `T` of `L` with
spheres `u`, and the strictly increasing `Ψ` be as in
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`. Then there is a
strictly increasing `φ` such that one of the following holds:

* there are a tree `R` with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic,
  whose root sphere takes the value `L.w₀ ∞` at `∞`, and on which every level with a constant
  sphere has at least two children, whose non-constant spheres correspond one to one, with the
  same maps, to the non-constant spheres `u` and those of all the trees `S k`; a set `D` of levels
  of `T` whose levels go into `R` through `ιT` with their spheres, a level of `T` outside `D`
  being its root and `L.w₀` then being constant; embeddings `ιK k` through which every tree `S k`
  is a full subtree of `R` with its spheres; and readings `Rd` and centres `q` of the levels of `T`
  (`SphereBubbleTreeLimit.IsLevelReadings`), such that every level of `R` is `ιT c` for a level
  `c` of `T`, or `ιK k j` for a level `j` of `S k`, or a constant level of a tree of rescaled
  differences along `Ψ ∘ φ` (`BubbleLevelTree.IsConstRescaledLevel`) whose points are either each
  `0` or a point `invChart (y k ν)`, in the coordinates `Complex.equivRealProdCLM`, or, for one
  level `c` of `T`, each a reading `Rd c ν (y k ν)` or the centre `q c'` of a child `c'` of `c`;
* every sphere `u c` and every sphere of every tree `S k` is constant.

This keeps only these parts of the merge step, so that its callers need not take its whole
conclusion apart. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_embedding_or_forall_const
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Fintype κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
      (∀ ν, g ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (a ν))).2) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStablePseudoholomorphic (σ.J L.b₀) (V k) (v k)) →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∀ ⦃Ψ : ℕ → ℕ⦄, StrictMono Ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M) (D : Set T.ι) (ιT : D ↪ R.ι)
            (ιK : ∀ k, (S k).ι ↪ R.ι) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ),
          R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
          (∀ c, U (ιT c) = u c) ∧ (∀ c ∉ D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)) ∧
          L.IsLevelReadings T u Rd q ∧
          ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨
            R.IsConstRescaledLevel U (Ψ ∘ φ) (fun (src : Option T.ι) z ↦ src.elim
              (z = (fun _ ↦ 0) ∨ ∃ k, z = fun ν ↦ equivRealProdCLM (invChart (y k ν)))
              fun c ↦ (∃ k, z = fun ν ↦ Rd c ν (y k ν)) ∨
                ∃ c', T.parent c' = Option.some c ∧ z = q c') X) ∨
        HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg hginf g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT Ψ hΨ ↦ ?_⟩
  obtain ⟨φ, hφ, hm | h⟩ := H hb hab hg hginf hg' hv L hη hL0 hy hV hT hΨ
  · obtain ⟨m⟩ := hm
    exact ⟨φ, hφ, .inl ⟨m.R, m.U, m.D, m.ιT, m.ιK, m.Rd, m.q, m.isStablePseudoholomorphic,
      m.hasSameSpheres, m.U_ιT, m.of_notMem_D, m.isFullSubtreeEmbedding_ιK, m.isLevelReadings,
      m.levels⟩⟩
  · exact ⟨φ, hφ, .inr h⟩

end SymplecticGeometry.Floer.Trajectory

end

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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RescalingTreeJoin
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint

/-!
# One sphere component's limit, merged with the trees of all its children

`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` (`Merge.lean`) merges
the limit `L` of a sphere component `a ν` with the trees `S k` of those of its children whose
points on `a ν` do not tend to `∞`, and its tree may be a single constant level that is not
stable. This file gives a merge step that leaves out no child and always has a stable tree, so
that it can be applied again at the parent of `a ν`.

The point of a child `k` that tends to `∞` gives `v k = L.w₀ ∞`: the values of the child at its
node toward `a ν` are those of `a ν` at the point of the child, and these tend to `L.w₀ ∞` since
`∞` does not bubble (`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`, as in
`SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_some`). So the tree of `Merge.lean` and the trees
`S k` of these children all have root spheres with the value `L.w₀ ∞` at `∞`.

These trees are joined where they meet in the limit. Read in the chart at `∞` of `a ν`
(`OnePoint.invChart`), the points `y k ν` of these children tend to `0`, which stands for the
point `∞` and so for the tree of `Merge.lean`. The points are eventually pairwise distinct and
distinct from `0`: distinct children are attached at distinct points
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

The tree of `Merge.lean` is left out when it is a single constant level: then the spheres of the
tree of `L` and of the trees of the children whose points do not tend to `∞` are all constant,
and only the points of the children are joined. If nothing is then left, every sphere of a tree
of `L` and of the trees of the children is constant. This is stated as an identification of their
non-constant spheres with those of the empty family (`SphereSum.lean`).

In both cases the theorem identifies the non-constant spheres with their maps
(`SymplecticGeometry.Floer.HasSameSpheres`): those of the joined tree are those of the tree of
`L` and of the trees of all the children. This is the identification of `Merge.lean` together
with that of the join, regrouped by `SphereSum.lean`. It gives the sums of functions that vanish
on constant maps (`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sumElim_sigma`). The
energy is one (`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is
`L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`).

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`: along a
  subsequence that depends on a given tree of spheres of `L`, either a stable tree of smooth,
  pseudoholomorphic, attached spheres whose root sphere takes the value `L.w₀ ∞` at `∞` and whose
  non-constant spheres are those of the tree of `L` and of the trees of all the children, in which
  the tree of `Merge.lean`, unless it is a single constant level, and the trees of the children
  whose points tend to `∞` are full subtrees, and which, when there are several of these, is the
  tree of rescaled differences of their points in the chart at `∞` with its leaves replaced by
  them; or every sphere of these trees is constant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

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
points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`).

Then, along a subsequence `φ`, one of the following holds:

* there are a finite set `t` of children, every child outside `t` having points `y k (φ ν)` that
  tend to `∞`, and the tree `R₀` with spheres `U₀` of `Merge.lean`: attached, with root sphere
  `L.w₀`, or with `L.w₀` constant and root sphere taking the value `L.w₀ ∞` at `∞`, in which each
  `S k` for `k ∈ t` is a full subtree with its spheres (`BubbleLevelTree.IsFullSubtreeEmbedding`),
  and whose non-constant spheres correspond one to one, with the same maps, to the non-constant
  spheres `u` and those of the trees `S k` for `k ∈ t`. Index `R₀` by `none` and `S k`, for
  `k ∉ t`, by `some k`. There are a set `A` of these indices, holding every `some k`, and holding
  `none` unless `R₀` is a single level whose sphere is `L.w₀`, which is constant, and a tree `R`
  with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic, whose root sphere takes
  the value `L.w₀ ∞` at `∞`, on which every level with a constant sphere has at least two children,
  such that:
  * the non-constant spheres of `R` correspond one to one, with the same maps, to the non-constant
    spheres `u` and those of all the trees `S k`, and so, for every function `f` on maps
    `OnePoint ℂ → M`, with values in an additive commutative monoid, that vanishes on constant
    maps, the sum of `f` over the spheres `U` is its sum over the spheres `u` plus its sum over
    the spheres of all the trees `S k`;
  * every tree of `A` is a full subtree of `R` with its spheres, through `ιS`;
  * either `A` has one element and every level of `R` is a level of its tree; or `A` has at least
    two elements, and there is a tree `P` of rescaled differences
    (`BubbleLevelTree.IsRescalingTree`), along `φ`, of the points of `A`, read in the chart at `∞`
    and in the coordinates `Complex.equivRealProdCLM` (`0` for `none`, the image of
    `invChart (y k ν)` for `some k`), such that `R` is `P` with the leaf of each index replaced by
    its tree and the constant sphere `L.w₀ ∞` on the other levels of `P`
    (`BubbleLevelTree.IsReplaceLeavesEmbedding`);
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ (t : Finset κ) (R₀ : BubbleLevelTree 0) (U₀ : R₀.ι → OnePoint ℂ → M),
          (∀ k ∉ t, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
          (U₀ R₀.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U₀ R₀.root ∞ = L.w₀ ∞) ∧
          R₀.IsAttached U₀ ∧
          (∃ ι₀ : ∀ k : {k // k ∈ t}, (S k).ι ↪ R₀.ι,
            ∀ k : {k // k ∈ t}, R₀.IsFullSubtreeEmbedding U₀ (S k) (V k) (ι₀ k)) ∧
          HasSameSpheres U₀ (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ t} ↦ V k)) ∧
          ∃ A : Set (Option {k // k ∉ t}), (∀ k, Option.some k ∈ A) ∧
          (none ∉ A → (∀ c, c = R₀.root) ∧ U₀ R₀.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M)
            (ιS : ∀ i : A, (i.val.elim R₀ fun k ↦ S k).ι ↪ R.ι),
            R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞) ∧
            HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
            (∀ i : A, R.IsFullSubtreeEmbedding U (i.val.elim R₀ fun k ↦ S k)
              (@Option.rec {k // k ∉ t} (fun i ↦ (i.elim R₀ fun k ↦ S k).ι → OnePoint ℂ → M) U₀
                (fun k ↦ V k) i.val) (ιS i)) ∧
            ((Subsingleton A ∧ ∃ i, ∀ X, ∃ j, X = ιS i j) ∨
              Nontrivial A ∧ ∃ (P : BubbleLevelTree 0) (eP : A ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
                (ε : P.ι → ℕ → ℝ),
                P.IsRescalingTree (fun i ν ↦ i.val.elim 0 fun k ↦
                  equivRealProdCLM (invChart (y k ν))) 0 φ eP c ε ∧
                ∃ ιP, R.IsReplaceLeavesEmbedding U P eP (L.w₀ ∞)
                  (fun i ↦ @Option.rec {k // k ∉ t}
                    (fun i ↦ (i.elim R₀ fun k ↦ S k).ι → OnePoint ℂ → M)
                    U₀ (fun k ↦ V k) i.val) ιS ιP)) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg hginf g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT ↦ ?_⟩
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, ⟨ι, hι⟩, hsame⟩ :=
    H hb hab hg hg' hv L hη hL0 hy hV hT
  -- The root sphere of the merged tree takes the value `L.w₀ ∞` at `∞`.
  have hUinf : U R.root ∞ = L.w₀ ∞ := by
    rcases hroot with h | h
    · rw [h]
    · exact h.2
  -- The root sphere of the tree of a child whose point tends to `∞` takes that value too.
  have hvinf (k : κ) (hk : k ∉ s) : V k (S k).root ∞ = L.w₀ ∞ := by
    have : T2Space M := (he.continuous.isClosedEmbedding he_inj).isEmbedding.t2Space
    have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
    have hlim := (L.compStrictMono hφ).tendsto_sphereMap_of_tendsto_invChart_symm hind
      (y := fun ν ↦ y k (φ ν)) (z := 0) (by rw [invChart_symm_zero]; exact hinf k hk)
      (by simp) (by rwa [map_zero])
    rw [invChart_symm_zero, SphereBubbleTreeLimit.compStrictMono_w₀] at hlim
    rw [(hV k).apply_root_infty]
    refine tendsto_nhds_unique ((hv k).comp hφ.tendsto_atTop) (hlim.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hy k)] with ν hν
    simp only [comp_apply]
    rw [hν, hg', (x (φ ν)).sphereMap_flagPoint_parentDart_of_parent_eq_some (hab k (φ ν))]
  -- The points of the children outside `s`, read in the chart at `∞`.
  set w : {k // k ∉ s} → ℕ → ℝ × ℝ := fun k ν ↦ equivRealProdCLM (invChart (y k ν))
  -- They tend to `0`, the point `∞` read in that chart.
  have hw0 (k : {k // k ∉ s}) : Tendsto (fun ν ↦ w k (φ ν)) atTop (𝓝 0) := by
    have h := (equivRealProdCLM.continuous.tendsto _).comp
      ((invChart.continuousAt (by simp : (∞ : OnePoint ℂ) ∈ invChart.source)).tendsto.comp
        (hinf k k.property))
    rwa [invChart_infty, map_zero] at h
  -- Eventually they and `0` are pairwise distinct: a child is attached neither at the point of
  -- another child nor at the node of `a ν` toward its parent, which is `g ν ∞`.
  have hz : ∀ᶠ ν in atTop,
      Injective fun i : Option {k // k ∉ s} ↦ i.elim (0 : ℝ × ℝ) fun k ↦ w k (φ ν) := by
    have hev : ∀ᶠ ν in atTop, ∀ k : {k // k ∉ s}, y k (φ ν) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        g (φ ν) (y k (φ ν)) = (x (φ ν)).domain.flagPointToward (a (φ ν)) (b k (φ ν)) :=
      eventually_all.2 fun k ↦ ((hinf k k.property).eventually_ne (infty_ne_coe 0)).and
        (hφ.tendsto_atTop.eventually (hy k))
    filter_upwards [hev] with ν hν
    have hinj : Injective fun k ↦ w k (φ ν) := fun k k' h ↦
      TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward
        (b := fun k : {k // k ∉ s} ↦ b k (φ ν)) (fun k k' h ↦ Subtype.ext (hb (φ ν) h))
        (fun k ↦ hab k (φ ν))
        (g := g (φ ν)) (y := fun k : {k // k ∉ s} ↦ y k (φ ν)) (fun k ↦ (hν k).2) (hν k).1
        (hν k').1 h
    have hne (k : {k // k ∉ s}) : w k (φ ν) ≠ 0 := fun h0 ↦ by
      have hne : y k (φ ν) ≠ ∞ := fun h ↦
        TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward (hab k (φ ν))
          (by rw [← hginf, ← h]; exact (hν k).2)
      exact invChart_ne_zero hne (hν k).1 ((map_eq_zero_iff _ equivRealProdCLM.injective).1 h0)
    exact Option.injective_iff.2 ⟨hinj, by rintro ⟨k, hk⟩; exact hne k hk⟩
  -- The constant maps are smooth and pseudoholomorphic, so these properties pass to a tree each of
  -- whose spheres is constant or a sphere of a family of trees with smooth, pseudoholomorphic
  -- spheres.
  have hregC (m : M) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun _ : OnePoint ℂ ↦ m) ∧
      IsPseudoholomorphic OnePoint.almostComplexStructure
        (σ.J L.b₀) (fun _ : OnePoint ℂ ↦ m) :=
    ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩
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
    fun i ↦ @Option.rec _ (fun i ↦ (S' i).ι → OnePoint ℂ → M) U (fun k ↦ V k) i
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
    exact fun X ↦ ⟨L.w₀ ∞, by simp only [V']; rw [hone X, hW]; exact funext fun z ↦ hc z ∞⟩
  -- The spheres of the trees of `A` are those of `u` and of all the trees `S k`.
  have hsameA : HasSameSpheres (Sigma.uncurry fun i : A ↦ V' i) (Sum.elim u (Sigma.uncurry V)) :=
    (hasSameSpheres_sigma_subtype_of_forall_const V' hconst).trans <|
      (hasSameSpheres_sumElim_sigma_option V').symm.trans <| (hsame.sumElim .rfl).trans hsplit
  by_cases hA : Nonempty A
  · -- Join the trees of `A`, through the tree of rescaled differences of their points in the
    -- chart at `∞`, with `0` for the merged tree.
    obtain ⟨φ', hφ', R', U', ιS, hR', hsame', hfull, halt⟩ :=
      exists_isStableAttached_isFullSubtreeEmbedding (s := A)
        (z := fun i ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k (φ ν))
        (hz.mono fun _ h ↦ h.comp Subtype.val_injective) (q := 0)
        (fun i ↦ by
          obtain ⟨_ | k, -⟩ := i
          exacts [tendsto_const_nhds, hw0 k])
        0 (S := fun i ↦ S' i.val) (V := fun i ↦ V' i.val) (m := L.w₀ ∞) fun i ↦ by
          obtain ⟨_ | k, hi⟩ := i
          · exact ⟨hUA, hUinf, ⟨hi.resolve_left fun h ↦ h rfl⟩⟩
          · exact ⟨(hV k).isAttached, hvinf k k.property, (hV k).isStable⟩
    -- Every level of the joined tree is a level of a tree of `A` or has a constant sphere.
    have hlev (X : R'.ι) : (∃ (i : A) (j : (S' i).ι), U' X = V' i j) ∨ ∃ m, U' X = fun _ ↦ m := by
      rcases halt with ⟨-, i, hX⟩ | ⟨-, P, eP, c, ε, -, ιP, hRP⟩
      · obtain ⟨j, rfl⟩ := hX X
        exact .inl ⟨i, j, (hfull i).sphere_eq j⟩
      · rcases hRP.exists_eq X with ⟨i, j, rfl⟩ | ⟨p, rfl⟩
        exacts [.inl ⟨i, j, (hfull i).sphere_eq j⟩, .inr ⟨_, hRP.sphere_eq p⟩]
    have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure (σ.J L.b₀) (U' X) := by
      rcases hlev X with ⟨⟨_ | k, _⟩, j, h⟩ | ⟨m, h⟩
      · rw [h]; exact ⟨hUs j, hUJ j⟩
      · rw [h]; exact ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
      · rw [h]; exact hregC m
    refine ⟨φ ∘ φ', hφ.comp hφ', .inl ⟨s, R, U, fun k hk ↦ (hinf k hk).comp hφ'.tendsto_atTop,
      hroot, hUA, ⟨ι, hι⟩, hsame, A, hsomeA, hnoneA, R', U', ιS,
      isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩, hsame'.trans hsameA, hfull, ?_⟩⟩
    rcases halt with h | ⟨hA2, P, eP, c, ε, hP, ιP, hRP⟩
    · exact .inl h
    · exact .inr ⟨hA2, P, eP, _, _, IsRescalingTree.of_comp (z := fun (i : A) ν ↦
        i.val.elim (0 : ℝ × ℝ) fun k ↦ w k ν) hφ.injective hP, ιP, hRP⟩
  · -- No tree is left, so every sphere is constant.
    have h0 : HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M)
        (Sum.elim u (Sigma.uncurry V)) :=
      (hasSameSpheres_of_forall_const isEmptyElim fun x ↦ (hA ⟨x.1⟩).elim).trans hsameA
    exact ⟨φ, hφ, .inr h0⟩

end SymplecticGeometry.Floer.Trajectory

end

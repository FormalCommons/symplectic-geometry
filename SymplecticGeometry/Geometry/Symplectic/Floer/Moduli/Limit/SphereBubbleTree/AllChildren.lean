/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Merge
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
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
(`SymplecticGeometry.Floer.BubbleLevelTree.exists_isRescalingTree_isStableAttached_replaceLeaves`):
these constant levels are the ghost spheres between the limit of `a ν` and the children whose
points come together at `∞`, as in the proof of Theorem 5.3.1 of [McDuffSalamon2012]. With one
tree, that tree is kept.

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
  pseudoholomorphic, attached spheres whose root sphere takes the value `L.w₀ ∞` at `∞`, whose
  non-constant spheres are those of the tree of `L` and of the trees of all the children, and each
  of whose levels is a level of the tree of `Merge.lean` or of the tree of a child whose point
  tends to `∞`, with the same sphere, or a constant level of the tree of rescaled differences of
  the points of these children in the chart at `∞`; or every sphere of these trees is constant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

/-- Trees of spheres `S a`, for `a` in a nonempty finite type, with stable attached spheres whose
root spheres take the value `m` at `∞`, and points `z a ν` that are eventually pairwise distinct
and tend to `q`: along a subsequence, the single tree when there is one, and otherwise the trees
put in place of the leaves of the tree of rescaled differences of the points, with the constant
sphere `m` on its other levels. -/
private theorem exists_strictMono_isStableAttached_join {M : Type*} {s : Type} [Finite s]
    [Nonempty s] {z : s → ℕ → ℝ × ℝ} (hz : ∀ᶠ ν in atTop, Injective (z · ν)) {q : ℝ × ℝ}
    (hq : ∀ a, Tendsto (z a) atTop (𝓝 q)) {S : s → BubbleLevelTree 0}
    {V : ∀ a, (S a).ι → OnePoint ℂ → M} {m : M} (hS : ∀ a, (S a).IsStableAttached (V a) m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStableAttached U m ∧ HasSameSpheres U (Sigma.uncurry V) ∧
      (∀ X, U X = (fun _ ↦ m) ∨ ∃ a j, U X = V a j) ∧
      ((∀ X, ∃ a j, U X = V a j) ∨
        ∃ (P : BubbleLevelTree 0) (e : s ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
          P.IsRescalingTree z q φ e c ε ∧ ∃ ιP : {i // i ∉ range e} ↪ R.ι,
          ∀ X, (∃ a j, U X = V a j) ∨ ∃ i, X = ιP i ∧ U X = fun _ ↦ m) := by
  rcases subsingleton_or_nontrivial s with hs | hs
  · obtain ⟨a⟩ := ‹Nonempty s›
    refine ⟨id, strictMono_id, S a, V a, hS a,
      hasSameSpheres_comp_of_injective (Sigma.uncurry V) sigma_mk_injective fun ⟨b, j⟩ _ ↦ ?_,
      fun X ↦ .inr ⟨a, X, rfl⟩, .inl fun X ↦ ⟨a, X, rfl⟩⟩
    obtain rfl := Subsingleton.elim a b
    exact ⟨j, rfl⟩
  · have := Fintype.ofFinite s
    obtain ⟨φ, hφ, P, e, c, ε, h, hst, -, hlev, hsame⟩ :=
      exists_isRescalingTree_isStableAttached_replaceLeaves hz hq 0 hS
    refine ⟨φ, hφ, _, _, hst, hsame, fun X ↦ ?_, .inr ⟨P, e, c, ε, h,
      ⟨_, replaceLeavesInl_injective P e h.apply_ne_root h.parent_ne_some_apply S⟩, fun X ↦ ?_⟩⟩
    · rcases hlev X with ⟨-, -, -, hX⟩ | ⟨a, j, -, hX⟩
      exacts [.inl hX, .inr ⟨a, j, hX⟩]
    · rcases hlev X with ⟨i, hi, rfl, hX⟩ | ⟨a, j, -, hX⟩
      exacts [.inr ⟨⟨i, hi⟩, rfl, hX⟩, .inl ⟨a, j, hX⟩]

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

* there are a tree `R` with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic,
  whose root sphere takes the value `L.w₀ ∞` at `∞`, on which every level with a constant sphere
  has at least two children, whose non-constant spheres correspond one to one, with the same
  maps, to the non-constant spheres `u` and those of all the trees `S k`, and so such that, for
  every function `f` on maps `OnePoint ℂ → M`, with values in an additive commutative monoid,
  that vanishes on constant maps, the sum of `f` over the spheres `U` is its sum over the
  spheres `u` plus its sum over the spheres of all the trees `S k`; moreover there are a finite
  set `t` of children, whose complement holds the children whose points `y k (φ ν)` tend to `∞`,
  and a tree `R₀` with spheres `U₀` whose non-constant spheres are those of `u` and of the trees
  `S k` for `k ∈ t` (the tree of `Merge.lean`), such that either every level of `R` has the
  sphere of a level of `R₀` or of a tree `S k` with `k ∉ t`, or there is a tree `P` of rescaled
  differences (`BubbleLevelTree.IsRescalingTree`), along `φ`, of some of the points
  `y k ν` for `k ∉ t` and possibly the point `∞`, all read in the chart at `∞` and in the
  coordinates `Complex.equivRealProdCLM` (so that `∞` is `0`), together with an embedding `ιP` of
  the levels of `P` other than its leaves into `R`, such that every level of `R` has the sphere of
  a level of `R₀` or of a tree `S k` with `k ∉ t`, or is the image under `ιP` of a level of `P`
  and has the constant sphere `L.w₀ ∞`;
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

For the energy, `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the
spheres `u` into `L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points
of both charts of `L`.

Unlike `exists_pos_forall_exists_strictMono_bubbleLevelTree_children`, this does not say that the
root sphere is `L.w₀`, nor that the trees `S k` embed in `R`. -/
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
        ((∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
          ∃ (t : Finset κ) (R₀ : BubbleLevelTree 0) (U₀ : R₀.ι → OnePoint ℂ → M),
            (∀ k ∉ t, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
            HasSameSpheres U₀ (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ t} ↦ V k)) ∧
            ((∀ X, (∃ j, U X = U₀ j) ∨ ∃ (k : {k // k ∉ t}) (j : (S k).ι), U X = V k j) ∨
              ∃ (A : Type) (o : A ↪ Option {k // k ∉ t}) (P : BubbleLevelTree 0) (eP : A ↪ P.ι)
                (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
                P.IsRescalingTree (fun i ν ↦ (o i).elim 0 fun k ↦
                  equivRealProdCLM (invChart (y k ν))) 0 φ eP c ε ∧
                ∃ ιP : {i // i ∉ range eP} ↪ R.ι, ∀ X, (∃ j, U X = U₀ j) ∨
                  (∃ (k : {k // k ∉ t}) (j : (S k).ι), U X = V k j) ∨
                  ∃ i, X = ιP i ∧ U X = fun _ ↦ L.w₀ ∞)) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg hginf g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT ↦ ?_⟩
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, -, hsame⟩ :=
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
  -- Eventually they are pairwise distinct, and not `0`: a child is attached neither at the point
  -- of another child nor at the node of `a ν` toward its parent, which is `g ν ∞`.
  have hwinj : ∀ᶠ ν in atTop, Injective (fun k ↦ w k (φ ν)) ∧ ∀ k, w k (φ ν) ≠ 0 := by
    have hev : ∀ᶠ ν in atTop, ∀ k : {k // k ∉ s}, y k (φ ν) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        g (φ ν) (y k (φ ν)) = (x (φ ν)).domain.flagPointToward (a (φ ν)) (b k (φ ν)) :=
      eventually_all.2 fun k ↦ ((hinf k k.property).eventually_ne (infty_ne_coe 0)).and
        (hφ.tendsto_atTop.eventually (hy k))
    filter_upwards [hev] with ν hν
    refine ⟨fun k k' h ↦ TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward
      (b := fun k : {k // k ∉ s} ↦ b k (φ ν)) (fun k k' h ↦ Subtype.ext (hb (φ ν) h))
      (fun k ↦ hab k (φ ν))
      (g := g (φ ν)) (y := fun k : {k // k ∉ s} ↦ y k (φ ν)) (fun k ↦ (hν k).2) (hν k).1
      (hν k').1 h, fun k h0 ↦ ?_⟩
    have hne : y k (φ ν) ≠ ∞ := fun h ↦
      TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward (hab k (φ ν))
        (by rw [← hginf, ← h]; exact (hν k).2)
    exact invChart_ne_zero hne (hν k).1 ((map_eq_zero_iff _ equivRealProdCLM.injective).1 h0)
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
  by_cases hex : ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}
  · -- The merged tree is stable: join it with the trees of the children outside `s`, through the
    -- tree of rescaled differences of their points and the point `∞`, in the chart at `∞`.
    let S' : Option {k // k ∉ s} → BubbleLevelTree 0 := fun i ↦ i.elim R fun k ↦ S k
    let V' : ∀ i, (S' i).ι → OnePoint ℂ → M :=
      fun i ↦ @Option.rec _ (fun i ↦ (S' i).ι → OnePoint ℂ → M) U (fun k ↦ V k) i
    have hz : ∀ᶠ ν in atTop,
        Injective fun i : Option {k // k ∉ s} ↦ i.elim (0 : ℝ × ℝ) fun k ↦ w k (φ ν) := by
      filter_upwards [hwinj] with ν ⟨hinj, hne⟩
      rintro (_ | k) (_ | k') h
      · rfl
      · exact ((hne k') h.symm).elim
      · exact ((hne k) h).elim
      · exact congrArg Option.some (hinj h)
    obtain ⟨φ', hφ', R', U', hR', hsame', hUV', halt⟩ :=
      exists_strictMono_isStableAttached_join hz (q := 0)
        (fun i ↦ by cases i with
          | none => exact tendsto_const_nhds
          | some k => exact hw0 k)
        (S := S') (V := V') (m := L.w₀ ∞) fun i ↦ by
          cases i with
          | none => exact ⟨hUA, hUinf, ⟨hex⟩⟩
          | some k => exact ⟨(hV k).isAttached, hvinf k k.property, (hV k).isStable⟩
    have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure
          (σ.J L.b₀) (U' X) := by
      obtain h | ⟨i, j, h⟩ := hUV' X <;> rw [h]
      · exact hregC _
      · cases i with
        | none => exact ⟨hUs j, hUJ j⟩
        | some k => exact ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
    -- The spheres of the joined tree are those of the merged tree and of the other trees.
    have hU' : HasSameSpheres U' (Sum.elim u (Sigma.uncurry V)) :=
      hsame'.trans <| (hasSameSpheres_sumElim_sigma_option V').symm.trans <|
        (hsame.sumElim .rfl).trans hsplit
    -- A level of a tree `S' i` is one of the merged tree or of a child outside `s`.
    have hlev (X : R'.ι) (hX : ∃ i j, U' X = V' i j) :
        (∃ j, U' X = U j) ∨ ∃ (k : {k // k ∉ s}) (j : (S k).ι), U' X = V k j := by
      obtain ⟨i, j, h⟩ := hX
      cases i with
      | none => exact .inl ⟨j, h⟩
      | some k => exact .inr ⟨k, j, h⟩
    refine ⟨φ ∘ φ', hφ.comp hφ', .inl ⟨R', U', isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩,
      hU', s, R, U, fun k hk ↦ (hinf k hk).comp hφ'.tendsto_atTop, hsame, ?_⟩⟩
    rcases halt with hall | ⟨P, eP, c, ε, hP, ιP, hX⟩
    · exact .inl fun X ↦ hlev X (hall X)
    · refine .inr ⟨Option {k // k ∉ s}, Embedding.refl _, P, eP, _, _,
        IsRescalingTree.of_comp (z := fun (i : Option {k // k ∉ s}) ν ↦
          i.elim (0 : ℝ × ℝ) fun k ↦ w k ν) hφ.injective hP, ιP, fun X ↦ ?_⟩
      rcases hX X with h | h
      · exact (hlev X h).elim .inl fun h ↦ .inr (.inl h)
      · exact .inr (.inr h)
  · -- The merged tree is a single constant level, so the spheres of `u` and of the trees with
    -- `k ∈ s` are all constant.
    obtain ⟨hone, hW, hconst⟩ := hstab.resolve_left hex
    have hUc (X : R.ι) : ∃ m, U X = fun _ ↦ m :=
      ⟨L.w₀ ∞, by rw [hone X, hW]; exact funext fun z ↦ hconst z ∞⟩
    have hs : HasSameSpheres (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k))
        (Empty.elim : Empty → OnePoint ℂ → M) :=
      hsame.symm.trans (hasSameSpheres_of_forall_const hUc isEmptyElim)
    -- So the spheres of `u` and of all the trees `S k` are those of the trees with `k ∉ s`.
    have hns : HasSameSpheres (Sigma.uncurry fun k : {k // k ∉ s} ↦ V k)
        (Sum.elim u (Sigma.uncurry V)) :=
      (hasSameSpheres_comp_equiv
        (Sum.elim (Empty.elim : Empty → OnePoint ℂ → M) (Sigma.uncurry fun k : {k // k ∉ s} ↦ V k))
        (Equiv.emptySum Empty _).symm).trans <|
        (hs.symm.sumElim .rfl).trans hsplit
    by_cases hne : Nonempty {k // k ∉ s}
    · -- Join the trees of the children outside `s` through the tree of rescaled differences of
      -- their points in the chart at `∞`.
      obtain ⟨φ', hφ', R', U', hR', hsame', hUV', halt⟩ :=
        exists_strictMono_isStableAttached_join (z := fun k ν ↦ w k (φ ν))
          (hwinj.mono fun _ h ↦ h.1) hw0 (S := fun k : {k // k ∉ s} ↦ S k) (V := fun k ↦ V k)
          (m := L.w₀ ∞) fun k ↦ ⟨(hV k).isAttached, hvinf k k.property, (hV k).isStable⟩
      have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
          IsPseudoholomorphic OnePoint.almostComplexStructure
            (σ.J L.b₀) (U' X) := by
        obtain h | ⟨k, j, h⟩ := hUV' X <;> rw [h]
        exacts [hregC _, ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩]
      refine ⟨φ ∘ φ', hφ.comp hφ', .inl ⟨R', U', isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩,
        hsame'.trans hns, s, R, U, fun k hk ↦ (hinf k hk).comp hφ'.tendsto_atTop, hsame, ?_⟩⟩
      rcases halt with hall | ⟨P, eP, c, ε, hP, ιP, hX⟩
      · exact .inl fun X ↦ .inr (hall X)
      · refine .inr ⟨{k // k ∉ s}, ⟨Option.some, Option.some_injective _⟩, P, eP, _, _,
          IsRescalingTree.of_comp (z := w) hφ.injective hP, ιP, fun X ↦ ?_⟩
        rcases hX X with h | h
        exacts [.inr (.inl h), .inr (.inr h)]
    · -- Every child is in `s`, so every sphere is constant.
      have h0 : HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M)
          (Sum.elim u (Sigma.uncurry V)) :=
        (hasSameSpheres_of_forall_const isEmptyElim fun x ↦ (hne ⟨x.1⟩).elim).trans hns
      exact ⟨φ, hφ, .inr h0⟩

end SymplecticGeometry.Floer.Trajectory

end

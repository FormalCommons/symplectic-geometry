/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Merge
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeJoin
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
`S k` of these children all have root spheres with the value `L.w₀ ∞` at `∞`, and
`SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_sum_eq_sum_sum` makes them into
one tree, under a constant root level when there are at least two. The tree of `Merge.lean` is left
out when it is a single constant level: then the spheres of the tree of `L` and of the trees of
the children whose points do not tend to `∞` are all constant. If nothing is then left, every
sphere of a tree of `L` and of the trees of the children is constant. As in `Forest.lean`, this
is stated over the empty family (`SphereSum.lean`), with the same right-hand side as in the first
case.

In both cases the theorem identifies the non-constant spheres with their maps
(`SymplecticGeometry.Floer.HasSameSpheres`): those of the joined tree are those of the tree of
`L` and of the trees of all the children. This is the identification of `Merge.lean` together
with that of the join, regrouped by `SphereSum.lean`. It gives the sums of functions that vanish
on constant maps (`SymplecticGeometry.Floer.HasSphereSum`), which the theorem also states. The
energy is one (`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is
`L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`).

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero`: along a
  subsequence that depends on a given tree of spheres of `L`, either a stable tree of smooth,
  pseudoholomorphic, attached spheres whose root sphere takes the value `L.w₀ ∞` at `∞`, whose
  non-constant spheres are those of the tree of `L` and of the trees of all the children; or
  every sphere of these trees is constant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

universe u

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
maps, `g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along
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
  spheres `u` plus its sum over the spheres of all the trees `S k`;
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

For the energy, `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the
spheres `u` into `L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points
of both charts of `L`.

Unlike `exists_pos_forall_exists_strictMono_bubbleLevelTree_children`, this does not say that the
root sphere is `L.w₀`, nor that the trees `S k` embed in `R`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Fintype κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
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
          HasSphereSum.{u} U fun f ↦ ∑ c, f (u c) + ∑ k, ∑ j, f (V k j)) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V)) ∧
          HasSphereSum.{u} (Empty.elim : Empty → OnePoint ℂ → M)
            fun f ↦ ∑ c, f (u c) + ∑ k, ∑ j, f (V k j)) := by
  classical
  -- The universes given below are those of `HasSphereSum` conjuncts that the proof does not use.
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children.{0} σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT ↦ ?_⟩
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, -, hsame, -⟩ :=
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
  · -- The merged tree is stable: join it with the trees of the children outside `s`.
    let S' : Option {k // k ∉ s} → BubbleLevelTree 0 := fun i ↦ i.elim R fun k ↦ S k
    let V' : ∀ i, (S' i).ι → OnePoint ℂ → M :=
      fun i ↦ @Option.rec _ (fun i ↦ (S' i).ι → OnePoint ℂ → M) U (fun k ↦ V k) i
    obtain ⟨R', U', hR', hUV', hsame', -⟩ :=
      exists_isStableAttached_sum_eq_sum_sum.{_, 0} S' (V := V') (L.w₀ ∞) fun i ↦ by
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
    exact ⟨φ, hφ, .inl ⟨R', U', isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩, hU',
      hU'.hasSphereSum_sumElim_sigma⟩⟩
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
      (hasSameSpheres_comp_of_injective
        (Sum.elim (Empty.elim : Empty → OnePoint ℂ → M) (Sigma.uncurry fun k : {k // k ∉ s} ↦ V k))
        Sum.inr_injective (by rintro (x | x) -; exacts [x.elim, ⟨x, rfl⟩])).trans <|
        (hs.symm.sumElim .rfl).trans hsplit
    by_cases hne : Nonempty {k // k ∉ s}
    · obtain ⟨R', U', hR', hUV', hsame', -⟩ :=
        exists_isStableAttached_sum_eq_sum_sum.{_, 0}
          (fun k : {k // k ∉ s} ↦ S k) (V := fun k ↦ V k) (L.w₀ ∞)
          fun k ↦ ⟨(hV k).isAttached, hvinf k k.property, (hV k).isStable⟩
      have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
          IsPseudoholomorphic OnePoint.almostComplexStructure
            (σ.J L.b₀) (U' X) := by
        obtain h | ⟨k, j, h⟩ := hUV' X <;> rw [h]
        exacts [hregC _, ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩]
      have hU' := hsame'.trans hns
      exact ⟨φ, hφ, .inl ⟨R', U', isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩, hU',
        hU'.hasSphereSum_sumElim_sigma⟩⟩
    · -- Every child is in `s`, so every sphere is constant.
      have h0 : HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M)
          (Sum.elim u (Sigma.uncurry V)) :=
        (hasSameSpheres_of_forall_const isEmptyElim fun x ↦ (hne ⟨x.1⟩).elim).trans hns
      exact ⟨φ, hφ, .inr ⟨h0, h0.hasSphereSum_sumElim_sigma⟩⟩

end SymplecticGeometry.Floer.Trajectory

end

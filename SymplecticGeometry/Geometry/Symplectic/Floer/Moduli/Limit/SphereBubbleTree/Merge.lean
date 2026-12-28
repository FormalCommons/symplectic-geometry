/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreePseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres

/-!
# One sphere component's limit, merged with the trees of its children

Let `a ν` be a sphere component of Floer trajectories `x ν`, with a limit
`L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` that does not bubble at `∞`, and
let each of its children `b k ν`, finitely many, come with a tree `S k` of attached spheres `V k`,
stable, whose root sphere takes at `∞` the limit `v k` of the values of the child at its node
toward `a ν`. This file gives, along a subsequence, one tree of attached spheres made of all of
these: one step of the merge of the limits of all the sphere components into a tree.

It starts from a tree `T` of `L`, with root sphere `L.w₀` and the trees of the bubbling points of
both charts hanging from the root (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such as
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives; the theorem takes `T` as given, so that a caller can fix one tree of `L`
for all its uses. It composes two results:

* `Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`
  (`ChildTrees.lean`): the trees `S k` placed in `T`. A child whose point on `a ν` tends to a point
  of the root level of `T` or of another of its levels that does not bubble is grafted there, under
  constant levels where several children meet; a child whose point falls into a neck of `T` is put
  in that neck, under constant levels;
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction`: the root of the result is
  erased when its sphere, `L.w₀`, is constant and it has fewer than two children. The other levels
  are stable already, and the trees `S k` pass to the new tree by
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_embedding_comp_eq`.

Two kinds of children need a word.

* A child whose point on `a ν` tends to `∞`, the node of `a ν` toward its parent, is not placed:
  its tree is not in the new tree, and its spheres are not in the sum of energies. The theorem
  returns the set of the other children, so that the step for the parent of `a ν` can put these
  trees into the neck between the parent and `a ν`.
* A child whose tree has a constant root sphere needs no special treatment: that root has at least
  two children by the stability of `S k`, and stays so in the new tree. Only the root of the new
  tree can be constant with fewer than two children, and it is erased as above; then the new root
  sphere is no longer `L.w₀`, but it takes the same value at `∞`. If the new tree had a single
  level with a constant sphere, nothing is erased and that level is the whole tree.

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`:
  the tree of one sphere component's limit with the trees of its children: its spheres are
  attached, and smooth and pseudoholomorphic when those of the children's trees are; its root
  sphere is `L.w₀` or has the value of `L.w₀` at `∞`, every constant level has at least two
  children, and the tree of every child whose point does not tend to `∞` is a full subtree.
  Moreover, for any given tree of `L` with its trees at the bubbling points
  (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), the non-constant spheres of the new tree are
  those of the given tree and of the trees of these children, with the same maps, and so the sum
  over the spheres of the new tree of any function on maps that vanishes on constant maps is its
  sum over the spheres of the given tree plus its sums over the spheres of the trees of these
  children. For the energy, with
  `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`, this says that the energies of the
  spheres of the new tree add up to the energy of `L.w₀`, the masses of its bubbling points and
  the energies of the trees of these children.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory

universe u

open Metric TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **A sphere component's limit, merged with the trees of its children.** There is a positive
function `δ₀` on the simplex with the following property. Let `x ν` be trajectories, `a ν` a
sphere component with distinct children `b k ν`, for `k` in a finite type, `g ν` Möbius maps,
`g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along which the
children tend to `v k` at these nodes, and `L` a limit of the reparametrized components `a ν`, for
`η < δ₀ L.b₀`, that does not bubble at `∞`. Let `y k ν` be the point of the child `b k ν` on
`a ν`, read through `g ν`, and let each child `k` come with a tree `S k` of attached spheres
`V k` whose root sphere takes the value `v k` at `∞`, on which every level with a constant
sphere has at least two children, and whose spheres are smooth and `σ.J L.b₀`-holomorphic. Let
`T`, with spheres `u`, be a tree of `L` with its trees at the bubbling points
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such as
`SphereBubbleTreeLimit.exists_bubbleLevelTree` gives.

Then there are a subsequence `φ` and a finite set `s` of children, such that the point of every
child outside `s` tends to `∞` along `φ`, and a tree `R` with spheres `U` such that:

* the root sphere is `L.w₀`, or `L.w₀` is constant and the root sphere takes its value at `∞`;
* the spheres are smooth, `σ.J L.b₀`-holomorphic and attached;
* every level with a constant sphere has at least two children, unless `R` has a single level,
  whose sphere is `L.w₀`, constant;
* the tree `S k` of every child `k` of `s` is a full subtree of `R` (`IsFullSubtreeEmbedding`),
  by an embedding `ι k` that keeps parents, children, the bubbling points of the levels other
  than the root of `S k`, and the spheres;
* the non-constant spheres of `R` are those of `T` and of the trees `S k` for `k` in `s`,
  with the same maps (`HasSameSpheres`);
* for every function `f` from maps to an additive commutative monoid that vanishes on constant
  maps, such as the energy, the sum of `f` over the spheres of `R` is its sum over the spheres of
  `T` plus its sums over the spheres of the trees `S k` for `k` in `s`.

For the energy, this identity and `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` say that
the energies of the spheres of `R` add up to `L.totalEnergy`, the energy of `L.w₀` plus the
masses of the bubbling points of both charts of `L`, plus the energies of the spheres of the
trees `S k` for `k` in `s`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_children {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Finset κ,
        (∀ k ∉ s, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
        ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          (U R.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U R.root ∞ = L.w₀ ∞) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic OnePoint.almostComplexStructure
            (σ.J L.b₀) (U X)) ∧
          R.IsAttached U ∧
          ((∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∨
            (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          (∃ ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R.ι,
            ∀ k : {k // k ∈ s}, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k)) ∧
          HasSphereSum.{u} U fun f ↦ ∑ c, f (u c) + ∑ k ∈ s, ∑ j, f (V k j) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hTu ↦ ?_⟩
  choose SA hSAb _ hSAa _ fA hfA hrA hwA using
    fun z : L.affine.bubblingZ ↦ hTu.exists_affine z.val z.property
  choose SB hSBb _ hSBa _ fB hfB hrB hwB using
    fun z : L.atInfty.bubblingZ ↦ hTu.exists_atInfty z.val z.property
  obtain ⟨-, -, -, -, -, -, -, -, -, φ, hφ, s, t, hst, hinf, l, q, -, nt, mt, -, -, -, ψ, hψ, R,
      U, ιT, ιS, hH, -, -, Rn, en, cn, εn, hleaf, -, hroot, hatt,
      hstab, ⟨ι, hι, hιr⟩, hsame, hsum, hreg⟩ :=
    H hb hab hg hg' hv L hη hL0 T hTu.sphere_root hTu.isAttached hTu.two_le_natCard SA hSAb hSAa fA
      hfA hrA hwA SB hSBb hSBa fB hfB hrB hwB hTu.w_of_parent_eq_some_root hy
      fun k ↦ (hV k).toIsStableAttached
  -- The root sphere of the tree with the children placed is `L.w₀`.
  have hW0 : replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
      (fun a : t ↦ V a) (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root = L.w₀ := by
    rw [hroot, replaceLeavesSphere_spliceAllNeckTreesInl, hH.inl.sphere_eq, hTu.sphere_root]
  -- The sums of a function that vanishes on constant maps, with the children of `s ∪ t`.
  have hsumF : HasSphereSum.{u} (ι := (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).ι)
      (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
        (fun a : t ↦ V a))
      fun G ↦ ∑ c, G (u c) + ∑ k ∈ s ∪ t, ∑ j, G (V k j) := hasSphereSum_iff.2 fun G hG ↦ by
    rw [hsum.sum_eq G hG, ← Finset.sum_subtype s (p := (· ∈ s)) (fun _ ↦ Iff.rfl)
      fun k ↦ ∑ j, G (V k j), ← Finset.sum_subtype t (p := (· ∈ t)) (fun _ ↦ Iff.rfl)
      fun k ↦ ∑ j, G (V k j), add_assoc, ← Finset.sum_union hst]
  -- The non-constant spheres, with the children of `s ∪ t`.
  have hsameF := hsame.trans ((hasSameSpheres_sumElim_assoc _ _ _).trans
    (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_union V hst)))
  -- Smoothness and pseudoholomorphy hold for constant maps, so they pass to the new tree.
  have hP := hreg (fun w ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧ IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J L.b₀) w)
    (fun m ↦ ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩)
    (fun c ↦ ⟨hTu.contMDiff c, hTu.isPseudoholomorphic c⟩)
    fun k j ↦ ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
  have hinf' (k : κ) (hk : k ∉ s ∪ t) : Tendsto (fun ν ↦ y k ((φ ∘ ψ) ν)) atTop (𝓝 ∞) :=
    (hinf k (Finset.notMem_union.1 hk).1 (Finset.notMem_union.1 hk).2).comp hψ.tendsto_atTop
  -- The children of `s ∪ t`, as they index the embeddings above.
  let mem (k : {k // k ∈ s ∪ t}) : {k // k ∈ s ∨ k ∈ t} := ⟨k, Finset.mem_union.1 k.property⟩
  by_cases hne : (∃ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root) ∨
      ¬ ∀ z z', L.w₀ z = L.w₀ z'
  · -- Erase the root if it is constant with fewer than two children.
    obtain ⟨T', f, hf, hrange, -, hpar, hroot', hw', hatt', hinfty, hstab', hsame', hsum''⟩ :=
      exists_root_contraction _ hatt hstab (by rwa [hW0])
    choose ι' _ hι' using fun k : {k // k ∈ s ∨ k ∈ t} ↦
      exists_embedding_comp_eq hf hrange hpar hw' (hι k) (hιr k)
    refine ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', T', _, ?_, fun X ↦ (hP (f X)).1,
      fun X ↦ (hP (f X)).2, hatt', .inl hstab'.two_le_natCard,
      ⟨fun k ↦ ι' (mem k), fun k ↦ hι' (mem k)⟩, hsame'.trans hsameF,
      hsum''.trans hsumF⟩
    · rcases hroot' with h | h
      · exact .inl (by rw [h, hW0])
      · -- The root was erased, so its sphere `L.w₀` is constant.
        exact .inr ⟨hW0 ▸ h.2, by rw [hinfty, hW0]⟩
  · -- The tree has a single level, with a constant sphere.
    push Not at hne
    obtain ⟨hone, hconst⟩ := hne
    refine ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', _, _, .inl hW0, fun X ↦ (hP X).1,
      fun X ↦ (hP X).2, hatt, .inr ⟨hone, hW0, hconst⟩,
      ⟨fun k ↦ ι (mem k), fun k ↦ hι (mem k)⟩, hsameF, hsumF⟩

end SymplecticGeometry.Floer.Trajectory

end

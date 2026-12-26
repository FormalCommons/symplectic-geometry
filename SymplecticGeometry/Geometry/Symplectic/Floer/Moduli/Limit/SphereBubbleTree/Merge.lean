/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface

/-!
# One sphere component's limit, merged with the trees of its children

Let `a ν` be a sphere component of Floer trajectories `x ν`, with a limit
`L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` that does not bubble at `∞`, and
let each of its children `b k ν`, finitely many, come with a tree `S k` of attached spheres `V k`,
stable, whose root sphere takes at `∞` the limit `v k` of the values of the child at its node
toward `a ν`. This file gives, along a subsequence, one tree of attached spheres made of all of
these: one step of the merge of the limits of all the sphere components into a tree.

It composes three results:

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
  (`Graft.lean`): the tree `T` of `L`, with root sphere `L.w₀` and the trees of the bubbling
  points of both charts hanging from the root;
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
  children, the tree of every child whose point does not tend to `∞` is a full subtree, and the
  energies of its spheres add up to the energy of `L.w₀`, the masses of its bubbling points and
  the energies of the trees of these children. It also returns the tree of `L` with its trees at
  the bubbling points, with all that `SphereBubbleTreeLimit.exists_bubbleLevelTree` says of it,
  and the sum over the spheres of the new tree of any function on maps that vanishes on constant
  maps is its sum over the spheres of the tree of `L` plus its sums over the spheres of the trees
  of these children.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot complexCurveOrientation)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory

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
sphere has at least two children, and whose spheres are smooth and `σ.J L.b₀`-holomorphic.

Then there are a subsequence `φ` and a finite set `s` of children, such that the point of every
child outside `s` tends to `∞` along `φ`, and a tree `R` with spheres `U` such that:

* the root sphere is `L.w₀`, or `L.w₀` is constant and the root sphere takes its value at `∞`;
* the spheres are smooth, `σ.J L.b₀`-holomorphic and attached;
* every level with a constant sphere has at least two children, unless `R` has a single level,
  whose sphere is `L.w₀`, constant;
* the tree `S k` of every child `k` of `s` is a full subtree of `R`, by an embedding
  `ι k` that keeps parents, children, the bubbling points of the levels other than the root of
  `S k`, and the spheres;
* the energies of the spheres add up to the energy of `L.w₀`, plus the masses of the bubbling
  points of both charts of `L`, plus the energies of the spheres of the trees `S k` for `k` in
  `s`;
* the tree `T` of `L` and its spheres `u`, as
  `SphereBubbleTreeLimit.exists_bubbleLevelTree` gives them, are returned: the root sphere is
  `L.w₀`; the spheres are smooth, `σ.J L.b₀`-holomorphic and attached; every level other than the
  root with a constant sphere has at least two children; their energies add up to the energy of
  `L.w₀` plus the masses of the bubbling points of both charts of `L`; every child of the root is
  at a bubbling point; and every bubbling point `z` of `L.affine` with `|z| < L.r`, or of
  `L.atInfty` with `|z| < L.r⁻¹`, carries a balanced, stable tree of attached spheres that embeds
  in `T` below the root, at `z` or at `1 / z` in the affine chart, with its spheres. For every
  function `f` from maps to an additive commutative monoid that vanishes on constant maps, such
  as the energy, the sum of `f` over the spheres of `R` is its sum over the spheres of `T` plus
  its sums over the spheres of the trees `S k` for `k` in `s`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_children {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsAttached (V k)) → (∀ k, V k (S k).root ∞ = v k) →
      (∀ k j, (∀ z z', V k j z = V k j z') → 2 ≤ Nat.card {r // (S k).parent r = Option.some j}) →
      (∀ k j, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (V k j)) →
      (∀ k j, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J L.b₀) (V k j)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Finset κ,
        (∀ k ∉ s, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
        ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          (U R.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U R.root ∞ = L.w₀ ∞) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J L.b₀) (U X)) ∧
          R.IsAttached U ∧
          ((∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∨
            (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          (∃ ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R.ι,
            (∀ (k : {k // k ∈ s}) j j', (S k).parent j = Option.some j' →
              R.parent (ι k j) = Option.some (ι k j')) ∧
            (∀ (k : {k // k ∈ s}) j r, R.parent r = Option.some (ι k j) →
              ∃ j', (S k).parent j' = Option.some j ∧ r = ι k j') ∧
            (∀ (k : {k // k ∈ s}) j, j ≠ (S k).root → R.w (ι k j) = (S k).w j) ∧
            ∀ (k : {k // k ∈ s}) j, U (ι k j) = V k j) ∧
          ∑ X, ω.energy (σ.J L.b₀)
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
            ω.energy (σ.J L.b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
                (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
              ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z) +
              ∑ k ∈ s, ∑ j, ω.energy (σ.J L.b₀)
                (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
                (complexCurveOrientation ℂ (OnePoint ℂ)) (V k j) ∧
          ∃ (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M), u T.root = L.w₀ ∧
            (∀ c, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u c)) ∧
            (∀ c, IsPseudoholomorphic
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J L.b₀) (u c)) ∧
            T.IsAttached u ∧
            (∀ c ≠ T.root, (∀ z z', u c z = u c z') →
              2 ≤ Nat.card {d // T.parent d = Option.some c}) ∧
            ∑ c, ω.energy (σ.J L.b₀)
                (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
                (complexCurveOrientation ℂ (OnePoint ℂ)) (u c) =
              ω.energy (σ.J L.b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
                  (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
                ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z) ∧
            (∀ c, T.parent c = Option.some T.root →
              (∃ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r ∧ T.w c = z) ∨
              ∃ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ ∧
                T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) ∧
            (∀ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r →
              ∃ Q : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                  (fun ν w ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm w)))
                  (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z),
                Q.IsBalanced η ∧ Q.IsStable ∧ Q.IsAttached Q.sphere ∧
                Q.sphere Q.root ∞ = L.w₀ (equivRealProdCLM.symm z) ∧
                ∃ fQ : Q.ι → T.ι, Injective fQ ∧ T.parent (fQ Q.root) = Option.some T.root ∧
                  T.w (fQ Q.root) = z ∧ (∀ j ≠ Q.root, T.w (fQ j) = Q.w j) ∧
                  (∀ c j, T.parent c = Option.some (fQ j) ↔
                    ∃ j', Q.parent j' = Option.some j ∧ fQ j' = c) ∧
                  ∀ j, u (fQ j) = Q.sphere j) ∧
            (∀ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ →
              ∃ Q : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                  (fun ν w ↦ (x ν).sphereMap (a ν).property
                    (g ν (OnePoint.invChart.symm (equivRealProdCLM.symm w))))
                  (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z),
                Q.IsBalanced η ∧ Q.IsStable ∧ Q.IsAttached Q.sphere ∧
                Q.sphere Q.root ∞ = L.w₀ (OnePoint.invChart.symm (equivRealProdCLM.symm z)) ∧
                ∃ fQ : Q.ι → T.ι, Injective fQ ∧ T.parent (fQ Q.root) = Option.some T.root ∧
                  T.w (fQ Q.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ ∧
                  (∀ j ≠ Q.root, T.w (fQ j) = Q.w j) ∧
                  (∀ c j, T.parent c = Option.some (fQ j) ↔
                    ∃ j', Q.parent j' = Option.some j ∧ fQ j' = c) ∧
                  ∀ j, u (fQ j) = Q.sphere j) ∧
            ∀ {β : Type} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
              (∀ m, f (fun _ ↦ m) = 0) →
              ∑ X, f (U X) = ∑ c, f (u c) + ∑ k ∈ s, ∑ j, f (V k j) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV hVr hVS hVs hVJ ↦
    ?_⟩
  obtain ⟨T, u, hu, hus, huJ, huA, huS, hE, hTr, hA, hB⟩ := L.exists_bubbleLevelTree hL0
  choose SA hSAb _ hSAa _ fA hfA hrA hwA hfAw hcA hfAu using
    fun z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r} ↦
      hA z.val z.property.1 z.property.2
  choose SB hSBb _ hSBa _ fB hfB hrB hwB hfBw hcB hfBu using
    fun z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹} ↦
      hB z.val z.property.1 z.property.2
  obtain ⟨-, -, -, -, -, -, -, -, -, φ, hφ, s, t, hst, hinf, l, q, -, nt, mt, -, -, -, ψ, hψ, R,
      U, ιT, ιS, hH, -, -, Rn, en, cn, εn, hleaf, -, hroot, hatt,
      hstab, ⟨ι, hι1, hι2, hι3, hι4, hι5⟩, hsum, hreg⟩ :=
    H hb hab hg hg' hv L hη hL0 T hu huA huS SA hSAb hSAa fA hfA hrA hwA hfAw
      (fun z i j h ↦ (hcA z (fA z j) i).2 ⟨j, h, rfl⟩)
      (fun z i c h ↦ ((hcA z c i).1 h).imp fun _ hj ↦ ⟨hj.1, hj.2.symm⟩) hfAu SB hSBb hSBa fB
      hfB hrB hwB hfBw (fun z i j h ↦ (hcB z (fB z j) i).2 ⟨j, h, rfl⟩)
      (fun z i c h ↦ ((hcB z c i).1 h).imp fun _ hj ↦ ⟨hj.1, hj.2.symm⟩) hfBu hTr hy hV hVr hVS
  -- The energy vanishes on constant maps.
  have hF : ∀ m : M, ω.energy (σ.J L.b₀)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (complexCurveOrientation ℂ (OnePoint ℂ)) (fun _ ↦ m) = 0 :=
    fun m ↦ SmoothTwoForm.energy_const m
  -- The root sphere of the tree with the children placed is `L.w₀`.
  have hW0 : replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
      (fun a : t ↦ V a) (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root = L.w₀ := by
    rw [hroot, replaceLeavesSphere_spliceAllNeckTreesInl, hH.inl.sphere_eq, hu]
  -- The sums of a function that vanishes on constant maps, with the children of `s ∪ t`.
  have hsumF {β : Type} [AddCommMonoid β] (G : (OnePoint ℂ → M) → β)
      (hG : ∀ m, G (fun _ ↦ m) = 0) :
      ∑ X : (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).ι,
          G (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
            (fun a : t ↦ V a) X) =
        ∑ c, G (u c) + ∑ k ∈ s ∪ t, ∑ j, G (V k j) := by
    rw [hsum G hG, ← Finset.sum_subtype s (p := (· ∈ s)) (fun _ ↦ Iff.rfl)
      fun k ↦ ∑ j, G (V k j), ← Finset.sum_subtype t (p := (· ∈ t)) (fun _ ↦ Iff.rfl)
      fun k ↦ ∑ j, G (V k j), add_assoc, ← Finset.sum_union hst]
  have hsum' := hsumF _ hF
  rw [hE] at hsum'
  -- Smoothness and pseudoholomorphy hold for constant maps, so they pass to the new tree.
  have hP := hreg (fun w ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧ IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J L.b₀) w)
    (fun m ↦ ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩) (fun c ↦ ⟨hus c, huJ c⟩)
    fun k j ↦ ⟨hVs k j, hVJ k j⟩
  have hinf' (k : κ) (hk : k ∉ s ∪ t) : Tendsto (fun ν ↦ y k ((φ ∘ ψ) ν)) atTop (𝓝 ∞) :=
    (hinf k (Finset.notMem_union.1 hk).1 (Finset.notMem_union.1 hk).2).comp hψ.tendsto_atTop
  -- The children of `s ∪ t`, as they index the embeddings above.
  let mem (k : {k // k ∈ s ∪ t}) : {k // k ∈ s ∨ k ∈ t} := ⟨k, Finset.mem_union.1 k.property⟩
  by_cases hne : (∃ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root) ∨
      ¬ ∀ z z', L.w₀ z = L.w₀ z'
  · -- Erase the root if it is constant with fewer than two children.
    obtain ⟨T', f, hf, hrange, -, hpar, hroot', hw', hatt', hinfty, hstab', hsum''⟩ :=
      exists_root_contraction _ hatt hstab (by rwa [hW0])
    have hsub (k : {k // k ∈ s ∨ k ∈ t}) := exists_embedding_comp_eq hf hrange hpar (ι k)
      (hι1 k) (hι5 k)
    choose ι' hι'f hι'p hι'r hι'c using hsub
    refine ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', T', _, ?_, fun X ↦ (hP (f X)).1,
      fun X ↦ (hP (f X)).2, hatt', .inl hstab',
      ⟨fun k ↦ ι' (mem k), fun k ↦ hι'p (mem k), fun k ↦ hι'c (mem k) (hι2 (mem k)),
        fun k j hj ↦ ?_, fun k j ↦ ?_⟩, by rw [hsum'' _ hF, hsum'],
      T, u, hu, hus, huJ, huA, huS, hE, hTr, hA, hB,
      fun G hG ↦ by rw [hsum'' _ hG, hsumF _ hG]⟩
    · rcases hroot' with h | h
      · exact .inl (by rw [h, hW0])
      · -- The root was erased, so its sphere `L.w₀` is constant.
        exact .inr ⟨hW0 ▸ h.2, by rw [hinfty, hW0]⟩
    · rw [hw' _ (hι'r (mem k) j hj), hι'f, hι3 (mem k) j hj]
    · rw [hι'f, hι4]
  · -- The tree has a single level, with a constant sphere.
    push Not at hne
    obtain ⟨hone, hconst⟩ := hne
    refine ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', _, _, .inl hW0, fun X ↦ (hP X).1,
      fun X ↦ (hP X).2, hatt, .inr ⟨hone, hW0, hconst⟩,
      ⟨fun k ↦ ι (mem k), fun k ↦ hι1 (mem k), fun k ↦ hι2 (mem k), fun k ↦ hι3 (mem k),
        fun k ↦ hι4 (mem k)⟩, by rw [hsum'],
      T, u, hu, hus, huJ, huA, huS, hE, hTr, hA, hB, hsumF⟩

end SymplecticGeometry.Floer.Trajectory

end

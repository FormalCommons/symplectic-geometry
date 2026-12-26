/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Children

/-!
# The trees of a sphere component's children, hung in the tree of its limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with attached spheres `u`, be the tree of
a sphere component's limit, as `SphereBubbleTreeLimit.exists_bubbleLevelTree` (`Graft.lean`)
gives it, and let each child `k` of the sphere component come with a tree `S k` of attached
spheres `V k`, whose root sphere takes at `∞` the limit `v k` of the child at its node toward the
sphere component.

`Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees` puts these trees
into `T`, along one subsequence. It composes two theorems:

* `Trajectory.exists_pos_forall_exists_strictMono_levels_and_necks` (`Children.lean`), which sorts
  the children along a subsequence `φ` into those whose points tend to `∞`, those on a level of
  `T` (the set `s`) and those in a neck of `T` (the set `t`), with level and neck data
  (`BubbleLevelTree.IsLevelsAndNecks`);
* `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
  (`BubbleTreeHang/Necks.lean`), applied to the readings of the points of the children along `φ`,
  which hangs the trees of `s` on their levels, giving a tree `R` into which `T` embeds, and puts
  the trees of `t` into the necks of `R` above the levels of `T` that `t` falls into.

The children whose points tend to `∞` are left out: their trees are not in the new tree, and
their spheres are not in its sum of energies.

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`: the trees of
  the children on the levels and in the necks of `T`, in one tree with attached spheres, stable
  away from the image of the root of `T`, with the tree of every child not tending to `∞` as a
  full subtree, and whose sum of energies is that of `T` plus those of the trees of these
  children. Every property of maps that constant maps, the spheres of `T` and those of the trees
  of the children have, such as smoothness or pseudoholomorphy, holds for all of its spheres.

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

/-- **The trees of a sphere component's children, on the levels and in the necks of the tree of
its limit.** Take the setting of `exists_pos_forall_exists_strictMono_levels_and_necks`, with a
positive function `δ₀` on the simplex, trajectories `x ν`, a sphere component `a ν` with distinct
children `b k ν`, a limit `L` with a tree `T` of spheres `u` and trees `SA z` and `SB z` embedded
in it, and the points `y k ν` of the children on `a ν`. Assume moreover that the spheres `u` are
attached, that every level of `T` other than its root with a constant sphere has at least two
children, and that each child `k` comes with a tree `S k` of attached spheres `V k` whose root
sphere takes at `∞` the limit `v k`, and on which every level with a constant sphere has at least
two children.

Then there are readings `Rd` and centres `p` as in
`exists_pos_forall_exists_strictMono_levels_and_necks`, a subsequence `φ` along which the
children split into three disjoint finite sets: those outside `s` and `t`, whose points tend
to `∞`, those of `s` with level data at levels `l b` and limits `q b` (`IsLevelData`), and
those of `t` with neck data above levels `nt a` with parents `mt a` (`IsNeckData`), `v a` being
the value of `u (nt a)` at `∞`. Moreover there are a further subsequence `ψ`, a tree `R` with
spheres `U` and embeddings `ιT` of `T` and `ιS b` of the `S b`, with the properties of
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` for the
readings along `φ`, and trees `Rn` of rescaled differences in the necks of `R` above the levels
`ιT (nt a)`, such that the tree `R.spliceAllNeckTrees (ιT ∘ nt) hleaf (S ·)`, which puts the
trees `S a` of the children of `t` at the leaves of the trees `Rn` spliced into these necks:

* has as root the image of the root of `T`;
* has attached spheres;
* has at least two children at every level other than its root with a constant sphere;
* has the tree `S k` of every child `k` of `s` or of `t` as a full subtree, by an embedding
  `ι k` that keeps the bubbling points of the levels other than the root of `S k`, carries the
  spheres `V k`, and does not send the root of `S k` to the root of the new tree;
* has as the sum over its spheres of a function `f` that vanishes on constant maps the sum over
  the spheres of `T` plus the sums over the spheres of the `S k` for `k` in `s` or in `t`;
* has only spheres with a property `P` of maps that holds for every constant map, every sphere
  `u c` of `T` and every sphere `V k j` of the trees of the children, such as smoothness or
  pseudoholomorphy.

The trees `S b`, for `b` in `s`, are full subtrees of `R`, by `ιS b`, at `q b` on the level
`ιT (l b)` or under the constant levels found there, disjoint from the image of `T` and from each
other; `R` is a subtree of the final tree by the API of `spliceAllNeckTrees`. -/
theorem exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees {e : M → F}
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
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ → T.IsAttached u →
      (∀ c ≠ T.root, (∀ z z', u c z = u c z') →
        2 ≤ Nat.card {d // T.parent d = Option.some c}) →
      ∀ (SA : (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      ∀ (fA : ∀ z, (SA z).ι → T.ι), (∀ z, Injective (fA z)) →
      (∀ z, T.parent (fA z (SA z).root) = Option.some T.root) →
      (∀ z, T.w (fA z (SA z).root) = z.val) →
      (∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j) →
      (∀ z i j, (SA z).parent j = Option.some i → T.parent (fA z j) = Option.some (fA z i)) →
      (∀ z i c, T.parent c = Option.some (fA z i) →
        ∃ j, (SA z).parent j = Option.some i ∧ c = fA z j) →
      (∀ z j, u (fA z j) = (SA z).sphere j) →
      ∀ (SB : (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      ∀ (fB : ∀ z, (SB z).ι → T.ι), (∀ z, Injective (fB z)) →
      (∀ z, T.parent (fB z (SB z).root) = Option.some T.root) →
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) →
      (∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) →
      (∀ z i j, (SB z).parent j = Option.some i → T.parent (fB z j) = Option.some (fB z i)) →
      (∀ z i c, T.parent c = Option.some (fB z i) →
        ∃ j, (SB z).parent j = Option.some i ∧ c = fB z j) →
      (∀ z j, u (fB z j) = (SB z).sphere j) →
      (∀ c, T.parent c = Option.some T.root →
        (∃ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r ∧ T.w c = z) ∨
        ∃ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ ∧
          T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsAttached (V k)) → (∀ k, V k (S k).root ∞ = v k) →
      (∀ k j, (∀ z z', V k j z = V k j z') → 2 ≤ Nat.card {r // (S k).parent r = Option.some j}) →
      ∃ (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ),
        (∀ n y, Rd T.root n y = equivRealProdCLM (affineChart y)) ∧
        (∀ z i n y, Rd (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
        (∀ z i n y, Rd (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
        (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
        (∀ z ν, p (fA z (SA z).root) ν =
          (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
        (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
        (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
          ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s t : Finset κ, Disjoint s t ∧
        (∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
        ∃ (l : s → T.ι) (q : s → ℝ × ℝ),
        T.IsLevelData u l (fun b ν ↦ Rd (l b) (φ ν) (y b (φ ν))) q (fun b ↦ v b) ∧
        ∃ nt mt : t → T.ι, (∀ a, T.parent (nt a) = Option.some (mt a)) ∧
        (∀ a : t, v a = u (nt a) ∞) ∧
        T.IsNeckData nt (fun j ν ↦ p j (φ ν)) (fun a ν ↦ Rd (mt a) (φ ν) (y a (φ ν))) ∧
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M)
          (ιT : T.ι ↪ R.ι) (ιS : ∀ b : s, (S b).ι ↪ R.ι),
          R.IsHangEmbedding U T u (range l) (fun b : s ↦ V b) ιT ιS ∧
          (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
            R.parent (ιS b (S b).root) = Option.some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
          (∀ c p, 1 < Nat.card {b // l b = c ∧ q b = p} →
            ∃ (P : BubbleLevelTree p) (e : {b // l b = c ∧ q b = p} ↪ P.ι)
              (cP : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
              P.IsRescalingTree (fun (b : {b // l b = c ∧ q b = p}) ν ↦
                Rd (l b.val) (φ ν) (y b.val (φ ν))) p ψ e cP ε ∧
              ∃ ιP, R.IsConstLevelsEmbedding U P e (ιT c) (u c (equivRealProdCLM.symm p : ℂ))
                (fun b ↦ ιS b (S b).root) ιP) ∧
          ∃ (Rn : (r : range (ιT ∘ nt)) → BubbleLevelTree (R.w r))
            (en : (r : range (ιT ∘ nt)) → Option {a // (ιT ∘ nt) a = r} ↪ (Rn r).ι)
            (cn : (r : range (ιT ∘ nt)) → (Rn r).ι → ℕ → ℝ × ℝ)
            (εn : (r : range (ιT ∘ nt)) → (Rn r).ι → ℕ → ℝ)
            (hleaf : ∀ r x k, (Rn r).parent k ≠ Option.some (en r x)),
            (∀ a, (Rn ⟨ιT (nt a), a, rfl⟩).IsRescalingTree
              (fun x ν ↦ x.elim (p (nt a) (φ ν)) fun a' ↦ Rd (mt a'.val) (φ ν) (y a'.val (φ ν)))
              (T.w (nt a)) ψ (en ⟨ιT (nt a), a, rfl⟩) (cn ⟨ιT (nt a), a, rfl⟩)
              (εn ⟨ιT (nt a), a, rfl⟩)) ∧
            (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root =
              R.spliceAllNeckTreesInl (ιT ∘ nt) hleaf (fun a : t ↦ S a) (ιT T.root) ∧
            (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).IsAttached
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                fun a : t ↦ V a) ∧
            (∀ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root →
              (∀ z z',
                replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                    (fun a : t ↦ V a) X z =
                  replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                    (fun a : t ↦ V a) X z') →
              2 ≤ Nat.card {k //
                (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).parent k =
                  Option.some X}) ∧
            (∃ ι : ∀ k : {k // k ∈ s ∨ k ∈ t},
                (S k).ι ↪ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).ι,
              (∀ (k : {k // k ∈ s ∨ k ∈ t}) j j', (S k).parent j = Option.some j' →
                (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).parent (ι k j) =
                  Option.some (ι k j')) ∧
              (∀ (k : {k // k ∈ s ∨ k ∈ t}) j r,
                (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).parent r =
                  Option.some (ι k j) →
                ∃ j', (S k).parent j' = Option.some j ∧ r = ι k j') ∧
              (∀ (k : {k // k ∈ s ∨ k ∈ t}) j, j ≠ (S k).root →
                (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).w (ι k j) = (S k).w j) ∧
              (∀ (k : {k // k ∈ s ∨ k ∈ t}) j,
                replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                  (fun a : t ↦ V a) (ι k j) = V k j) ∧
              ∀ k : {k // k ∈ s ∨ k ∈ t},
                ι k (S k).root ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root) ∧
            (∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
              (∀ m, f (fun _ ↦ m) = 0) →
              ∑ X : (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).ι,
                  f (replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                    (fun a : t ↦ V a) X) =
                ∑ c, f (u c) + ∑ b : s, ∑ j, f (V b j) + ∑ a : t, ∑ k, f (V a k)) ∧
            ∀ P : (OnePoint ℂ → M) → Prop, (∀ m, P fun _ ↦ m) → (∀ c, P (u c)) →
              (∀ k j, P (V k j)) →
              ∀ X : (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).ι,
                P (replaceLeavesSphere
                  (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
                  (fun a : t ↦ V a) X) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_levels_and_necks σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 T u hu huA huS SA hSAb hSAa
    fA hfA hrA hwA hfAw hfAp hcA hfAu SB hSBb hSBa fB hfB hrB hfBr hfBw hfBp hcB hfBu hTr y hy
    S V hV hVr hVS ↦ ?_⟩
  obtain ⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, φ, hφ, s, t, hD⟩ :=
    H hb hab hg hg' hv L hη hL0 T hu SA hSAb hSAa fA hfA hrA hwA hfAw hfAp hcA hfAu SB hSBb hSBa
      fB hfB hrB hfBr hfBw hfBp hcB hfBu hTr hy
  obtain ⟨s, rfl⟩ : ∃ s' : Finset κ, ↑s' = s := ⟨s.toFinite.toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨t, rfl⟩ : ∃ t' : Finset κ, ↑t' = t := ⟨t.toFinite.toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨l, q, hl⟩ := hD.exists_isLevelData
  obtain ⟨nt, mt, hnm, hvn, hn⟩ := hD.exists_isNeckData
  have hVr' : (fun b : (↑s : Set κ) ↦ v b) = fun b : (↑s : Set κ) ↦ V b (S b).root ∞ :=
    funext fun b ↦ (hVr b).symm
  rw [hVr'] at hl
  obtain ⟨ψ, hψ, R, U, ιT, ιS, hH, h9, h10, Rn, en, cn, εn, hleaf, hRn, hneck⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T huA l
      (fun b ↦ hV b) hl nt hn
  obtain ⟨k1, -, k3, k4⟩ := hneck (fun a : t ↦ S a) (fun a ↦ hV a)
    fun a ↦ by rw [hVr, hvn]
  -- No level of a neck is the root of `T`, so the root of the new tree is that of `R`.
  have hroot : (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root =
      R.spliceAllNeckTreesInl (ιT ∘ nt) hleaf (fun a : t ↦ S a) (ιT T.root) := by
    refine (spliceAllNeckTrees_root_of_notMem (T := R) (n := ιT ∘ nt) (hleaf := hleaf)
      (S := fun a : t ↦ S a) fun ⟨a, ha⟩ ↦ ?_).trans (by rw [hH.root_eq])
    have := hnm a
    rw [hH.root_eq, comp_apply] at ha
    rw [ιT.injective ha, parent_root] at this
    exact Option.some_ne_none _ this.symm
  refine ⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, φ, hφ, s, t,
    Finset.disjoint_coe.1 hD.disjoint,
    fun k hs ht ↦ hD.tendsto_infty k (Finset.mem_coe.not.2 hs) (Finset.mem_coe.not.2 ht),
    l, q, hVr' ▸ hl, nt, mt, hnm, hvn, hn, ψ, hψ, R, U, ιT, ιS, hH, h9,
    h10, Rn, en, cn, εn, hleaf, hRn, hroot, k1, fun X hX ↦ ?_, ?_, fun f hf ↦ ?_,
    fun P hPc hPu hPV X ↦ ?_⟩
  · refine k3 (fun b ↦ hVS b) (fun a ↦ hVS a) X fun c hc ↦ huS c ?_
    rintro rfl
    exact hX (hroot.trans hc).symm
  · obtain ⟨ι, hι, hιr⟩ := exists_embedding_spliceAllNeckTrees U V ιS hH.inr
      (fun b j ⟨a, ha⟩ ↦ hH.inr_ne_inl b j (nt a) ha.symm) fun b ↦ by
        rw [hH.root_eq]
        exact hH.inr_ne_inl b _ _
    exact ⟨ι, fun k ↦ (hι k).parent_eq, fun k ↦ (hι k).exists_eq_of_parent_eq_some,
      fun k ↦ (hι k).w_eq, fun k ↦ (hι k).sphere_eq, hιr⟩
  · exact k4 f hf
  · -- Count the spheres without `P`: `T` and the trees `S k` have none, so neither has the sum.
    -- The sum lives in the universe `u`, so count in `ULift ℕ` and come down to `ℕ`; the map
    -- `AddEquiv.ulift` is `ULift.down`, and Mathlib has no lemma for the sum of `ULift.down`.
    have hdown {ι : Type} (s : Finset ι) (g : ι → ULift.{u} ℕ) :
        (∑ i ∈ s, g i).down = ∑ i ∈ s, (g i).down :=
      map_sum AddEquiv.ulift g s
    have h := congrArg ULift.down (k4 (β := ULift.{u} ℕ)
      (fun w ↦ ULift.up (if P w then 0 else 1)) fun m ↦ ULift.ext (by simp [hPc m]))
    simp only [ULift.add_down, hdown, hPu, hPV, ite_true, Finset.sum_const_zero, add_zero] at h
    by_contra hX
    simpa [hX] using Finset.sum_eq_zero_iff.1 h X (Finset.mem_univ X)

end SymplecticGeometry.Floer.Trajectory

end

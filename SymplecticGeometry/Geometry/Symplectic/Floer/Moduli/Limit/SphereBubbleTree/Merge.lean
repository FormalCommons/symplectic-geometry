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

The first result also says where each level of the tree with the children placed comes from: a
level of `T`, a level of some `S k`, or a constant level of a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), either of the points of the children
that meet at one point of a level of `T`, or of the centre of a neck of `T` and the points of the
children that fall into it. The contraction is injective and misses at most the root, so this
account passes to the new tree, as in
`BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
(`BubbleTreeHang/Contract.lean`); only the root of `T` can be lost, and only when `L.w₀` is
constant.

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
  the energies of the trees of these children. Finally, each level of the new tree is a level of
  the given tree, a level of the tree of one of these children, or a constant level of a tree of
  rescaled differences of the points of the children on the component, or of these and the centre
  of a neck, read through `g ν` and the coordinates of the levels of the given tree.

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
* there are trees `SA z` and `SB z` of `L` at its bubbling points, embedded in `T` by `fA z` and
  `fB z` (`SphereBubbleTreeLimit.IsTreeAt`), and readings `Rd c ν` of the points of the sphere
  in the coordinates of each level `c` of `T`, with centres `p c ν`: the affine chart at the
  root, and the level coordinates of `SA z` and `SB z` on their levels;
* `φ` is `φ₁ ∘ ψ₁` for strictly increasing `φ₁` and `ψ₁`;
* the levels of a set `D` of levels of `T` embed into `R` by `ιT` with their spheres `u`, and a
  level of `T` outside `D` is its root, and `L.w₀` is then constant;
* there is a family of trees `P k` of rescaled differences along `ψ₁` (`IsRescalingTree`) of
  points `zP k i`, each of which is the reading `Rd c (φ₁ ν)` of the point `y j (φ₁ ν)` of a
  child `j` at a level `c` of `T`, or a centre `p c (φ₁ ν)`, and the levels of `P k` other
  than its leaves go into `R` by `ιP k`, with constant spheres;
* every level of `R` is `ιT c` for a level `c` of `D`, `ι k j` for a level `j` of some `S k`
  with `k` in `s`, or `ιP k x` for a level `x` of some `P k` that is not a leaf.

So, by `HasSameSpheres.hasSphereSum`, for every function `f` from maps to an additive commutative
monoid that vanishes on constant maps, such as the energy, the sum of `f` over the spheres of `R`
is its sum over the spheres of `T` plus its sums over the spheres of the trees `S k` for `k` in
`s`. For the energy, this identity and `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`
say that the energies of the spheres of `R` add up to `L.totalEnergy`, the energy of `L.w₀` plus
the masses of the bubbling points of both charts of `L`, plus the energies of the spheres of the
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
          ∃ ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R.ι,
          (∀ k : {k // k ∈ s}, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k)) ∧
          ∃ (SA : (z : L.affine.bubblingZ) →
              SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
                (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
            (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
          ∃ (SB : (z : L.atInfty.bubblingZ) →
              SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                (fun ν y ↦ (x ν).sphereMap (a ν).property
                  (g ν (invChart.symm (equivRealProdCLM.symm y))))
                (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
            (fB : ∀ z, (SB z).ι ↪ T.ι),
            (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
              (SB z) (fB z)) ∧
          ∃ (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ),
            (∀ n y, Rd T.root n y = equivRealProdCLM (affineChart y)) ∧
            (∀ z i n y, Rd (fA z i) n y =
              (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
            (∀ z i n y, Rd (fB z i) n y =
              (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
            (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
            (∀ z ν, p (fA z (SA z).root) ν =
              (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
            (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
            (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
              ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
          ∃ φ₁ ψ₁ : ℕ → ℕ, StrictMono φ₁ ∧ StrictMono ψ₁ ∧ φ = φ₁ ∘ ψ₁ ∧
          ∃ (D : Set T.ι) (ιT : D ↪ R.ι),
            (∀ c, c ∉ D → c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧ (∀ c, U (ιT c) = u c) ∧
          ∃ (κP : Type) (wP qP : κP → ℝ × ℝ) (P : ∀ k, BubbleLevelTree (wP k)) (mP : κP → Type)
            (eP : ∀ k, mP k ↪ (P k).ι) (zP : ∀ k, mP k → ℕ → ℝ × ℝ)
            (cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ) (εP : ∀ k, (P k).ι → ℕ → ℝ)
            (ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι),
            (∀ k, (P k).IsRescalingTree (zP k) (qP k) ψ₁ (eP k) (cP k) (εP k)) ∧
            (∀ k i, (∃ c j, zP k i = fun ν ↦ Rd c (φ₁ ν) (y j (φ₁ ν))) ∨
              ∃ c, zP k i = fun ν ↦ p c (φ₁ ν)) ∧
            (∀ k x, ∃ m, U (ιP k x) = fun _ ↦ m) ∧
            ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ι k j = X) ∨ ∃ k x, ιP k x = X := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hTu ↦ ?_⟩
  choose SA fA hA using fun z : L.affine.bubblingZ ↦ hTu.exists_affine z.val z.property
  choose SB fB hB using fun z : L.atInfty.bubblingZ ↦ hTu.exists_atInfty z.val z.property
  obtain ⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, ⟨C⟩⟩ :=
    H hb hab hg hg' hv L hη hL0 T hTu.sphere_root hTu.isAttached hTu.two_le_natCard SA
      (fun z ↦ (hA z).isBalanced) (fun z ↦ (hA z).isAttached) fA
      (fun z ↦ (hA z).isFullSubtreeEmbedding) (fun z ↦ (hA z).parent_root)
      (fun z ↦ (hA z).w_root) SB (fun z ↦ (hB z).isBalanced) (fun z ↦ (hB z).isAttached) fB
      (fun z ↦ (hB z).isFullSubtreeEmbedding) (fun z ↦ (hB z).parent_root)
      (fun z ↦ (hB z).w_root) hTu.w_of_parent_eq_some_root hy
      fun k ↦ (hV k).toIsStableAttached
  -- Smoothness and pseudoholomorphy hold for constant maps, so they pass to the new tree.
  have hQ := C.forall_sphere (Q := fun w ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧ IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J L.b₀) w)
    (fun m ↦ ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩)
    (fun c ↦ ⟨hTu.contMDiff c, hTu.isPseudoholomorphic c⟩)
    fun k j ↦ ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
  -- Name the fields of `C`; unlike `obtain`, `cases` keeps `hQ`, which is stated through `C`.
  cases C
  rename_i φ hφ s t hst hinf l q _ nt mt _ _ _ ψ hψ R U ιT ιS hH _ P eP cP εP ιP hP Rn en cn εn
    hleaf hRn hroot hatt hstab hι hιr hcov hsame
  -- The embeddings of the children's trees into the tree with the children placed.
  let ι (k : {k // k ∈ s ∨ k ∈ t}) := R.spliceAllNeckTreesEmbedding (ιT ∘ nt) hleaf S ιS k
  set W := replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ nt)) _ _ ↦ U r ∞)
    (fun a : t ↦ V a) with hW
  -- The root sphere of the tree with the children placed is `L.w₀`.
  have hW0 : W (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root = L.w₀ := by
    rw [hroot, hW, replaceLeavesSphere_spliceAllNeckTreesInl, hH.inl.sphere_eq, hTu.sphere_root]
  -- The non-constant spheres, with the children of `s ∪ t`.
  have hsameF := hsame.trans ((hasSameSpheres_sumElim_assoc _ _ _).trans
    (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_union V hst)))
  have hinf' (k : κ) (hk : k ∉ s ∪ t) : Tendsto (fun ν ↦ y k ((φ ∘ ψ) ν)) atTop (𝓝 ∞) :=
    (hinf k (Finset.notMem_union.1 hk).1 (Finset.notMem_union.1 hk).2).comp hψ.tendsto_atTop
  -- The children of `s ∪ t`, as they index the embeddings above.
  let mem (k : {k // k ∈ s ∪ t}) : {k // k ∈ s ∨ k ∈ t} := ⟨k, Finset.mem_union.1 k.property⟩
  -- Only the image of the root of `T` is the root of the tree with the children placed.
  have hinl (r : R.ι) (hr : r ≠ ιT T.root) :
      R.spliceAllNeckTreesInl (ιT ∘ nt) hleaf (fun a : t ↦ S a) r ≠
        (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root :=
    spliceAllNeckTreesInl_ne_root (hH.root_eq ▸ hr)
  -- The constant levels of the trees `P k` have a parent in `R`, so they are not its root.
  have hPr (k) (x : {x // x ∉ range (eP k)}) : ιP k x ≠ ιT T.root := fun h ↦
    (hP k).2.parent_ne_none (hP k).1.parent_ne_some_apply x (by rw [h, ← hH.root_eq, parent_root])
  -- Where each level comes from, carried along an injection `f` that misses at most the root.
  have key (R' : BubbleLevelTree 0) (f : R'.ι → _) (hf : Injective f)
      (hrange : ∀ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root →
        X ∈ range f)
      (hr : (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root ∈ range f ∨
        ∀ z z', L.w₀ z = L.w₀ z')
      (ι' : ∀ k : {k // k ∈ s ∪ t}, (S k).ι ↪ R'.ι) (hι' : ∀ k j, f (ι' k j) = ι (mem k) j) :
      ∃ (D : Set T.ι) (ιT' : D ↪ R'.ι),
        (∀ c, c ∉ D → c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧ (∀ c, W (f (ιT' c)) = u c) ∧
      ∃ (κP : Type) (wP qP : κP → ℝ × ℝ) (P : ∀ k, BubbleLevelTree (wP k)) (mP : κP → Type)
        (eP : ∀ k, mP k ↪ (P k).ι) (zP : ∀ k, mP k → ℕ → ℝ × ℝ)
        (cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ) (εP : ∀ k, (P k).ι → ℕ → ℝ)
        (ιP : ∀ k, {x // x ∉ range (eP k)} → R'.ι),
        (∀ k, (P k).IsRescalingTree (zP k) (qP k) ψ (eP k) (cP k) (εP k)) ∧
        (∀ k i, (∃ c j, zP k i = fun ν ↦ Rd c (φ ν) (y j (φ ν))) ∨
          ∃ c, zP k i = fun ν ↦ p c (φ ν)) ∧
        (∀ k x, ∃ m, W (f (ιP k x)) = fun _ ↦ m) ∧
        ∀ X, (∃ c, ιT' c = X) ∨ (∃ k j, ι' k j = X) ∨ ∃ k x, ιP k x = X := by
    -- The levels of `T` whose image is in the range of `f`, and where they go.
    choose fT hfT using fun c : {c // R.spliceAllNeckTreesInl (ιT ∘ nt) hleaf
      (fun a : t ↦ S a) (ιT c) ∈ range f} ↦ mem_range.1 c.property
    have hfT' : Injective fT := fun c c' h ↦ Subtype.ext (ιT.injective
      (spliceAllNeckTreesInl_injective _ _ _ _ (by rw [← hfT, ← hfT, h])))
    choose gP hgP using fun k x ↦ mem_range.1 (hrange _ (hinl _ (hPr k x)))
    choose gN hgN using fun (a : t) (x : {x // x ∉ range (en ⟨ιT (nt a), a, rfl⟩)}) ↦
      mem_range.1 (hrange (R.spliceAllNeckTreesNeck (ιT ∘ nt) hleaf (fun a : t ↦ S a)
        ⟨ιT (nt a), a, rfl⟩ x.val x.property) (by
          rw [hroot]
          exact ne_comm.1 (spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck _ _ _ _ _ _ _ _)))
    refine ⟨{c | R.spliceAllNeckTreesInl (ιT ∘ nt) hleaf (fun a : t ↦ S a) (ιT c) ∈ range f},
      ⟨fT, hfT'⟩, fun c hc ↦ ?_, fun c ↦ ?_,
      {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ⊕ t,
      Sum.elim (fun k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ↦
        k.val.2) fun a ↦ R.w (ιT (nt a)),
      Sum.elim (fun k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ↦
        k.val.2) fun a ↦ T.w (nt a),
      fun | .inl k => P k | .inr a => Rn ⟨ιT (nt a), a, rfl⟩,
      Sum.elim (fun k ↦ {b // l b = k.val.1 ∧ q b = k.val.2})
        fun a ↦ Option {a' // (ιT ∘ nt) a' = ιT (nt a)},
      fun | .inl k => eP k | .inr a => en ⟨ιT (nt a), a, rfl⟩,
      fun | .inl _ => fun b ν ↦ Rd (l b.val) (φ ν) (y b.val (φ ν))
          | .inr a => fun x ν ↦ x.elim (p (nt a) (φ ν)) fun a' ↦ Rd (mt a'.val) (φ ν)
              (y a'.val (φ ν)),
      fun | .inl k => cP k | .inr a => cn ⟨ιT (nt a), a, rfl⟩,
      fun | .inl k => εP k | .inr a => εn ⟨ιT (nt a), a, rfl⟩,
      fun | .inl k => gP k | .inr a => gN a, ?_, ?_, ?_, fun X ↦ ?_⟩
    · -- A level of `T` whose image is not in the range is the root, and `L.w₀` is constant.
      have hc' : c = T.root :=
        by_contra fun hc' ↦ hc (hrange _ (hinl _ fun e ↦ hc' (ιT.injective e)))
      subst hc'
      refine ⟨rfl, hr.resolve_left fun h ↦ hc ?_⟩
      rw [mem_ofPred_eq, ← hroot]
      exact h
    · simp only [Embedding.coeFn_mk, hfT, hW, replaceLeavesSphere_spliceAllNeckTreesInl,
        hH.inl.sphere_eq]
    · exact fun | .inl k => (hP k).1 | .inr a => hRn a
    · rintro (k | a) i
      · exact .inl ⟨l i.val, i.val, rfl⟩
      · rcases i with _ | a'
        exacts [.inr ⟨nt a, rfl⟩, .inl ⟨mt a'.val, a'.val, rfl⟩]
    · rintro (k | a) x
      · exact ⟨_, (congrArg W (hgP k x)).trans
          ((replaceLeavesSphere_spliceAllNeckTreesInl ..).trans ((hP k).2.sphere_eq x))⟩
      · exact ⟨_, (congrArg W (hgN a x)).trans (replaceLeavesSphere_spliceAllNeckTreesNeck ..)⟩
    · obtain ⟨c, h, -⟩ | ⟨k, j, h, -⟩ | ⟨k, x, h, -⟩ | ⟨a, x, hx, h, -⟩ := hcov (f X)
      · exact .inl ⟨⟨c, X, h.symm⟩, hf ((hfT _).trans h)⟩
      · exact .inr (.inl ⟨⟨k, Finset.mem_union.2 k.property⟩, j,
          hf ((hι' ⟨k, Finset.mem_union.2 k.property⟩ j).trans h)⟩)
      · exact .inr (.inr ⟨.inl k, x, hf ((hgP k x).trans h)⟩)
      · exact .inr (.inr ⟨.inr a, ⟨x, hx⟩, hf ((hgN a ⟨x, hx⟩).trans h)⟩)
  by_cases hne : (∃ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)).root) ∨
      ¬ ∀ z z', L.w₀ z = L.w₀ z'
  · -- Erase the root if it is constant with fewer than two children.
    obtain ⟨T', f, hf, hrange, hrange', hpar, hroot', hw', hatt', hinfty, hstab', hsame'⟩ :=
      exists_root_contraction _ hatt hstab (by rwa [hW0])
    choose ι' hfι hι' using fun k : {k // k ∈ s ∨ k ∈ t} ↦
      exists_embedding_comp_eq hf hrange hpar hw' (hι k) (hιr k)
    -- The root is kept unless its sphere `L.w₀` is constant.
    have hr : _ ∈ range f ∨ ∀ z z', L.w₀ z = L.w₀ z' :=
      or_iff_not_imp_left.2 fun h ↦ by_contra fun hc ↦ h (hrange' fun h' ↦ (hc (hW0 ▸ h')).elim)
    refine ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', T', _, ?_, fun X ↦ (hQ (f X)).1,
      fun X ↦ (hQ (f X)).2, hatt', .inl hstab'.two_le_natCard, fun k ↦ ι' (mem k),
      fun k ↦ hι' (mem k), hsame'.trans hsameF, SA, fA, hA, SB, fB, hB, Rd, p, hR, hRA, hRB, hpA,
      hpA₀, hpB, hpB₀, φ, ψ, hφ, hψ, rfl, key T' f hf hrange hr _ fun k j ↦ hfι (mem k) j⟩
    · -- If the root was erased, its sphere `L.w₀` is constant.
      exact hroot'.imp (fun h ↦ by rw [h, hW0]) fun h ↦ ⟨hW0 ▸ h.2, by rw [hinfty, hW0]⟩
  · -- The tree has a single level, with a constant sphere.
    push Not at hne
    exact ⟨φ ∘ ψ, hφ.comp hψ, s ∪ t, hinf', _, _, .inl hW0, fun X ↦ (hQ X).1,
      fun X ↦ (hQ X).2, hatt, .inr ⟨hne.1, hW0, hne.2⟩, fun k ↦ ι (mem k), fun k ↦ hι (mem k),
      hsameF, SA, fA, hA, SB, fB, hB, Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, φ, ψ, hφ, hψ, rfl,
      key (R.spliceAllNeckTrees (ιT ∘ nt) hleaf (fun a : t ↦ S a)) id injective_id
        (fun X _ ↦ ⟨X, rfl⟩) (.inl ⟨_, rfl⟩) (fun k ↦ ι (mem k)) fun _ _ ↦ rfl⟩

end SymplecticGeometry.Floer.Trajectory

end

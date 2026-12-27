/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
`SymplecticGeometry.Floer.BubbleLevelTree.exists_isAttached_sum_eq_sum_sum` makes them into one
tree, under a constant root level when there are at least two. The tree of `Merge.lean` is left
out when it is a single constant level, on which every function that vanishes on constant maps
sums to `0`. If nothing is then left, the sum of such a function over a tree of spheres of `L`
and over the trees of the children is `0`.

The theorem states only these sums of functions that vanish on constant maps. The energy is one
(`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is `L.totalEnergy`,
the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`).

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero`: along a
  subsequence that depends on a given tree of spheres of `L`, either a stable tree of smooth,
  pseudoholomorphic, attached spheres whose root sphere takes the value `L.w₀ ∞` at `∞`, over
  whose spheres a function vanishing on constant maps sums to its sum over the tree of `L` and
  over the trees of all the children; or that last sum is `0` for every such function.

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
  has at least two children, and such that, for every function `f` on maps `OnePoint ℂ → M`,
  with values in an additive commutative monoid, that vanishes on constant maps, the sum of `f`
  over the spheres `U` is its sum over the spheres `u` plus its sum over the spheres of all the
  trees `S k`;
* for every such `f`, its sum over the spheres `u` plus its sum over the spheres of all the
  trees `S k` is `0`.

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
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsAttached U ∧ U R.root ∞ = L.w₀ ∞ ∧
          (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J L.b₀) (U X)) ∧
          HasSphereSum.{u} U fun f ↦ ∑ c, f (u c) + ∑ k, ∑ j, f (V k j)) ∨
          HasSphereSum.{u} (Sum.elim u fun p : (k : κ) × (S k).ι ↦ V p.1 p.2) fun _ ↦ 0) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV hVr hVS hVs hVJ
    T u hT ↦ ?_⟩
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, -, hTsum⟩ :=
    H hb hab hg hg' hv L hη hL0 hy hV hVr hVS hVs hVJ hT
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
    rw [hVr k]
    refine tendsto_nhds_unique ((hv k).comp hφ.tendsto_atTop) (hlim.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hy k)] with ν hν
    simp only [comp_apply]
    rw [hν, hg', (x (φ ν)).sphereMap_flagPoint_parentDart_of_parent_eq_some (hab k (φ ν))]
  -- The constant maps are smooth and pseudoholomorphic, so these properties pass to a tree each of
  -- whose spheres is constant or a sphere of a family of trees with smooth, pseudoholomorphic
  -- spheres.
  have hregC (m : M) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun _ : OnePoint ℂ ↦ m) ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J L.b₀) (fun _ : OnePoint ℂ ↦ m) :=
    ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩
  -- The sum over the children outside `s`, as a sum over a subtype.
  have hcompl {γ : Type u} [AddCommMonoid γ] (G : κ → γ) :
      ∑ k : {k // k ∉ s}, G k = ∑ k ∈ sᶜ, G k :=
    (Finset.sum_subtype sᶜ (fun _ ↦ Finset.mem_compl) G).symm
  by_cases hex : ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}
  · -- The merged tree is stable: join it with the trees of the children outside `s`.
    let S' : Option {k // k ∉ s} → BubbleLevelTree 0 := fun i ↦ i.elim R fun k ↦ S k
    let V' : ∀ i, (S' i).ι → OnePoint ℂ → M :=
      fun i ↦ @Option.rec _ (fun i ↦ (S' i).ι → OnePoint ℂ → M) U (fun k ↦ V k) i
    obtain ⟨R', U', hroot', hUA', hstab', hUV', hsum'⟩ := exists_isAttached_sum_eq_sum_sum S'
      (V := V') (L.w₀ ∞) (fun i ↦ by cases i with | none => exact hUA | some k => exact hV k)
      (fun i ↦ by cases i with | none => exact hUinf | some k => exact hvinf k k.property)
      (fun i ↦ by cases i with | none => exact hex | some k => exact hVS k)
    have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J L.b₀) (U' X) := by
      obtain h | ⟨i, j, h⟩ := hUV' X <;> rw [h]
      · exact hregC _
      · cases i with
        | none => exact ⟨hUs j, hUJ j⟩
        | some k => exact ⟨hVs k j, hVJ k j⟩
    -- A sum over the spheres of the joined tree splits into the merged tree and the other trees.
    refine ⟨φ, hφ, .inl ⟨R', U', hUA', hroot', hstab', fun X ↦ (hreg' X).1,
      fun X ↦ (hreg' X).2, hasSphereSum_iff.2 fun f hf ↦ ?_⟩⟩
    rw [hsum'.sum_eq f hf, Fintype.sum_option]
    -- `V'` is defined by cases, and reduces to `U` and `V k` on `none` and `some k`.
    change ∑ X, f (U X) + ∑ k : {k // k ∉ s}, ∑ j, f (V k j) = _
    rw [hcompl fun k ↦ ∑ j, f (V k j), hTsum.sum_eq f hf, add_assoc, Finset.sum_add_sum_compl]
  · -- The merged tree is a single constant level, on which these sums vanish.
    obtain ⟨hone, hW, hconst⟩ := hstab.resolve_left hex
    have hU0 : HasSphereSum.{u} U fun _ ↦ 0 := hasSphereSum_iff.2 fun G hG ↦
      Finset.sum_eq_zero fun X _ ↦ by
        rw [hone X, hW, show L.w₀ = fun _ ↦ L.w₀ ∞ from funext fun z ↦ hconst z ∞, hG]
    -- A sum over the spheres `u` and those of all the trees `S k`, written out.
    have hSW {γ : Type u} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ) :
        ∑ x, f (Sum.elim u (fun p : (k : κ) × (S k).ι ↦ V p.1 p.2) x) =
          ∑ c, f (u c) + ∑ k, ∑ j, f (V k j) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma]
    have htot : HasSphereSum.{u} (Sum.elim u fun p : (k : κ) × (S k).ι ↦ V p.1 p.2)
        fun f ↦ ∑ k ∈ sᶜ, ∑ j, f (V k j) := hasSphereSum_iff.2 fun f hf ↦ by
      rw [hSW, ← Finset.sum_add_sum_compl s, ← add_assoc, ← hTsum.sum_eq f hf, hU0.sum_eq f hf,
        zero_add]
    by_cases hne : Nonempty {k // k ∉ s}
    · obtain ⟨R', U', hroot', hUA', hstab', hUV', hsum'⟩ := exists_isAttached_sum_eq_sum_sum
        (fun k : {k // k ∉ s} ↦ S k) (V := fun k ↦ V k) (L.w₀ ∞) (fun k ↦ hV k)
        (fun k ↦ hvinf k k.property) (fun k ↦ hVS k)
      have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J L.b₀) (U' X) := by
        obtain h | ⟨k, j, h⟩ := hUV' X <;> rw [h]
        exacts [hregC _, ⟨hVs k j, hVJ k j⟩]
      exact ⟨φ, hφ, .inl ⟨R', U', hUA', hroot', hstab', fun X ↦ (hreg' X).1,
        fun X ↦ (hreg' X).2,
        hasSphereSum_iff.2 fun f hf ↦ by
          rw [← hSW, htot.sum_eq f hf, hsum'.sum_eq f hf, hcompl fun k ↦ ∑ j, f (V k j)]⟩⟩
    · -- Every child is in `s`, so the total is `0`.
      have hs : sᶜ = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦
        hne ⟨⟨k, Finset.mem_compl.1 hk⟩⟩
      exact ⟨φ, hφ, .inr <| hasSphereSum_iff.2 fun f hf ↦ by
        rw [htot.sum_eq f hf, hs, Finset.sum_empty]⟩

end SymplecticGeometry.Floer.Trajectory

end

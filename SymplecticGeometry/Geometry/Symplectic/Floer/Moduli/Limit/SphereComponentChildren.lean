/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointChildren
import TauCeti.Order.Filter.AtTopBot

/-!
# The children of a sphere component, sorted by the levels and necks of the tree of its limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g` be the limit of
sphere components `a ν` of Floer trajectories `x ν`, read through diffeomorphisms `g ν` of the
Riemann sphere, and `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres `u`, a tree of
`L` with root sphere `L.w₀` that carries, at each bubbling point `z` of the affine chart with
`|z| < L.r` and at each bubbling point `z` of the chart at `∞` with `|z| < L.r⁻¹`, a tree of
spheres embedded in it, as
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`SphereBubbleTree/Graft.lean`) gives.

For a finite family of children `b k ν` of `a ν`, whose values at their node toward `a ν`
converge, this file finds one subsequence along which each child falls in exactly one of these
places of `T`:

* its point on `a ν` tends to `∞`, the node of `a ν` toward its parent;
* its point tends to a point `q` of `ℂ` at which no tree of `T` is grafted, and the limit of its
  values is the value of the root sphere of `T` at `q`;
* its point tends to a bubbling point of the affine chart, and the child is placed in a level or
  a neck of the tree grafted there, as
  `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`
  (`BubblingPointChildren.lean`) says;
* its point tends to a bubbling point of the chart at `∞`, and the child is placed as
  `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z`
  says.

## Proof

The Riemann sphere is compact, so along a first subsequence the points of the finitely many
children converge. A child whose limit is `∞` is in the first case. A child whose limit `q` is a
finite point is, when `|q| ≤ L.r`, either at a bubbling point of the affine chart, or off the
bubbling points of that chart, where the values of `a ν` converge to `L.w₀`
(`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe`, `MovingPoint.lean`); no bubbling point
lies on the circle of radius `L.r`. When `|q| > L.r`, the point `q⁻¹` of the chart at `∞` has
norm less than `L.r⁻¹`, and the same holds there
(`SphereBubbleTree.tendsto_sphereMap_of_tendsto_invChart_symm`). The children at each bubbling
point are placed by the theorems of `BubblingPointChildren.lean`, applied along the first
subsequence (`SphereBubbleTreeLimit.compStrictMono`,
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`); since their conclusions persist along
further subsequences, one subsequence serves for the finitely many bubbling points
(`TauCeti.extraction_forall_mem_finset`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`:
  along one subsequence, each child of a finite family is in one of the four cases above.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The children of a sphere component, sorted by the levels and necks of the tree of its
limit.** Let `σ` be a family of Floer data over the simplex and `e : M → F` an injective `C¹`
map. There is a positive function `δ₀` on the simplex with the following property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and `L` a `SphereBubbleTreeLimit` of these readings with gap `η < δ₀ L.b₀`, such that
`0` is not a bubbling point of the chart at `∞`. Let `T : BubbleLevelTree 0` be a tree with
spheres `u`, the root sphere being `L.w₀`, and for each bubbling point `z` of the affine chart
with `|z| < L.r` let `SA z` be a tree of spheres of the readings at `z`, balanced for `η`,
attached, whose root sphere takes at `∞` the value of `L.w₀` at `z`, with a map `fA z` from its
levels to those of `T` that sends its root to a level found at `z`, keeps the points of the other
levels and the parent relation, and carries its spheres to those of `T`; and let `SB z`, `fB z`
be the same at the bubbling points `z` of the chart at `∞` with `|z| < L.r⁻¹`, the root of
`SB z` being sent to a level found at the point `1 / z` of the affine chart. This is what
`SphereBubbleTreeLimit.exists_bubbleLevelTree` gives. Let `b k ν`, for `k` in a finite type, be
children of `a ν`, read through `g' k ν` with their node toward `a ν` at `∞`, whose values there
tend to `v k`, and let `y k ν` be the point of `b k ν` on `a ν`, read through `g ν`, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds:

* `y k` tends to `∞`;
* `y k` tends to a point `q` of `ℂ` at which no level of `T` is grafted on its root, and `v k`
  is the value of the root sphere of `T` at `q`;
* `y k` tends to a bubbling point `z` of the affine chart, and, read in the affine chart, is
  placed in `SA z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`;
* `y k` tends to the point of a bubbling point `z` of the chart at `∞`, and, read in that chart,
  is placed in `SB z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z`. -/
theorem exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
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
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ →
      ∀ (SA : (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.1) (fun _ ↦ 0) (fun _ ↦ 1) z.1 (L.affine.m z.1)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      (∀ z, (SA z).sphere (SA z).root ∞ = L.w₀ (equivRealProdCLM.symm z.1)) →
      ∀ (fA : ∀ z, (SA z).ι → T.ι), (∀ z, T.w (fA z (SA z).root) = z.1) →
      (∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j) →
      (∀ z i j, (SA z).parent j = Option.some i → T.parent (fA z j) = Option.some (fA z i)) →
      (∀ z j, u (fA z j) = (SA z).sphere j) →
      ∀ (SB : (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.1) (fun _ ↦ 0) (fun _ ↦ 1) z.1 (L.atInfty.m z.1)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      (∀ z, (SB z).sphere (SB z).root ∞ = L.w₀ (invChart.symm (equivRealProdCLM.symm z.1))) →
      ∀ (fB : ∀ z, (SB z).ι → T.ι),
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.1)⁻¹) →
      (∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) →
      (∀ z i j, (SB z).parent j = Option.some i → T.parent (fB z j) = Option.some (fB z i)) →
      (∀ z j, u (fB z j) = (SB z).sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
        (∃ q : ℂ, (∀ z, T.w (fA z (SA z).root) ≠ equivRealProdCLM q) ∧
          (∀ z, T.w (fB z (SB z).root) ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v k = u T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (equivRealProdCLM.symm z.1 : OnePoint ℂ)) ∧
          ((∃ i, ∃ q ∉ (SA z).Z i, Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 q) ∧
            v k = u (fA z i) (equivRealProdCLM.symm q)) ∨
          (Tendsto (fun n ↦ (SA z).s (SA z).root (φ n) +
              (SA z).ε (SA z).root (φ n) • (SA z).s' (SA z).root (φ n)) atTop (𝓝 z.1) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord (SA z).root (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u T.root (equivRealProdCLM.symm z.1) ∧ v k = u (fA z (SA z).root) ∞) ∨
          ∃ i j, (SA z).parent j = Option.some i ∧ T.parent (fA z j) = Option.some (fA z i) ∧
            T.w (fA z j) = (SA z).w j ∧
            Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ (SA z).s' j (φ n)) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord j (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fA z i) (equivRealProdCLM.symm ((SA z).w j)) ∧ v k = u (fA z j) ∞)) ∨
        ∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z.1))) ∧
          ((∃ i, ∃ q ∉ (SB z).Z i, Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 q) ∧
            v k = u (fB z i) (equivRealProdCLM.symm q)) ∨
          (Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
              ((SB z).s (SB z).root (φ n) +
                (SB z).ε (SB z).root (φ n) • (SB z).s' (SB z).root (φ n)))⁻¹) atTop
              (𝓝 (T.w (fB z (SB z).root))) ∧
            Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k (φ n)))) atTop
              (𝓝 (T.w (fB z (SB z).root))) ∧
            Tendsto (fun n ↦ ‖(SB z).levelCoord (SB z).root (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
            v k = u T.root (invChart.symm (equivRealProdCLM.symm z.1)) ∧
            v k = u (fB z (SB z).root) ∞) ∨
          ∃ i j, (SB z).parent j = Option.some i ∧ T.parent (fB z j) = Option.some (fB z i) ∧
            T.w (fB z j) = (SB z).w j ∧
            Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ (SB z).s' j (φ n)) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ ‖(SB z).levelCoord j (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fB z i) (equivRealProdCLM.symm ((SB z).w j)) ∧ v k = u (fB z j) ∞) := by
  classical
  obtain ⟨δA, hδA, hA⟩ := exists_pos_forall_exists_strictMono_level_of_mem_affine_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  obtain ⟨δB, hδB, hB⟩ := exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨fun b ↦ min (δA b) (δB b), fun b ↦ lt_min (hδA b) (hδB b), fun x a κ _ b hab g hg g'
    hg' v hv δ η L hη hL0 T u hu SA hSAb hSAa hSAr fA hfAr hfAw hfAp hfAu SB hSBb hSBa hSBr fB
    hfBr hfBw hfBp hfBu y hy ↦ ?_⟩
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  -- The values of `a` at the point of a child converge to the limit of the child.
  have hva (k : κ) : Tendsto (fun ν ↦ (x ν).sphereMap (a ν).property (g ν (y k ν))) atTop
      (𝓝 (v k)) :=
    (hv k).congr' <| (hy k).mono fun ν hν ↦ by
      -- Both values are those of `x ν` at the node joining `a ν` and `b k ν`.
      dsimp only
      rw [hg', hν, PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some _ (hab k ν)]
  -- Along a first subsequence, the points of the children converge in the Riemann sphere.
  obtain ⟨ℓ, -, ψ₀, hψ₀, hℓ⟩ := (isCompact_univ (X := κ → OnePoint ℂ)).tendsto_subseq
    (x := fun ν k ↦ y k ν) fun _ ↦ mem_univ _
  replace hℓ (k : κ) : Tendsto (fun n ↦ y k (ψ₀ n)) atTop (𝓝 (ℓ k)) := tendsto_pi_nhds.1 hℓ k
  -- The places of a child at a bubbling point of each chart, along a subsequence `φ`.
  let CA (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) (k : κ) (φ : ℕ → ℕ) :
      Prop :=
    (∃ i, ∃ q ∉ (SA z).Z i, Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
        (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 q) ∧
      v k = u (fA z i) (equivRealProdCLM.symm q)) ∨
    (Tendsto (fun n ↦ (SA z).s (SA z).root (φ n) +
        (SA z).ε (SA z).root (φ n) • (SA z).s' (SA z).root (φ n)) atTop (𝓝 z.1) ∧
      Tendsto (fun n ↦ ‖(SA z).levelCoord (SA z).root (φ n)
        (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
      v k = u T.root (equivRealProdCLM.symm z.1) ∧ v k = u (fA z (SA z).root) ∞) ∨
    ∃ i j, (SA z).parent j = Option.some i ∧ T.parent (fA z j) = Option.some (fA z i) ∧
      T.w (fA z j) = (SA z).w j ∧
      Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
        (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 ((SA z).w j)) ∧
      Tendsto (fun n ↦ (SA z).s' j (φ n)) atTop (𝓝 ((SA z).w j)) ∧
      Tendsto (fun n ↦ ‖(SA z).levelCoord j (φ n)
        (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
      v k = u (fA z i) (equivRealProdCLM.symm ((SA z).w j)) ∧ v k = u (fA z j) ∞
  let CB (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) (k : κ)
      (φ : ℕ → ℕ) : Prop :=
    (∃ i, ∃ q ∉ (SB z).Z i, Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
        (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 q) ∧
      v k = u (fB z i) (equivRealProdCLM.symm q)) ∨
    (Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root (φ n) +
          (SB z).ε (SB z).root (φ n) • (SB z).s' (SB z).root (φ n)))⁻¹) atTop
        (𝓝 (T.w (fB z (SB z).root))) ∧
      Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k (φ n)))) atTop
        (𝓝 (T.w (fB z (SB z).root))) ∧
      Tendsto (fun n ↦ ‖(SB z).levelCoord (SB z).root (φ n)
        (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
      v k = u T.root (invChart.symm (equivRealProdCLM.symm z.1)) ∧
      v k = u (fB z (SB z).root) ∞) ∨
    ∃ i j, (SB z).parent j = Option.some i ∧ T.parent (fB z j) = Option.some (fB z i) ∧
      T.w (fB z j) = (SB z).w j ∧
      Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
        (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 ((SB z).w j)) ∧
      Tendsto (fun n ↦ (SB z).s' j (φ n)) atTop (𝓝 ((SB z).w j)) ∧
      Tendsto (fun n ↦ ‖(SB z).levelCoord j (φ n)
        (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
      v k = u (fB z i) (equivRealProdCLM.symm ((SB z).w j)) ∧ v k = u (fB z j) ∞
  -- These places persist along further subsequences.
  have monoA (z k) (φ χ : ℕ → ℕ) (hχ : StrictMono χ) (h : CA z k φ) : CA z k (φ ∘ χ) := by
    have hχ' := hχ.tendsto_atTop
    rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hc, hr, hv₁, hv₂⟩ |
      ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩
    · exact .inl ⟨i, q, hq, hi.comp hχ', hv⟩
    · exact .inr (.inl ⟨hc.comp hχ', hr.comp hχ', hv₁, hv₂⟩)
    · exact .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ', hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)
  have monoB (z k) (φ χ : ℕ → ℕ) (hχ : StrictMono χ) (h : CB z k φ) : CB z k (φ ∘ χ) := by
    have hχ' := hχ.tendsto_atTop
    rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hc, hc', hr, hv₁, hv₂⟩ |
      ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩
    · exact .inl ⟨i, q, hq, hi.comp hχ', hv⟩
    · exact .inr (.inl ⟨hc.comp hχ', hc'.comp hχ', hr.comp hχ', hv₁, hv₂⟩)
    · exact .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ', hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)
  -- The children at a bubbling point of the affine chart, along any subsequence of `ψ₀`.
  have stepA (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) (ψ : ℕ → ℕ)
      (hψ : StrictMono ψ) : ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        ∀ k, ℓ k = (equivRealProdCLM.symm z.1 : OnePoint ℂ) → CA z k (ψ₀ ∘ (ψ ∘ ψ')) := by
    have hφ := hψ₀.comp hψ
    have hP := IsConvergentRoot.comp_strictMono (c₀ := z.1) hφ
    -- The points of these children, in the affine chart.
    have hlim (k : {k // ℓ k = (equivRealProdCLM.symm z.1 : OnePoint ℂ)}) :
        Tendsto (fun n ↦ y k.1 ((ψ₀ ∘ ψ) n)) atTop
          (𝓝 (equivRealProdCLM.symm z.1 : OnePoint ℂ)) :=
      by simpa only [k.2, Function.comp_def] using (hℓ k.1).comp hψ.tendsto_atTop
    have hyz (k : {k // ℓ k = (equivRealProdCLM.symm z.1 : OnePoint ℂ)}) :
        Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k.1 ((ψ₀ ∘ ψ) n)))) atTop (𝓝 z.1) := by
      have h := (equivRealProdCLM.continuous.tendsto _).comp
        ((affineChart.continuousAt (x := (equivRealProdCLM.symm z.1 : OnePoint ℂ))
          (by simp [affineChart_source])).tendsto.comp (hlim k))
      simpa only [Function.comp_def, affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]
        using h
    have hy' (k : {k // ℓ k = (equivRealProdCLM.symm z.1 : OnePoint ℂ)}) :
        ∀ᶠ ν in atTop, g ((ψ₀ ∘ ψ) ν) (equivRealProdCLM.symm
          (equivRealProdCLM (affineChart (y k.1 ((ψ₀ ∘ ψ) ν))))) =
          (x ((ψ₀ ∘ ψ) ν)).domain.flagPointToward (a ((ψ₀ ∘ ψ) ν)) (b k.1 ((ψ₀ ∘ ψ) ν)) := by
      filter_upwards [hφ.tendsto_atTop.eventually (hy k.1), (hlim k).eventually_ne
        (coe_ne_infty _)] with ν hν hne
      rw [ContinuousLinearEquiv.symm_apply_apply, coe_affineChart_of_ne_infty hne, hν]
    obtain ⟨ψ', hψ', H⟩ := hA (x := fun ν ↦ x ((ψ₀ ∘ ψ) ν)) (a := fun ν ↦ a ((ψ₀ ∘ ψ) ν))
      (κ := {k // ℓ k = (equivRealProdCLM.symm z.1 : OnePoint ℂ)})
      (b := fun k ν ↦ b k.1 ((ψ₀ ∘ ψ) ν)) (fun k ν ↦ hab k.1 _) (fun ν ↦ hg _)
      (g' := fun k ν ↦ g' k.1 ((ψ₀ ∘ ψ) ν)) (fun k ν ↦ hg' k.1 _)
      (v := fun k ↦ v k.1) (fun k ↦ (hv k.1).comp hφ.tendsto_atTop) (L.compStrictMono hφ)
      (hη.trans_le (min_le_left _ _)) z.2.1 z.2.2 T hu ((SA z).compStrictMono hφ hP)
      (((SA z).isBalanced_compStrictMono_iff hφ hP).2 (hSAb z))
      (((SA z).isAttached_compStrictMono_iff hφ hP).2 (hSAa z)) (hSAr z) (f := fA z) (hfAw z)
      (hfAp z) (hfAu z) hyz hy'
    refine ⟨ψ', hψ', fun k hk ↦ ?_⟩
    have H := H ⟨k, hk⟩
    -- Along `ψ₀ ∘ ψ`, the readings at the levels of `SA z` are those of the tree read along it.
    simp only [CA, SmoothTwoForm.BubbleTreeLevels.levelCoord_def] at H ⊢
    exact H
  -- The children at a bubbling point of the chart at `∞`, along any subsequence of `ψ₀`.
  have stepB (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) (ψ : ℕ → ℕ)
      (hψ : StrictMono ψ) : ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        ∀ k, ℓ k = invChart.symm (equivRealProdCLM.symm z.1) → CB z k (ψ₀ ∘ (ψ ∘ ψ')) := by
    have hφ := hψ₀.comp hψ
    have hP := IsConvergentRoot.comp_strictMono (c₀ := z.1) hφ
    have hz₀ : equivRealProdCLM.symm z.1 ≠ 0 := fun h ↦ hL0 <| by
      simpa [show z.1 = 0 from equivRealProdCLM.symm.injective (by simpa using h)] using z.2.1
    have hsrc : invChart.symm (equivRealProdCLM.symm z.1) ∈ (invChart (𝕜 := ℂ)).source :=
      invChart.map_target (by simp [invChart_target])
    -- The points of these children, in the chart at `∞`.
    have hlim (k : {k // ℓ k = invChart.symm (equivRealProdCLM.symm z.1)}) :
        Tendsto (fun n ↦ y k.1 ((ψ₀ ∘ ψ) n)) atTop
          (𝓝 (invChart.symm (equivRealProdCLM.symm z.1))) := by
      simpa only [k.2, Function.comp_def] using (hℓ k.1).comp hψ.tendsto_atTop
    have hyz (k : {k // ℓ k = invChart.symm (equivRealProdCLM.symm z.1)}) :
        Tendsto (fun n ↦ equivRealProdCLM (invChart (y k.1 ((ψ₀ ∘ ψ) n)))) atTop (𝓝 z.1) := by
      have h := (equivRealProdCLM.continuous.tendsto _).comp
        ((invChart.continuousAt hsrc).tendsto.comp (hlim k))
      simpa only [Function.comp_def, invChart.right_inv (by simp [invChart_target] :
        equivRealProdCLM.symm z.1 ∈ (invChart (𝕜 := ℂ)).target),
        ContinuousLinearEquiv.apply_symm_apply] using h
    have hy' (k : {k // ℓ k = invChart.symm (equivRealProdCLM.symm z.1)}) :
        ∀ᶠ ν in atTop, g ((ψ₀ ∘ ψ) ν) (invChart.symm (equivRealProdCLM.symm
          (equivRealProdCLM (invChart (y k.1 ((ψ₀ ∘ ψ) ν)))))) =
          (x ((ψ₀ ∘ ψ) ν)).domain.flagPointToward (a ((ψ₀ ∘ ψ) ν)) (b k.1 ((ψ₀ ∘ ψ) ν)) := by
      filter_upwards [hφ.tendsto_atTop.eventually (hy k.1),
        (hlim k).eventually (invChart.open_source.mem_nhds hsrc)] with ν hν hmem
      rw [ContinuousLinearEquiv.symm_apply_apply, invChart.left_inv hmem, hν]
    obtain ⟨ψ', hψ', H⟩ := hB (x := fun ν ↦ x ((ψ₀ ∘ ψ) ν)) (a := fun ν ↦ a ((ψ₀ ∘ ψ) ν))
      (κ := {k // ℓ k = invChart.symm (equivRealProdCLM.symm z.1)})
      (b := fun k ν ↦ b k.1 ((ψ₀ ∘ ψ) ν)) (fun k ν ↦ hab k.1 _) (fun ν ↦ hg _)
      (g' := fun k ν ↦ g' k.1 ((ψ₀ ∘ ψ) ν)) (fun k ν ↦ hg' k.1 _)
      (v := fun k ↦ v k.1) (fun k ↦ (hv k.1).comp hφ.tendsto_atTop) (L.compStrictMono hφ)
      (hη.trans_le (min_le_right _ _)) z.2.1 hz₀ z.2.2 T hu ((SB z).compStrictMono hφ hP)
      (((SB z).isBalanced_compStrictMono_iff hφ hP).2 (hSBb z))
      (((SB z).isAttached_compStrictMono_iff hφ hP).2 (hSBa z)) (hSBr z) (f := fB z) (hfBr z)
      (hfBw z) (hfBp z) (hfBu z) hyz hy'
    refine ⟨ψ', hψ', fun k hk ↦ ?_⟩
    have H := H ⟨k, hk⟩
    -- As for `stepA`; the inverse of the reading in the chart at `∞` is the affine reading.
    simp only [CB, SmoothTwoForm.BubbleTreeLevels.levelCoord_def,
      ContinuousLinearEquiv.symm_apply_apply, inv_invChart] at H ⊢
    exact H
  -- One subsequence for the finitely many bubbling points of both charts.
  obtain ⟨ψA, hψA, hPA⟩ := extraction_forall_mem_finset
    (s := L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r)
    (P := fun z φ ↦ ∀ hz : z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r, ∀ k,
      ℓ k = (equivRealProdCLM.symm z : OnePoint ℂ) → CA ⟨z, hz⟩ k (ψ₀ ∘ φ))
    (fun z hz ψ hψ ↦ by
      obtain ⟨ψ', hψ', h⟩ := stepA ⟨z, Finset.mem_filter.1 hz⟩ ψ hψ
      exact ⟨ψ', hψ', fun _ k hk ↦ h k hk⟩)
    (fun z _ ψ ψ' hψ' h hz k hk ↦ monoA _ k _ ψ' hψ' (h hz k hk))
  obtain ⟨ψB, hψB, hPB⟩ := extraction_forall_mem_finset
    (s := L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹)
    (P := fun z φ ↦ ∀ hz : z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹, ∀ k,
      ℓ k = invChart.symm (equivRealProdCLM.symm z) → CB ⟨z, hz⟩ k (ψ₀ ∘ (ψA ∘ φ)))
    (fun z hz ψ hψ ↦ by
      obtain ⟨ψ', hψ', h⟩ := stepB ⟨z, Finset.mem_filter.1 hz⟩ (ψA ∘ ψ) (hψA.comp hψ)
      exact ⟨ψ', hψ', fun _ k hk ↦ h k hk⟩)
    (fun z _ ψ ψ' hψ' h hz k hk ↦ monoB _ k _ ψ' hψ' (h hz k hk))
  have hφ : StrictMono (ψ₀ ∘ (ψA ∘ ψB)) := hψ₀.comp (hψA.comp hψB)
  refine ⟨ψ₀ ∘ (ψA ∘ ψB), hφ, fun k ↦ ?_⟩
  have hk : Tendsto (fun n ↦ y k ((ψ₀ ∘ (ψA ∘ ψB)) n)) atTop (𝓝 (ℓ k)) :=
    (hℓ k).comp (hψA.comp hψB).tendsto_atTop
  have hr := L.one_lt_r
  have hr' : L.r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hB0 (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) :
      equivRealProdCLM.symm z.1 ≠ 0 := fun h ↦ hL0 <| by
    simpa [show z.1 = 0 from equivRealProdCLM.symm.injective (by simpa using h)] using z.2.1
  -- Off the bubbling points, the limit of the child is the value of the root sphere.
  have hval {q : ℂ} (h : Tendsto (fun n ↦ (x ((ψ₀ ∘ (ψA ∘ ψB)) n)).sphereMap
      (a ((ψ₀ ∘ (ψA ∘ ψB)) n)).property (g ((ψ₀ ∘ (ψA ∘ ψB)) n) (y k ((ψ₀ ∘ (ψA ∘ ψB)) n))))
      atTop (𝓝 (L.w₀ q))) : v k = u T.root q :=
    hu ▸ tendsto_nhds_unique ((hva k).comp hφ.tendsto_atTop) h
  rcases eq_or_ne (ℓ k) (∞ : OnePoint ℂ) with hinf | hinf
  · exact .inl (hinf ▸ hk)
  obtain ⟨q, hq⟩ := ne_infty_iff_exists.1 hinf
  rw [← hq] at hk
  by_cases hqA : equivRealProdCLM q ∈ L.affine.Z ∧ ‖q‖ < L.r
  · -- At a bubbling point of the affine chart.
    have hz : equivRealProdCLM q ∈ L.affine.Z ∧
        ‖equivRealProdCLM.symm (equivRealProdCLM q)‖ < L.r := by
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    exact .inr (.inr (.inl ⟨⟨_, hz⟩, by rwa [ContinuousLinearEquiv.symm_apply_apply],
      monoA _ k _ ψB hψB (hPA _ (Finset.mem_filter.2 hz) hz k
        (by rw [ContinuousLinearEquiv.symm_apply_apply, hq]))⟩))
  by_cases hqr : ‖q‖ ≤ L.r
  · -- Off the bubbling points of the affine chart, none of which lies on the circle `|q| = L.r`.
    have hqZ : equivRealProdCLM q ∉ L.affine.Z := fun h ↦ hqA ⟨h, hqr.lt_of_ne <| by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using L.affine.norm_ne _ h⟩
    refine .inr (.inl ⟨q, fun z ↦ ?_, fun z ↦ ?_, hk, hval ?_⟩)
    · rw [hfAr]
      exact fun h ↦ hqZ (h ▸ z.2.1)
    · rw [hfBr]
      intro h
      have h' : (equivRealProdCLM.symm z.1)⁻¹ = q := equivRealProdCLM.injective h
      have : L.r < ‖q‖ := by
        rw [← h', norm_inv]
        exact (lt_inv_comm₀ (norm_pos_iff.2 (hB0 z)) (by linarith)).1 z.2.2
      linarith
    · exact (L.compStrictMono hφ).tendsto_sphereMap_of_tendsto_coe hind hk
        (by linarith [L.r_lt_two]) hqZ
  · rw [not_le] at hqr
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hqr
      linarith
    have hqi : invChart.symm q⁻¹ = (q : OnePoint ℂ) := by
      rw [invChart_symm_of_ne_zero (inv_ne_zero hq0), inv_inv]
    have hqn : ‖q⁻¹‖ < L.r⁻¹ := by
      rw [norm_inv]
      exact inv_strictAnti₀ (by linarith) hqr
    by_cases hqB : equivRealProdCLM q⁻¹ ∈ L.atInfty.Z
    · -- At a bubbling point of the chart at `∞`.
      have hz : equivRealProdCLM q⁻¹ ∈ L.atInfty.Z ∧
          ‖equivRealProdCLM.symm (equivRealProdCLM q⁻¹)‖ < L.r⁻¹ :=
        ⟨hqB, by rwa [ContinuousLinearEquiv.symm_apply_apply]⟩
      exact .inr (.inr (.inr ⟨⟨_, hz⟩, by rwa [ContinuousLinearEquiv.symm_apply_apply, hqi],
        hPB _ (Finset.mem_filter.2 hz) hz k
          (by rw [ContinuousLinearEquiv.symm_apply_apply, hqi, hq])⟩))
    · -- Off the bubbling points of the chart at `∞`.
      refine .inr (.inl ⟨q, fun z ↦ ?_, fun z ↦ ?_, hk, hval ?_⟩)
      · rw [hfAr]
        intro h
        have := z.2.2
        rw [h, ContinuousLinearEquiv.symm_apply_apply] at this
        linarith
      · rw [hfBr]
        intro h
        have h' : (equivRealProdCLM.symm z.1)⁻¹ = q := equivRealProdCLM.injective h
        refine hqB ?_
        rw [← h', inv_inv, ContinuousLinearEquiv.apply_symm_apply]
        exact z.2.1
      · have h := (L.compStrictMono hφ).tendsto_sphereMap_of_tendsto_invChart_symm hind
          (hqi.symm ▸ hk) (by linarith) hqB
        rwa [hqi] at h

end SymplecticGeometry.Floer.Trajectory

end

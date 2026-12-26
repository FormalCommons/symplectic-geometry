/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointChildren
import SymplecticGeometry.Topology.Sequences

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
converge, this file finds one subsequence along which each child falls in one of these places of
`T`:

* its point on `a ν` tends to `∞`, the node of `a ν` toward its parent;
* its point tends to a point `q` of `ℂ` that is not the point of any child of the root of `T`,
  and the limit of its values is the value of the root sphere of `T` at `q`;
* its point tends to a bubbling point of the affine chart, and the child is placed in a level or
  a neck of the tree grafted there, as
  `exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z`
  (`BubblingPointChildren.lean`) says;
* its point tends to a bubbling point of the chart at `∞`, and the child is placed as
  `exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z`
  says.

## Proof

The Riemann sphere is compact, so along any subsequence the points of the finitely many children
converge after a further one, and `extraction_forall_of_forall_tendsto`
(`SymplecticGeometry/Topology/Sequences.lean`) reduces the statement to the children whose points
tend to one point `q` along a subsequence `ψ`, since each case persists along further
subsequences. Every point `q` is `∞`, a bubbling point of one of the two charts in its disc, or a
point of `ℂ` off these (`SphereBubbleTreeLimit.eq_infty_or_exists_mem_Z_or_tendsto_sphereMap`,
`MovingPoint.lean`): a
finite point `w` with `|w| ≤ L.r` is read in the affine chart, where no bubbling point lies on the
circle of radius `L.r`, and one with `|w| > L.r` in the chart at `∞`, where `|w⁻¹| < L.r⁻¹`. Off
the bubbling points, the values of `a ν` converge to `L.w₀`
(`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`, `MovingPoint.lean`), and
since every child of the root of `T` sits at a bubbling point, `q` is not the point of one. At a
bubbling point, the children are placed by
`exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z` and
`exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z` (`BubblingPointChildren.lean`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`:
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
levels to those of `T` that keeps the points of the levels other than the root and the parent
relation, and carries its spheres to those of `T`; and let `SB z`, `fB z` be the same at the
bubbling points `z` of the chart at `∞` with `|z| < L.r⁻¹`, the root of `SB z` being sent to a
level found at the point `1 / z` of the affine chart. Every child of the root of `T` is found at
a point `z` of the first kind or `1 / z` for a point `z` of the second. Such data are given by
`SphereBubbleTreeLimit.exists_bubbleLevelTree`. Let `b k ν`, for `k` in a finite type, be
children of `a ν`, read through `g' k ν` with their node toward `a ν` at `∞`, whose values there
tend to `v k`, and let `y k ν` be the point of `b k ν` on `a ν`, read through `g ν`, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds:

* `y k` tends to `∞`;
* `y k` tends to a point `q` of `ℂ` that is not the point of any child of the root of `T`, and
  `v k` is the value of the root sphere of `T` at `q`;
* `y k` tends to a bubbling point `z` of the affine chart, and, read in the affine chart, is
  placed in `SA z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z`;
* `y k` tends to the point of a bubbling point `z` of the chart at `∞`, and, read in that chart,
  is placed in `SB z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z`. -/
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
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      (∀ z, (SA z).sphere (SA z).root ∞ = L.w₀ (equivRealProdCLM.symm z.val)) →
      ∀ (fA : ∀ z, (SA z).ι → T.ι),
      (∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j) →
      (∀ z i j, (SA z).parent j = Option.some i → T.parent (fA z j) = Option.some (fA z i)) →
      (∀ z j, u (fA z j) = (SA z).sphere j) →
      ∀ (SB : (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      (∀ z, (SB z).sphere (SB z).root ∞ = L.w₀ (invChart.symm (equivRealProdCLM.symm z.val))) →
      ∀ (fB : ∀ z, (SB z).ι → T.ι),
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) →
      (∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) →
      (∀ z i j, (SB z).parent j = Option.some i → T.parent (fB z j) = Option.some (fB z i)) →
      (∀ z j, u (fB z j) = (SB z).sphere j) →
      (∀ c, T.parent c = Option.some T.root →
        (∃ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r ∧ T.w c = z) ∨
        ∃ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ ∧
          T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
        (∃ q : ℂ, (∀ c, T.parent c = Option.some T.root → T.w c ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v k = u T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (equivRealProdCLM.symm z.val : OnePoint ℂ)) ∧
          ((∃ i, ∃ q ∉ (SA z).Z i, Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 q) ∧
            v k = u (fA z i) (equivRealProdCLM.symm q)) ∨
          (Tendsto (fun n ↦ (SA z).s (SA z).root (φ n) +
              (SA z).ε (SA z).root (φ n) • (SA z).s' (SA z).root (φ n)) atTop (𝓝 z.val) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord (SA z).root (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u T.root (equivRealProdCLM.symm z.val) ∧ v k = u (fA z (SA z).root) ∞) ∨
          ∃ i j, (SA z).parent j = Option.some i ∧ T.parent (fA z j) = Option.some (fA z i) ∧
            T.w (fA z j) = (SA z).w j ∧
            Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ (SA z).s' j (φ n)) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord j (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fA z i) (equivRealProdCLM.symm ((SA z).w j)) ∧ v k = u (fA z j) ∞)) ∨
        ∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z.val))) ∧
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
            v k = u T.root (invChart.symm (equivRealProdCLM.symm z.val)) ∧
            v k = u (fB z (SB z).root) ∞) ∨
          ∃ i j, (SB z).parent j = Option.some i ∧ T.parent (fB z j) = Option.some (fB z i) ∧
            T.w (fB z j) = (SB z).w j ∧
            Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ (SB z).s' j (φ n)) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ ‖(SB z).levelCoord j (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fB z i) (equivRealProdCLM.symm ((SB z).w j)) ∧ v k = u (fB z j) ∞) := by
  obtain ⟨δA, hδA, hA⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  obtain ⟨δB, hδB, hB⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨fun b ↦ min (δA b) (δB b), fun b ↦ lt_min (hδA b) (hδB b), fun x a κ _ b hab g hg g'
    hg' v hv δ η L hη hL0 T u hu SA hSAb hSAa hSAr fA hfAw hfAp hfAu SB hSBb hSBa hSBr fB
    hfBr hfBw hfBp hfBu hTr y hy ↦ ?_⟩
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  -- The values of `a` at the point of a child converge to the limit of the child.
  have hva (k : κ) : Tendsto (fun ν ↦ (x ν).sphereMap (a ν).property (g ν (y k ν))) atTop
      (𝓝 (v k)) :=
    (hv k).congr' <| (hy k).mono fun ν hν ↦ by
      -- Both values are those of `x ν` at the node joining `a ν` and `b k ν`.
      dsimp only
      rw [hg', hν, PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some _ (hab k ν)]
  refine extraction_forall_of_forall_tendsto (y := y) ?_ fun ψ hψ q ↦ ?_
  · -- Each case persists along further subsequences.
    intro k φ χ hχ h
    have hχ' := hχ.tendsto_atTop
    rcases h with h | ⟨q, hqT, hq, hv'⟩ | ⟨z, hz, ⟨i, q, hq, hi, hv'⟩ | ⟨hc, hr, hv₁, hv₂⟩ |
        ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩⟩ |
      ⟨z, hz, ⟨i, q, hq, hi, hv'⟩ | ⟨hc, hc', hr, hv₁, hv₂⟩ |
        ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩⟩
    · exact .inl (h.comp hχ')
    · exact .inr (.inl ⟨q, hqT, hq.comp hχ', hv'⟩)
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inl ⟨i, q, hq, hi.comp hχ', hv'⟩⟩))
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inr (.inl ⟨hc.comp hχ', hr.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ',
        hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inl ⟨i, q, hq, hi.comp hχ', hv'⟩⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inr (.inl ⟨hc.comp hχ', hc'.comp hχ',
        hr.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ',
        hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)⟩))
  -- The children whose points tend to `q` along `ψ`, by the place of `q`.
  rcases (L.compStrictMono hψ).eq_infty_or_exists_mem_Z_or_tendsto_sphereMap hind hL0 q with
    rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨w, rfl, hwA, hwB, hw⟩
  · exact ⟨id, strictMono_id, fun k hk ↦ .inl hk⟩
  · obtain ⟨ψ', hψ', H⟩ := hA hab hg hg' hv L (hη.trans_le (min_le_left _ _)) hz.1 hz.2 T hu
      (SA ⟨z, hz⟩) (hSAb _) (hSAa _) (hSAr _) (hfAw _) (hfAp _) (hfAu _) hy hψ
    exact ⟨ψ', hψ', fun k hk ↦ .inr (.inr (.inl ⟨⟨z, hz⟩, hk.comp hψ'.tendsto_atTop, H k hk⟩))⟩
  · have hz₀ : equivRealProdCLM.symm z ≠ 0 :=
      equivRealProdCLM.symm.map_ne_zero_iff.2 (ne_of_mem_of_not_mem hz.1 hL0)
    obtain ⟨ψ', hψ', H⟩ := hB hab hg hg' hv L (hη.trans_le (min_le_right _ _)) hz.1 hz₀ hz.2 T
      hu (SB ⟨z, hz⟩) (hSBb _) (hSBa _) (hSBr _) (hfBr _) (hfBw _) (hfBp _) (hfBu _) hy hψ
    exact ⟨ψ', hψ', fun k hk ↦ .inr (.inr (.inr ⟨⟨z, hz⟩, hk.comp hψ'.tendsto_atTop, H k hk⟩))⟩
  · -- Off the bubbling points, the limit of the child is the value of the root sphere.
    -- Every child of the root of `T` sits at a bubbling point, so not at `w`.
    refine ⟨id, strictMono_id, fun k hk ↦ .inr (.inl ⟨w, fun c hc ↦ ?_, hk,
      hu ▸ tendsto_nhds_unique ((hva k).comp hψ.tendsto_atTop) (hw hk)⟩)⟩
    rcases hTr c hc with ⟨z, hz, hzr, hc⟩ | ⟨z, hz, hzr, hc⟩
    exacts [hc ▸ hwA z hz hzr, hc ▸ hwB z hz hzr]

end SymplecticGeometry.Floer.Trajectory

end

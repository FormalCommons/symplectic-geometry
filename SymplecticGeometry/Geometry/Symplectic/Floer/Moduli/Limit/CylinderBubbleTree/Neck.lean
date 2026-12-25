/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Point
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckPoint

/-!
# Points in the necks of the trees of spheres at the bubbling points of trajectory cylinders

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories, with bubbling points `z ∈ Z` of masses `m z`, as in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Sphere`. This file
gives the limits of the values of the `u_k`, along a subsequence `χ`, at moving points that fall
in a neck of a balanced tree of spheres `T` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z`, for
a gap of the tree below a threshold chosen before the subsequence and the tree:

* in the neck between the limit cylinder and the root level, where the points tend to `z` and
  their reading at the root tends to infinity, the values tend to the sphere of the root at `∞`,
  which is also the limit at `z` of the map `v` to which the `u_k` converge off the points over
  `Z`;
* in the neck between a level `a` and a child level `b`, where the reading at `a` tends to the
  point `T.w b` at which `b` is found and the reading at `b` tends to infinity, the values tend to
  the sphere of `a` at `T.w b`.

This is the counterpart for trajectory cylinders of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Neck`, which does the
same for the trees of the readings of a sphere component.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_tendsto_sphere_root_cylinderMap`: the root neck, for a tree of any
  structure `J₀`;
* `exists_pos_forall_tendsto_sphere_of_parent_eq_some_cylinderMap`: the neck between a level and a
  child level, for a tree of a given structure `J₀` at a point of `Z`;
* `exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap`: both, together with the limit
  of `v` at `z`, for the trees of the structures `σ.J (ℓ (z.1))` of the bubble trees of
  `exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`.

## Proof

The proofs adapt those of
`Floer.JHSimplex.exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit` and
`Floer.JHSimplex.exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/Neck.lean`) to the
data of the shifted cylinders: the structures `σ.cylinderJ φ r_k` and the Hamiltonians
`σ.cylinderKt φ r_k` at parameters `r_k` in a compact set `C`, uniform over a closed ball whose
interior holds `Z` (`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`,
`cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap`), as in
the proof of `exists_pos_forall_lt_forall_strictMono_tendsto_nhdsNE_of_isBubbleLevel_cylinderMap`.

The root case applies the library's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/NeckPoint.lean`) to the root level of
the tree, which keeps the mass `m z` up to the gap
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced.unit`), with the bounds on the root neck of
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`, which hold along every
subsequence.

The case between levels applies the library's, in the namespace `TauCeti`,
`SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Point.lean`), which
needs converging parameters. The parameters converge in `C` along a further subsequence of every
subsequence (`IsCompact.tendsto_subseq`); the theorem applies to the tree along it
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), and the limit along the whole
sequence follows (`Filter.tendsto_of_subseq_tendsto`). Its threshold depends on the structure of
the tree; for the structures `σ.J (ℓ (z.1))`, `z ∈ Z`, take a threshold below the finitely many.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **Points in the root neck of a tree of spheres of shifted cylinders tend to the root sphere
at `∞`.** Under the hypotheses of
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`, with `e` an injective `C¹` map,
write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and any structure `J₀`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and the mass `m z`, balanced for `η`. If points `yₖ → z` have readings at the root of `T` that
tend to infinity in norm, then `e (u_{χ k} (yₖ))` tends to `e` of the sphere of the root at
`∞`. -/
theorem exists_pos_forall_tendsto_sphere_root_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄
        (T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)), T.IsBalanced η →
      ∀ ⦃y : ℕ → ℝ × ℝ⦄, Tendsto y atTop (𝓝 z) →
      Tendsto (fun k ↦ ‖T.levelCoord T.root k (y k)‖) atTop atTop →
      Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2))) atTop
        (𝓝 (e (T.sphere T.root ∞))) := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hr', hKt, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  -- The threshold for the points in the neck of a level of the identity rescaling.
  obtain ⟨δ, hδ, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  refine ⟨δ, hδ, fun η hηδ χ hχ z hz J₀ T hT y hy hy' ↦ ?_⟩
  -- The Hamiltonians of the shifted cylinders are those of the data at the parameters `r_{χ k}`,
  -- and the shifted cylinders are smooth solutions of the Floer equation for these data.
  obtain ⟨hK, hu, hfl, -⟩ :=
    cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap φ
      (fun k ↦ hr' (χ k)) 0 S
  -- Points in the neck of a level of the identity rescaling at `z` that keeps the mass of `z` up
  -- to `η` tend to its limit at infinity, by the bounds on the root neck, which hold along every
  -- subsequence.
  have hlev : ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
      m z ≤ a + η → Tendsto (fun k ↦ ‖(ε' k)⁻¹ • (y k - s' k)‖) atTop atTop →
      Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2)))
        atTop (𝓝 (e q')) := by
    intro ε' s' Z' v' q' m' a hl hunit hy''
    obtain ⟨hout, hann, hin⟩ :=
      eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap he.continuous he_inj hZ
        hvper hvint hm hχ hz hl
    rw [← hK] at hl
    exact hneck (p := fun k ↦ r (χ k))
      (u := fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) hl le_rfl
      (.of_forall fun k ↦ hrC (χ k)) isOpen_ball ball_subset_closedBall
      (hS hz) hu hfl (by simpa only [hKt] using hout)
      (by simpa only [hKt] using hann hunit hηδ) (by simpa only [hKt] using hin) hy hy''
  -- The root level of `T` is such a level.
  have hl := T.isBubbleLevel T.root
  rw [T.s_root, T.ε_root, T.w_root] at hl
  rw [T.sphere_infty]
  refine hlev hl (T.mass_root.ge.trans (hT.unit T.root).2) ?_
  simpa only [SmoothTwoForm.BubbleTreeLevels.levelCoord_def, T.s_root, T.ε_root, one_mul,
    one_smul, zero_add] using hy'

/-- **Points in the neck between a level and a child level of a tree of spheres of shifted
cylinders tend to the sphere of the parent level at the point of the child.** Let `e` be an
injective `C¹` map, `x_k` trajectories, `i_k` cylinders of them, `c_k` reals, `Z` a finite set
and `J₀` a structure on `M`, and write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and the structure `J₀`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and any mass, balanced for `η`. Let `a`, `b` be levels with `T.parent b = some a`. If the
readings at `a` of points `yₖ` tend to the point `T.w b` at which `b` is found, and their readings
at `b` tend to infinity in norm, then `e (u_{χ k} (yₖ))` tends to `e` of the sphere of `a` at
`T.w b`, read in the complex coordinate.

The parameters of the data of the shifted cylinders need not converge. -/
theorem exists_pos_forall_tendsto_sphere_of_parent_eq_some_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    (i : (k : ℕ) → Fin ((x k).domain.length + 1)) (c : ℕ → ℝ) (Z : Finset (ℝ × ℝ))
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃m : ℝ⦄ (T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m), T.IsBalanced η →
      ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
      Tendsto (fun k ↦ T.levelCoord a k (y k)) atTop (𝓝 (T.w b)) →
      Tendsto (fun k ↦ ‖T.levelCoord b k (y k)‖) atTop atTop →
      Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2))) atTop
        (𝓝 (e (T.sphere a (equivRealProdCLM.symm (T.w b))))) := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hr', -, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  obtain ⟨δ, hδ, hlim⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric (J₀ := J₀)
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  refine ⟨δ, hδ, fun η hη χ _ z hz m ↦ ?_⟩
  -- The Hamiltonians of the shifted cylinders are those of the data at the parameters `r_{χ k}`.
  rw [← (cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap φ
    (fun k ↦ hr' (χ k)) 0 S).1]
  intro T hT a b hab y hy hy'
  have hP : ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w' : ℝ × ℝ⦄,
      IsConvergentRoot z s ε w' → IsConvergentRoot z (s ∘ ψ) (ε ∘ ψ) w' :=
    fun _ hψ _ _ _ h ↦ h.comp_tendsto hψ.tendsto_atTop
  -- Along a further subsequence of every subsequence, the parameters converge in `C`, and the
  -- theorem for converging parameters applies to the tree along it.
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ₁, -, hψ₁⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨p₀, -, ψ₂, hψ₂, hp₀⟩ := hC.tendsto_subseq fun k ↦ hrC (χ (ns (ψ₁ k)))
  have hψ : StrictMono (ns ∘ ψ₁ ∘ ψ₂) := hψ₁.comp hψ₂
  obtain ⟨-, hu, hfl, hint⟩ :=
    cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap φ
      (fun k ↦ hr' (χ (ns (ψ₁ (ψ₂ k))))) 0 S
  refine ⟨ψ₁ ∘ ψ₂, ?_⟩
  have h := hlim (p := fun k ↦ r (χ (ns (ψ₁ (ψ₂ k))))) hη hp₀
    (.of_forall fun k ↦ hrC _) isOpen_ball ball_subset_closedBall (hS hz) hu hfl hint
    (T.compStrictMono hψ (hP hψ)) ((T.isBalanced_compStrictMono_iff hψ (hP hψ)).2 hT) hab
    (y := y ∘ ns ∘ ψ₁ ∘ ψ₂)
    (by
      simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono,
        SmoothTwoForm.BubbleTreeLevels.compStrictMono_w, comp_def] using
        hy.comp hψ.tendsto_atTop)
    (by
      simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
        SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono, comp_def] using
        hy'.comp hψ.tendsto_atTop)
  simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
    SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
    SmoothTwoForm.BubbleTreeLevels.compStrictMono_w, comp_def] using h

/-- **Points in the necks of the trees of spheres at the bubbling points of shifted cylinders.**
Under the hypotheses of
`exists_pos_forall_lt_forall_strictMono_tendsto_nhdsNE_of_isBubbleLevel_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`, so that the `u_k` converge to `v` at every
point `y` with `(y.1, Int.fract y.2) ∉ Z`. There is `η₁ > 0` with the following property. Let
`η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and the structure `σ.J (ℓ (z.1))`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and the mass `m z`, balanced for `η`, such as the tree of
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`.
Then:

* `v y` tends to the sphere of the root at `∞` as `y → z`, `y ≠ z`;
* points `yₖ → z` whose readings at the root tend to infinity in norm have values
  `e (u_{χ k} (yₖ))` tending to `e` of the sphere of the root at `∞`;
* for levels `a`, `b` with `T.parent b = some a`, points whose readings at `a` tend to `T.w b` and
  whose readings at `b` tend to infinity in norm have values `e (u_{χ k} (yₖ))` tending to `e` of
  the sphere of `a` at `T.w b`, read in the complex coordinate. -/
theorem exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hv : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z), T.IsBalanced η →
      Tendsto v (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)) ∧
      (∀ ⦃y : ℕ → ℝ × ℝ⦄, Tendsto y atTop (𝓝 z) →
        Tendsto (fun k ↦ ‖T.levelCoord T.root k (y k)‖) atTop atTop →
        Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2)))
          atTop (𝓝 (e (T.sphere T.root ∞)))) ∧
      ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
        Tendsto (fun k ↦ T.levelCoord a k (y k)) atTop (𝓝 (T.w b)) →
        Tendsto (fun k ↦ ‖T.levelCoord b k (y k)‖) atTop atTop →
        Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2)))
          atTop (𝓝 (e (T.sphere a (equivRealProdCLM.symm (T.w b))))) := by
  obtain ⟨δv, hδv, hattv⟩ :=
    exists_pos_forall_lt_forall_strictMono_tendsto_nhdsNE_of_isBubbleLevel_cylinderMap he he_inj
      hZ hvper hvint hm hv
  obtain ⟨δr, hδr, hroot⟩ :=
    exists_pos_forall_tendsto_sphere_root_cylinderMap he he_inj hZ hvper hvint hm
  -- The threshold between levels for each of the finitely many frozen structures, and a
  -- threshold below all of them.
  have hpar (z : ℝ × ℝ) :=
    exists_pos_forall_tendsto_sphere_of_parent_eq_some_cylinderMap he he_inj i c Z
      (σ.J (ℓ.curve z.1))
  choose δz hδz hpar using hpar
  obtain ⟨δp, hδpz, hδp⟩ := (((eventually_all_finset Z).2 fun z _ ↦
    nhdsWithin_le_nhds (gt_mem_nhds (hδz z))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨min δv (min δr δp), lt_min hδv (lt_min hδr hδp), fun η hη χ hχ z hz T hT ↦ ?_⟩
  have hηv : η < δv := hη.trans_le (min_le_left _ _)
  have hηr : η < δr := hη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηp : η < δz z :=
    (hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (hδpz z hz)
  refine ⟨?_, hroot hηr hχ hz T hT, hpar z hηp hχ hz T hT⟩
  -- The root of `T` is a level of the identity rescaling that keeps the mass `m z` up to `η`.
  have hl := T.isBubbleLevel T.root
  rw [T.s_root, T.ε_root, T.w_root] at hl
  rw [T.sphere_infty]
  exact hattv hηv hχ hz hl (T.mass_root.ge.trans (hT.unit T.root).2)

end SymplecticGeometry.Floer.Trajectory

end

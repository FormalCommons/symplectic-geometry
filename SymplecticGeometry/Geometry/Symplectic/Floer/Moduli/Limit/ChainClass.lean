/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelEnds
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans

/-!
# The class of cylinders over a chain of levels of a limit of Floer trajectories

Let `x_k` be a sequence of Floer trajectories, and fix a cylinder `i_k` of each. Suppose that it
has a chain of `K + 1` levels: shifts `c_j k`, for `j = 0, …, K`, such that the shifted cylinders
`u_{j,k} (s, t) = x_k.cylinderMap i_k (c_j k + s, t)` converge, locally uniformly through `e`, to
continuous limit cylinders `v j` off the translates of their bubbling points `Z j`. The hypotheses
on the chain are those that a breaking analysis gives:

* consecutive shifts drift apart: `c_{j+1} k - c_j k → +∞`;
* over the neck between the levels `j` and `j + 1`, the loops of `x_k` converge to `γ (j + 1)`
  uniformly in `k`: for every `ε > 0` there is `R` such that, for all large `k`, the loop of `x_k`
  at a height in `[c_j k + R, c_{j+1} k - R]` is `ε`-close to `γ (j + 1)`;
* over the two ends, the loops of `x_k` converge in the same way to `γ 0` below `c_0 k - R` and to
  `γ (K + 1)` above `c_K k + R`.

They imply that the limit `v j` runs from the loop `γ j` to the loop `γ (j + 1)`
(`Limit/LevelEnds.lean`), which defines its class.

With trees of spheres `T j z` at the bubbling points, as for one level, this file shows that for
all large `k` the class of cylinders of the cylinder `i_{χ k}` of `x_{χ k}`, minus the
concatenation `SymplecticGeometry.CylinderClass.chain` of the classes of the `v j`, read between
the end loops by the classes along connecting paths, is minus the sum of the spherical classes of
all the spheres of all the trees, in the second homology of `M`.

## Proof

* Cut the cylinder of `x_k` at heights `b_j k` in the middle of each neck
  (`SymplecticGeometry.exists_monotone_forall_eventually_mem_Icc_of_tendsto_sub`), so that its
  class is the concatenation of the classes of its pieces
  (`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_cast_chain`). The piece `j` holds the
  level `j`: on each band `|s| ≤ R` about `c_j k` it is the cylinder of `x_k` once the necks are
  long (`SymplecticGeometry.cutHeight_add_eq_self`), and beyond `± R` it stays at heights in
  the necks next to the level, or in the ends, where the loops are close to `γ j` and `γ (j + 1)`.
* So the comparison for one level
  (`exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass`, in the
  namespace `SymplecticGeometry.Floer.Trajectory`)
  applies to each piece, translated by `c_j k`: the class of the piece, minus the class of `v j`
  conjugated by the classes along the connecting paths at the two cut loops, is minus the sum of
  the spherical classes of the trees of the level.
* The connecting classes at the inner cut loops cancel in the concatenation
  (`SymplecticGeometry.CylinderClass.chain_trans_trans_symm`), and the differences of the two
  concatenations add up along the chain
  (`SymplecticGeometry.CylinderClass.coe_chain_vsub_chain`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`:
  the class of cylinders over a chain of levels.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace SymplecticGeometry

namespace Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The class of cylinders over a chain of levels.** Let `x_k` be Floer trajectories, `i_k` a
cylinder of each, and `c j k`, for `j = 0, …, K`, the shifts of a chain of `K + 1` levels on it.
For each level `j`, suppose the hypotheses of
`exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass` other than those
on the ends of the pieces and of the limit, for the shifts `c j` and a limit `v j` along the flow
line `ℓ j` with bubbling points `Z j` and energies `m j`. The hypotheses on the chain are these,
which a breaking analysis gives:

* `hc`: consecutive shifts drift apart, `c (j + 1) k - c j k → +∞`;
* `hneck`: over the neck between the levels `j` and `j + 1`, the loops of `x_k` converge to the
  loop `γ (j + 1)` uniformly in `k`: for every `ε > 0` there is `R` such that, for all large `k`,
  `x_k.cylinderMap i_k (s, t)` is `ε`-close to `γ (j + 1) t` for `c j k + R ≤ s ≤ c (j + 1) k - R`,
  measured through `e`;
* `hend₀` and `hend₁`: over the two ends the loops of `x_k` converge in the same way to `γ 0`, for
  `s ≤ c 0 k - R`, and to `γ (K + 1)`, for `s ≥ c K k + R`.

By `tendsto_atBot_prod_nhds_toLoop_of_chain` and `tendsto_atTop_prod_nhds_toLoop_of_chain`, these
imply that `v j` tends to `γ j.castSucc` at `-∞` and to `γ j.succ` at `+∞`, so that it has a class
`CylinderClass.ofAsymptotic` between these two loops.

Let `l` be an equiconnecting map of `M` on `W`. There is `η₁ > 0` with the following property. Let
`η j < η₁` be a gap for each level `j`, `χ` a subsequence, and for each level `j` and each
`z ∈ Z j` let `T j z` be a tree of spheres at `z` along `χ`, as for one level, balanced for
`η j`, whose spheres are attached to each
other, and such that `v j y` tends to the value at `∞` of the root sphere of `T j z` as `y → z`,
`y ≠ z`.

Then for all large `k`, the loops at the two ends of the cylinder `i_{χ k}` of `x_{χ k}` are
`W`-close to `γ 0` and `γ (K + 1)`, and the class of cylinders of that cylinder, minus the class
along the connecting paths from its first end loop to `γ 0`, followed by the concatenation of the
classes of the limits `v j`, followed by the reverse of the class along the connecting paths from
its second end loop to `γ (K + 1)`, is minus the sum of the spherical classes of all the spheres
of all the trees `T j z`, in the second homology of `M`. -/
theorem exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {K : ℕ} {c : Fin (K + 1) → ℕ → ℝ}
    {ℓ : Fin (K + 1) → SimplexFlowLine n} {Z : Fin (K + 1) → Finset (ℝ × ℝ)}
    {v : Fin (K + 1) → ℝ × ℝ → M} {m : Fin (K + 1) → ℝ × ℝ → ℝ}
    (hZ : ∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ j s t, v j (s, t + 1) = v j (s, t))
    (hvint : ∀ j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) (univ ×ˢ Ico 0 1))
    (hm : ∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c j k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c j k + w.1, w.2)) y) atTop
      (𝓝 (m j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y)))
    {γ : Fin (K + 2) → C(AddCircle (1 : ℝ), M)} (hv : ∀ j, Continuous (v j))
    (hconv : ∀ j, TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (i k) (c j k + y.1, y.2))) (fun y ↦ e (v j y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    (hc : ∀ j : Fin K, Tendsto (fun k ↦ c j.succ k - c j.castSucc k) atTop atTop)
    (hneck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
      s ≤ c j.succ k - R → ∀ t : ℝ,
        dist (e ((x k).cylinderMap (i k) (s, t))) (e (γ j.succ.castSucc t)) < ε)
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c 0 k - R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (s, t))) (e (γ 0 t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c (Fin.last K) k + R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (s, t))) (e (γ (Fin.last (K + 1)) t)) < ε)
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : Fin (K + 1) → ℝ⦄, (∀ j, η j < η₁) → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ j, ∀ z : Z j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦
            σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c j (χ k) + w.1, w.2))
          (σ.J ((ℓ j).curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c j (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m j z.val),
      (∀ j z, (T j z).IsBalanced (η j)) → (∀ j z, (T j z).IsAttached (T j z).sphere) →
      (∀ j z, Tendsto (v j) (𝓝[≠] z.val) (𝓝 ((T j z).sphere (T j z).root ∞))) →
      ∀ᶠ k in atTop,
        ∃ (h₀ : ∀ θ, ((x (χ k)).loop (i (χ k)).castSucc θ, γ 0 θ) ∈ W)
          (h₁ : ∀ θ, ((x (χ k)).loop (i (χ k)).succ θ, γ (Fin.last (K + 1)) θ) ∈ W),
          ↑((x (χ k)).cylinderClass (i (χ k)) -ᵥ
              (CylinderClass.ofEquiconnecting h _ _ h₀).trans
                ((CylinderClass.chain γ fun j ↦ CylinderClass.ofAsymptotic (hv j)
                    (fun s ↦ by simpa using (hvper j s 0).symm)
                    (tendsto_atBot_prod_nhds_toLoop_of_chain he.continuous he_inj hconv hc hneck
                      hend₀ j)
                    (tendsto_atTop_prod_nhds_toLoop_of_chain he.continuous he_inj hconv hc hneck
                      hend₁ j)).trans
                  (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
              torusClasses
                (ZerothHomotopy.mk ((x (χ k)).loop (i (χ k)).castSucc))) =
            ((-∑ j, ∑ z : Z j, ∑ q, sphericalClass
                ⟨(T j z).sphere q, ((T j z).contMDiff_sphere q).continuous⟩ :
                sphericalClasses M 1) :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  classical
  -- Each limit runs from the loop below its level to the loop above it.
  have hv₀ := tendsto_atBot_prod_nhds_toLoop_of_chain he.continuous he_inj hconv hc hneck hend₀
  have hv₁ := tendsto_atTop_prod_nhds_toLoop_of_chain he.continuous he_inj hconv hc hneck hend₁
  -- Cut heights in the middle of the necks, increasing for every `k`, and far from the levels
  -- next to them for large `k`.
  obtain ⟨b, hbmono, hfar⟩ := exists_monotone_forall_eventually_mem_Icc_of_tendsto_sub hc
  have hw : ∀ k, Continuous ((x k).cylinderMap (i k)) := fun k ↦ (x k).continuous_cylinderMap _
  have hloop : ∀ k s, (x k).cylinderMap (i k) (s, 0) = (x k).cylinderMap (i k) (s, 1) :=
    fun k s ↦ ((x k).cylinderMap_one _ s).symm
  -- On bounded heights about its level, each piece is the cylinder of `x_k` for large `k`.
  have hUeq : ∀ j : Fin (K + 1), ∀ A, ∀ᶠ k in atTop, ∀ s t, |s| ≤ A →
      (x k).cylinderMap (i k) (cutHeight (b k) j (c j k + s), t) =
        (x k).cylinderMap (i k) (c j k + s, t) := fun j A ↦
    (hfar A).mono fun k hk s t hs ↦ by
      rw [cutHeight_add_eq_self (c := fun j ↦ c j k) hk j hs]
  -- Below its level, each piece stays in the neck below it, or in the lower end.
  have hU₀ : ∀ j : Fin (K + 1), ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ -R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (cutHeight (b k) j (c j k + s), t)))
        (e (γ j.castSucc t)) < ε := by
    intro j ε hε
    obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_le_sub_of_chain hneck hend₀ j hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, hfar R] with k hk hb s hs t
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · exact hk _ ((cutHeight_zero_le _ _).trans (by linarith))
        (fun l hl ↦ absurd hl (Fin.succ_ne_zero l)) t
    · have := cutHeight_succ_mem_Icc (b k) j (hb j) (by linarith : c j.succ k + s ≤ _)
      exact hk _ this.2 (fun l hl ↦ by obtain rfl := Fin.succ_injective _ hl; exact this.1) t
  -- Above its level, each piece stays in the neck above it, or in the upper end.
  have hU₁ : ∀ j : Fin (K + 1), ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (cutHeight (b k) j (c j k + s), t)))
        (e (γ j.succ t)) < ε := by
    intro j ε hε
    obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_add_le_of_chain hneck hend₁ j hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, hfar R] with k hk hb s hs t
    obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · have := cutHeight_castSucc_mem_Icc (hbmono k) j (hb j) (by linarith : _ ≤ c j.castSucc k + s)
      exact hk _ this.1 (fun l hl ↦ by obtain rfl := Fin.castSucc_injective _ hl; exact this.2) t
    · exact hk _ ((by linarith : c (Fin.last K) k + R ≤ _).trans (le_cutHeight_last _ _))
        (fun l hl ↦ absurd hl (Fin.castSucc_ne_last l)) t
  -- The comparison for one level, on each piece.
  choose η₁ hη₁ HH using fun j : Fin (K + 1) ↦
    exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass he he_inj (hZ j)
      (hvper j) (hvint j) (hm j) (hv j) (hv₀ j) (hv₁ j) (hconv j)
      (U := fun k q ↦ (x k).cylinderMap (i k) (cutHeight (b k) j (c j k + q.1), q.2))
      (α₀ := fun k ↦ cutLoops ((x k).loop (i k).castSucc) ((x k).loop (i k).succ) (hw k) (hloop k)
        (b k) j.castSucc)
      (α₁ := fun k ↦ cutLoops ((x k).loop (i k).castSucc) ((x k).loop (i k).succ) (hw k) (hloop k)
        (b k) j.succ)
      (fun k ↦ (hw k).comp
        (f := fun q : ℝ × ℝ ↦ (cutHeight (b k) j (c j k + q.1), q.2)) (by fun_prop))
      (fun k _ _ ↦ (x k).cylinderMap_add_one _ _ _)
      (fun k t ↦ (tendsto_cutHeight_atBot (hw k) (hloop k) ((x k).tendsto_cylinderMap_atBot _)
        (b k) j t).comp ((tendsto_atBot_add_const_left _ (c j k) tendsto_id).prodMap tendsto_id))
      (fun k t ↦ (tendsto_cutHeight_atTop (hw k) (hloop k) ((x k).tendsto_cylinderMap_atTop _)
        (hbmono k) j t).comp
          ((tendsto_atTop_add_const_left _ (c j k) tendsto_id).prodMap tendsto_id))
      (hUeq j) (hU₀ j) (hU₁ j) h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty η₁,
    (Finset.lt_inf'_iff _).2 fun j _ ↦ hη₁ j, fun η hη χ hχ T hTb hTa hTv ↦ ?_⟩
  have hηj : ∀ j, η j < η₁ j := fun j ↦ (hη j).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
  filter_upwards [eventually_all.2 fun j ↦
    HH j (hηj j) hχ (T j) (fun z ↦ hTb j z) (fun z ↦ hTa j z) (fun z ↦ hTv j z)] with k hk
  choose h₀ h₁ hcls using hk
  -- The classes along the connecting paths at the cut loops.
  set L := cutLoops ((x (χ k)).loop (i (χ k)).castSucc) ((x (χ k)).loop (i (χ k)).succ)
    (hw (χ k)) (hloop (χ k)) (b (χ k))
  have hW : ∀ j, ∀ θ, (L j θ, γ j θ) ∈ W := fun j ↦ by
    induction j using Fin.lastCases with
    | last => simpa only [Fin.succ_last] using h₁ (Fin.last K)
    | cast j => exact h₀ j
  set E : ∀ j, CylinderClass (L j) (γ j) := fun j ↦ CylinderClass.ofEquiconnecting h _ _ (hW j)
  have hx₀ : L 0 = (x (χ k)).loop (i (χ k)).castSucc := cutLoops_zero _ _ _
  have hx₁ : L (Fin.last (K + 1)) = (x (χ k)).loop (i (χ k)).succ := cutLoops_last _ _ _
  refine ⟨fun θ ↦ hx₀ ▸ hW 0 θ, fun θ ↦ hx₁ ▸ hW _ θ, ?_⟩
  -- The class of the cylinder is the concatenation of the classes of its pieces.
  rw [PreTrajectory.cylinderClass_def,
    CylinderClass.ofAsymptotic_eq_cast_chain _ _ _ _ (hbmono (χ k)),
    ← CylinderClass.cast_ofEquiconnecting_trans_trans_symm h hx₀ hx₁ _ (hW 0) _ (hW _) _,
    ← CylinderClass.chain_trans_trans_symm _ L _ E, CylinderClass.coe_cast_vsub_cast,
    CylinderClass.coe_chain_vsub_chain]
  -- Each piece is the translate of the piece of the comparison for its level.
  rw [← Finset.sum_neg_distrib, ← AddSubgroup.coe_subtype, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddSubgroup.coe_subtype, ← hcls j]
  congr 2
  rw [← CylinderClass.ofAsymptotic_comp_add _ _ _ _ (c j (χ k))]
  exact CylinderClass.ofAsymptotic_congr _ _ _ _ fun q ↦ by simp only [add_comm]

end Floer.Trajectory

end SymplecticGeometry

end

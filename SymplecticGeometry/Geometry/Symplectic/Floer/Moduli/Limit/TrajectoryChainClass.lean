/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainClass
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.CloseChain
import TauCeti.Geometry.Manifold.LocallyEquiconnected

/-!
# The class of all the cylinders of a sequence of Floer trajectories with chains of levels

Let `x_k` be a sequence of Floer trajectories with the same ends and the same class, all with
`L + 1` cylinders, and suppose that each cylinder `r` carries a chain of `K r + 1` levels, as in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainClass`: shifts `c r j k`, limit
cylinders `v r j` with bubbling points `Z r j`, and loops `γ r j`, with the hypotheses of a
breaking analysis on the necks and the ends of the cylinder. These imply that `v r j` runs from
the loop `γ r j` to the loop `γ r (j + 1)` (`Limit/LevelEnds.lean`), which defines its class. The
last loop of the chain of the cylinder `r` and the first loop of the chain of the
cylinder `r + 1` are one loop `g (r + 1)`; the first loop of the first chain is the loop of the
negative end `γy` of the trajectories, and the last loop of the last chain that of their positive
end `γx`.

With trees of spheres `T r j z` at the bubbling points, this file shows that for all large `k`
the concatenation over the cylinders of `x_{χ k}` of their classes
(`SymplecticGeometry.Floer.PreTrajectory.cylinderClass`), minus the concatenation over the
cylinders `r` of the concatenations of the classes of the limits `v r j`, is minus the sum of the
spherical classes of all the spheres of all the trees, in the second homology of `M`.

## Proof

For each cylinder, the comparison over its chain of levels
(`exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`) gives
the difference between its class and the concatenation of the classes of its limits, conjugated by
the classes along the connecting paths from its end loops to the first and last loops of its
chain. These connecting classes join the loops `(x_k).loop r` and `g r`, so they cancel between
two neighbouring cylinders, and they are trivial at the two ends of the trajectory, where
`(x_k).loop 0 = g 0` and `(x_k).loop (L + 1) = g (L + 1)`
(`SymplecticGeometry.CylinderClass.coe_chain_vsub_cast_chain_cast`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_coe_chain_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`:
  the class of all the cylinders of the trajectories over their chains of levels.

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

/-- **The class of all the cylinders over chains of levels.** Let `x_k` be Floer trajectories
with the same ends `γx`, `γy` and the same class `β`, each with `L + 1` cylinders (`hL`; the
breaking analysis gives this after passing to a subsequence). Read the cylinder `r : Fin (L + 1)`
of `x_k` through `Fin.cast`. On each cylinder `r`, let `c r j`, for `j = 0, …, K r`, be the shifts
of a chain of `K r + 1` levels, with limits `v r j` and loops `γ r j`, satisfying the hypotheses
of `exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass` for that
cylinder (in particular `hc`, `hneck`, `hend₀` and `hend₁` there are hypotheses here, for each
cylinder). By `tendsto_atBot_prod_nhds_toLoop_of_chain` and
`tendsto_atTop_prod_nhds_toLoop_of_chain`, these imply that `v r j` tends to `γ r j.castSucc` at
`-∞` and to `γ r j.succ` at `+∞`, so that it has a class `CylinderClass.ofAsymptotic` between
these two loops. Every cylinder carries at least one level. The chains fit together: the first loop
of the chain of the cylinder `r` is `g r` and its last loop is `g (r + 1)` (`hγ₀`, `hγ₁`), with
`g 0` the loop of `γy` and `g (L + 1)` the loop of `γx` (`hg₀`, `hg₁`).

There is `η₁ > 0` with the following property. Let `η r j < η₁` be gaps, `χ` a subsequence,
and `T r j z` trees of spheres at the points `z ∈ Z r j`
along `χ`, as in the comparison over one chain, balanced for `η r j`, whose spheres are attached
to each other, and with `v r j y` tending to the value at `∞` of the root sphere of `T r j z` as
`y → z`, `y ≠ z`. Then for all large `k`, the concatenation of the classes of all the cylinders of
`x_{χ k}`, minus the concatenation over `r` of the concatenations of the classes of the limits
`v r j` (read between the same end loops), is minus the sum of the spherical classes of all the
spheres of all the trees `T r j z`, in the second homology of `M`. -/
theorem exists_pos_forall_eventually_coe_chain_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    {x : ℕ → Trajectory σ γx γy β} {L : ℕ} (hL : ∀ k, (x k).domain.length = L)
    {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
    {ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n} {Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)}
    {v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M} {m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ}
    (hZ : ∀ r j, (Z r j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t))
    (hvint : ∀ r j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j))
        (univ ×ˢ Ico 0 1))
    (hm : ∀ r j, ∀ z ∈ Z r j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian
            ((x k).flowLine (Fin.cast (congrArg (· + 1) (hL k).symm) r)) (c r j k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
            (c r j k + w.1, w.2)) y) atTop
      (𝓝 (m r j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j) y)))
    {γ : ∀ r, Fin (K r + 2) → C(AddCircle (1 : ℝ), M)} (hv : ∀ r j, Continuous (v r j))
    (hconv : ∀ r j, TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
        (c r j k + y.1, y.2))) (fun y ↦ e (v r j y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z r j})
    (hc : ∀ r, ∀ j : Fin (K r), Tendsto (fun k ↦ c r j.succ k - c r j.castSucc k) atTop atTop)
    (hneck : ∀ r, ∀ j : Fin (K r), ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c r j.castSucc k + R ≤ s →
      s ≤ c r j.succ k - R → ∀ t : ℝ,
        dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
          (e (γ r j.succ.castSucc t)) < ε)
    (hend₀ : ∀ r, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c r 0 k - R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
        (e (γ r 0 t)) < ε)
    (hend₁ : ∀ r, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c r (Fin.last (K r)) k + R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
        (e (γ r (Fin.last (K r + 1)) t)) < ε)
    {g : Fin (L + 2) → C(AddCircle (1 : ℝ), M)} (hγ₀ : ∀ r, γ r 0 = g r.castSucc)
    (hγ₁ : ∀ r, γ r (Fin.last (K r + 1)) = g r.succ) (hg₀ : g 0 = periodicSolutionLoop γy)
    (hg₁ : g (Fin.last (L + 1)) = periodicSolutionLoop γx) :
    ∃ η₁ > 0, ∀ ⦃η : ∀ r, Fin (K r + 1) → ℝ⦄, (∀ r j, η r j < η₁) → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ r j, ∀ z : Z r j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian
            ((x (χ k)).flowLine (Fin.cast (congrArg (· + 1) (hL (χ k)).symm) r))
            (c r j (χ k) + w.1, w.2))
          (σ.J ((ℓ r j).curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (Fin.cast (congrArg (· + 1) (hL (χ k)).symm) r)
            (c r j (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m r j z.val),
      (∀ r j z, (T r j z).IsBalanced (η r j)) → (∀ r j z, (T r j z).IsAttached (T r j z).sphere) →
      (∀ r j z, Tendsto (v r j) (𝓝[≠] z.val) (𝓝 ((T r j z).sphere (T r j z).root ∞))) →
      ∀ᶠ k in atTop,
        ↑(CylinderClass.chain (x (χ k)).loop (x (χ k)).cylinderClass -ᵥ
            (CylinderClass.chain g fun r ↦
                (CylinderClass.chain (γ r) fun j ↦ CylinderClass.ofAsymptotic (hv r j)
                  (fun s ↦ by simpa using (hvper r j s 0).symm)
                  (tendsto_atBot_prod_nhds_toLoop_of_chain he.continuous he_inj (hconv r) (hc r)
                    (hneck r) (hend₀ r) j)
                  (tendsto_atTop_prod_nhds_toLoop_of_chain he.continuous he_inj (hconv r) (hc r)
                    (hneck r) (hend₁ r) j)).cast
                  (hγ₀ r) (hγ₁ r)).cast
              (hg₀.trans (x (χ k)).loop_zero.symm) (hg₁.trans (x (χ k)).loop_last.symm) :
            torusClasses (ZerothHomotopy.mk ((x (χ k)).loop 0))) =
          ((-∑ r, ∑ j, ∑ z : Z r j, ∑ q, sphericalClass
              ⟨(T r j z).sphere q, ((T r j z).contMDiff_sphere q).continuous⟩ :
              sphericalClasses M 1) :
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  classical
  -- An equiconnecting map of `M`, which is Hausdorff since `e` is injective and continuous.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have := Manifold.locallyEquiconnectedSpace I M
  obtain ⟨W, l, h⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := M)
  -- The comparison over the chain of levels of each cylinder.
  choose η₁ hη₁ HH using fun r : Fin (L + 1) ↦
    exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass he he_inj
      (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x)
      (i := fun k ↦ Fin.cast (congrArg (· + 1) (hL k).symm) r)
      (hZ r) (hvper r) (hvint r) (hm r) (hv r) (hconv r) (hc r) (hneck r)
      (hend₀ r) (hend₁ r) h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty η₁,
    (Finset.lt_inf'_iff _).2 fun r _ ↦ hη₁ r, fun η hη χ hχ T hTb hTa hTv ↦ ?_⟩
  have hηr : ∀ r j, η r j < η₁ r := fun r j ↦
    (hη r j).trans_le (Finset.inf'_le _ (Finset.mem_univ r))
  filter_upwards [eventually_all.2 fun r ↦
    HH r (hηr r) hχ (T r) (hTb r) (hTa r) (hTv r)] with k hk
  -- Read the cylinders of `x_{χ k}` through `Fin (L + 1)`, and glue the comparisons of the
  -- cylinders.
  have key : ∀ {D : ℕ} (hD : D = L) (a : Fin (D + 2) → C(AddCircle (1 : ℝ), M))
      (C : ∀ i : Fin (D + 1), CylinderClass (a i.castSucc) (a i.succ))
      (h0 : g 0 = a 0) (h1 : g (Fin.last (L + 1)) = a (Fin.last (D + 1)))
      (Q : ∀ r, CylinderClass (γ r 0) (γ r (Fin.last (K r + 1))))
      (s : Fin (L + 1) → ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)),
      (∀ r, ∃ (h₀ : ∀ θ, (a (Fin.cast (congrArg (· + 1) hD.symm) r).castSucc θ, γ r 0 θ) ∈ W)
        (h₁ : ∀ θ, (a (Fin.cast (congrArg (· + 1) hD.symm) r).succ θ,
          γ r (Fin.last (K r + 1)) θ) ∈ W),
        ↑(C (Fin.cast (congrArg (· + 1) hD.symm) r) -ᵥ
          (CylinderClass.ofEquiconnecting h _ _ h₀).trans
            ((Q r).trans (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
          torusClasses (ZerothHomotopy.mk (a (Fin.cast (congrArg (· + 1) hD.symm) r).castSucc)))
          = s r) →
      ↑(CylinderClass.chain a C -ᵥ
          (CylinderClass.chain g fun r ↦ (Q r).cast (hγ₀ r) (hγ₁ r)).cast h0 h1 :
        torusClasses (ZerothHomotopy.mk (a 0))) = ∑ r, s r := by
    intro D hD a C h0 h1 Q s hs
    subst D
    choose h₀ h₁ hs using hs
    rw [CylinderClass.coe_chain_vsub_cast_chain_cast h a g C Q hγ₀ hγ₁ h₀ h₁]
    exact Finset.sum_congr rfl fun r _ ↦ hs r
  rw [← Finset.sum_neg_distrib, ← AddSubgroup.coe_subtype (sphericalClasses M 1), map_sum]
  simp only [AddSubgroup.coe_subtype]
  exact key (hL (χ k)) _ _ _ _ _ _ hk

end Floer.Trajectory

end SymplecticGeometry

end

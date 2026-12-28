/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import Mathlib.Data.Fintype.BigOperators
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainEnergy

/-!
# The energies of a sequence of trajectories with a chain of levels

Let `x ν` be Floer trajectories with levels `j : Fin N`, the level `j` on the cylinder `c ν j` of
`x ν` at the shift `τ ν j`, whose shifted cylinders converge to limit cylinders `v j` off finite
sets `Z j` of bubbling points with masses `m j`, as in `Limit/ChainEnergy.lean`. Along a
subsequence `ψ`, let the sphere components of `x (ψ ν)` have a fixed combinatorial type, a forest
`Fin k` with parent map `p`, and let the root components be grouped by the level `i a` and the
point `(s₀ a, t₀ a)` at which they fall. If, for each such group, the energies of its components
and of their descendants tend to the sum of numbers `D d`, then the energies of `x (ψ ν)` tend to

`∑ j, (energy of v j over ℝ × [0, 1) + ∑ z ∈ Z j, m j z) + ∑ roots a, ∑ descendants d of a, D d`.

This is the form in which
`Trajectory.exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`) gives the sphere components, with `D d` the total energy of
the limit of the component `d`. The same theorem says that, at a bubbling point `z ∈ Z j`, the
energies of the tree of spheres there add up to `m j z` plus the sum of `D` over the root
components that fall at `z` and their descendants, and, at a point off `Z j`, to that sum alone
(or that sum is `0`). So the limit above is the energy of the limit cylinders over the strip plus
the energies of the spheres of those trees, the right side of
`BubblingLimit.energy_toTrajectory` (`Limit/BubblingLimit/Energy.lean`) once the bubbling limit is
assembled from them.

## Main results

* `SymplecticGeometry.Floer.Trajectory.finsum_sphereEnergy_eq_sum`: the energies of the spheres of
  a trajectory, summed along an enumeration of its sphere components.
* `SymplecticGeometry.Floer.Trajectory.tendsto_energy_of_chain`: the convergence above.

## Proof

The energy of `x (ψ ν)` is the sum of its cylinder energies and its sphere energies
(`Trajectory.energy_def`). The cylinder energies converge by
`Trajectory.tendsto_sum_cylinderEnergy_of_chain` (`Limit/ChainEnergy.lean`). The sphere energies,
read along the enumerations `f ν` of the components, are a sum over the forest `p`, which splits
over its roots (`SymplecticGeometry.sum_eq_sum_parent_eq_none_sum_isAncestor`); `p` has no cycles
since it is carried by `f ν` to the parent map of the components of a trajectory
(`TrajectoryDomain.wellFounded_parent`). The sum over the roots is a finite sum over the groups of
roots that fall at one point of one level, each of which converges by hypothesis.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 and the proof of Theorem 5.3.1, on how the energy passes to the limit.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The sphere energies along an enumeration of the components.** For an equivalence `f`
between a finite type and the components of a trajectory that are not cylinders, the sum of the
energies of the spheres of the trajectory is the sum over `a` of the energies of the spheres
`f a`. -/
theorem finsum_sphereEnergy_eq_sum (x : Trajectory σ γx γy β) {ι : Type*} [Fintype ι]
    (f : ι ≃ {v // v ∉ range x.domain.cylinders}) :
    ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv =
      ∑ a, x.sphereEnergy (f a).property := by
  classical
  simp only [finsum_eq_sum_of_fintype, finsum_eq_dif]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ range x.domain.cylinders),
    Finset.sum_eq_zero fun w _ ↦ dite_eq_right_iff.2 fun h ↦ (h w.property).elim, zero_add,
    ← f.sum_comp]
  exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left (f a).property

variable [I.Boundaryless] [CompactSpace M] [T2Space M]

open Classical in
/-- **The energies of trajectories with a chain of levels converge.** Let `ω` be a closed
two-form on a compact boundaryless Hausdorff manifold, `σ` a family of Floer data over the
`n`-simplex, and `x ν` trajectories of type `(σ, γx, γy, β)` with levels `j : Fin N`, the level
`j` on the cylinder `c ν j` at the shift `τ ν j`, satisfying the hypotheses of
`tendsto_sum_cylinderEnergy_of_chain`: no energy is lost outside the windows of the levels, two
levels on one cylinder drift apart (`hsep`), and on the level `j` the energy densities of the
shifted cylinders converge to that of `v j` off the translates of `Z j ⊆ ℝ × [0, 1)`, with masses
`m j z` at the points of `Z j`.

Let `ψ` be strictly monotone, and `f ν` equivalences between `Fin k` and the sphere components
of `x (ψ ν)` that carry a parent map `p` to the parent map of the components. Let the
components `a` have levels `i a` and points `(s₀ a, t₀ a)`, and `D : Fin k → ℝ` be such that, for
every level `j` and every `z`, the sum over the root components `a` with `i a = j`, `s₀ a = z.1`
and `t₀ a` the class of `z.2` of the energies of `f ν a` and its descendants tends to the sum of
`D` over the same components and their descendants.

Then the energies of `x (ψ ν)` tend to the sum over the levels `j` of the energy of `v j` over
the strip `ℝ × [0, 1)` and of the masses of `Z j`, plus the sum of `D` over all the components,
grouped by their root ancestors.

Everything above is assumed, none of it proved here: the chain of levels, with `hsep`, is what
the construction of the levels (`Limit/Breaking.lean`) is to give, and `ψ`, `f`, `p`, `i`, `s₀`,
`t₀` and `D` are given, with `hD`, by
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`), with `D d` the total energy of the limit of the
component `d`. -/
theorem tendsto_energy_of_chain (hω : ω.IsClosed) (x : ℕ → Trajectory σ γx γy β)
    {N : ℕ} (c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ)
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (x ν).energyOn (fun i ↦ {s | ∀ l, c ν l = i → R < |s - τ ν l|}) < ε)
    (hsep : ∀ j l, j ≠ l → ∀ R, ∀ᶠ ν in atTop, c ν j = c ν l → R < |τ ν j - τ ν l|)
    {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M}
    {m : Fin N → ℝ × ℝ → ℝ}
    (hZ : ∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ j s t, v j (s, t + 1) = v j (s, t))
    (hvint : ∀ j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) (univ ×ˢ Ico 0 1))
    (hm : ∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
          (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop
      (𝓝 (m j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y)))
    (hdens : ∀ j, TendstoLocallyUniformlyOn
      (fun ν ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
        (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {k : ℕ} {p : Fin k → Option (Fin k)}
    (f : ∀ ν, Fin k ≃ {v // v ∉ range (x (ψ ν)).domain.cylinders})
    (hp : ∀ ν a, (x (ψ ν)).domain.parent (f ν a) = (p a).map (f ν))
    (i : Fin k → Fin N) (s₀ : Fin k → ℝ) (t₀ : Fin k → AddCircle (1 : ℝ)) (D : Fin k → ℝ)
    (hD : ∀ j (z : ℝ × ℝ),
      Tendsto (fun ν ↦ ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, (x (ψ ν)).sphereEnergy (f ν d).property) atTop
        (𝓝 (∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, D d))) :
    Tendsto (fun ν ↦ (x (ψ ν)).energy) atTop
      (𝓝 (∑ j, ((∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y) +
            ∑ z ∈ Z j, m j z) +
        ∑ a with p a = none, ∑ d with IsAncestor p a d, D d)) := by
  -- The cylinder energies.
  have hcyl := (tendsto_sum_cylinderEnergy_of_chain hω x c τ hlost hsep hZ hvper hvint hm
    hdens).comp hψ.tendsto_atTop
  -- `p` has no cycles, since `f 0` carries it to the parent map of a trajectory.
  have hwf : WellFounded fun a b : Fin k ↦ p a = some b :=
    Subrelation.wf (fun {a b} h ↦ by simp only [InvImage]; rw [hp, h, Option.map_some])
      (InvImage.wf (f 0) (x (ψ 0)).domain.wellFounded_parent)
  -- The roots, grouped by their level and the point at which they fall.
  set κ : Fin k → Fin N × ℝ × AddCircle (1 : ℝ) := fun a ↦ (i a, s₀ a, t₀ a)
  have hgroup (G : Fin k → ℝ) : ∑ a with p a = none, G a =
      ∑ b ∈ ({a | p a = none} : Finset (Fin k)).image κ,
        ∑ a with p a = none ∧ i a = b.1 ∧ s₀ a = b.2.1 ∧ t₀ a = b.2.2, G a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := κ) fun a ha ↦ Finset.mem_image_of_mem κ ha]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp [κ, Prod.ext_iff]
  -- The sphere energies, root by root.
  have hsph : Tendsto (fun ν ↦ ∑ a with p a = none,
      ∑ d with IsAncestor p a d, (x (ψ ν)).sphereEnergy (f ν d).property) atTop
      (𝓝 (∑ a with p a = none, ∑ d with IsAncestor p a d, D d)) := by
    simp only [hgroup]
    refine tendsto_finsetSum _ fun b _ ↦ ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective b.2.2
    convert hD b.1 (b.2.1, t) using 3 <;> simp [ht]
  refine (hcyl.add hsph).congr fun ν ↦ ?_
  rw [comp_apply, energy_def, finsum_sphereEnergy_eq_sum _ (f ν),
    sum_eq_sum_parent_eq_none_sum_isAncestor hwf]

end SymplecticGeometry.Floer.Trajectory

end

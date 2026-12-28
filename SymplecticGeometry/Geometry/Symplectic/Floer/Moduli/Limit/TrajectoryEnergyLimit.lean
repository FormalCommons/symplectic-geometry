/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Algebra.BigOperators.Finprod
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
the limit of the component `d`. The same theorem gives trees of spheres, `BubbleLevelTree 0`, at
the points of the levels, with energy clauses: at a bubbling point `z ∈ Z j`, the energies of the
spheres of the tree there add up to `m j z` plus the sum of `D` over the root components that
fall at `z` and their descendants; at a point off `Z j`, either to that sum alone, or that sum is
`0` and there need be no tree. Taking those clauses as hypotheses, for trees at the points of
`Z j` and at finitely many points `P j` off `Z j`, outside of which every root component and its
descendants have `D`-sum `0`, the energies of `x (ψ ν)` tend to

`∑ j, (energy of v j over ℝ × [0, 1] + ∑ z ∈ Z j ∪ P j, energies of the spheres of the tree at z)`,

the form of the right side of `BubblingLimit.energy_toTrajectory`
(`Limit/BubblingLimit/Energy.lean`). A root component is placed at the point `(s₀ a, t)` of the
strip `ℝ × [0, 1)`, `t` the representative in `[0, 1)` of `t₀ a`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.tendsto_energy_of_chain`: the convergence of the energies
  to the strip energies, the masses and the sum of `D`.
* `SymplecticGeometry.Floer.Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree`: the
  convergence of the energies to the strip energies and the energies of the trees.

## Proof

The energy of `x (ψ ν)` is the sum of its cylinder energies and its sphere energies
(`Trajectory.energy_def`). The cylinder energies converge by
`Trajectory.tendsto_sum_cylinderEnergy_of_chain` (`Limit/ChainEnergy.lean`). The sphere energies,
read along the enumerations `f ν` of the components
(`finsum_cond_eq_sum_of_equiv`), are a sum over the forest `p`, which splits
over its roots (`SymplecticGeometry.sum_eq_sum_parent_eq_none_sum_isAncestor`); `p` has no cycles
since it is carried by `f ν` to the parent map of the components of a trajectory
(`TrajectoryDomain.wellFounded_parent`). The sum over the roots is a finite sum over the groups of
roots that fall at one point of one level, each of which converges by hypothesis. For the trees,
the roots of a level are grouped by their point of the strip: by the energy clauses, the groups at
the points of `Z j ∪ P j` give the energies of the trees less the masses, and the other roots give
`0`. The strips `ℝ × [0, 1)` and `ℝ × [0, 1]` differ by a null set.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 and the proof of Theorem 5.3.1, on how the energy passes to the limit.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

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
  rw [comp_apply, energy_def, finsum_cond_eq_sum_of_equiv _ (f ν),
    sum_eq_sum_parent_eq_none_sum_isAncestor hwf]

open Classical in
/-- **The energies of trajectories with a chain of levels tend to those of the limit cylinders
and of the trees of spheres.** Take the hypotheses of `tendsto_energy_of_chain`. Let `R j z` be
trees of levels with spheres `U j z`, and `P j` finite sets of points of the strip `ℝ × [0, 1)`
off `Z j`, such that, writing `A j z` for the set of root components `a` with `i a = j`,
`s₀ a = z.1` and `t₀ a` the class of `z.2`, and `G a` for the sum of `D` over `a` and its
descendants:

* at `z ∈ Z j`, the energies of the spheres `U j z`, for the almost complex structure
  `σ.J ((ℓ j).curve z.1)`, add up to `m j z + ∑ a ∈ A j z, G a`;
* at `z ∈ P j`, they add up to `∑ a ∈ A j z, G a`;
* every root component `a` whose point `(s₀ a, t)`, `t` the representative in `[0, 1)` of `t₀ a`,
  lies neither in `Z (i a)` nor in `P (i a)` has `G a = 0`.

Then the energies of `x (ψ ν)` tend to the sum over the levels `j` of the energy of `v j` over
`ℝ × [0, 1]` and of the energies of the spheres of the trees at the points of `Z j ∪ P j`.

The energy clauses are those that
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`) gives, with `D d` the total energy of the limit of the
component `d`: there `P j` is the set of the points `(s₀ a, t)` off `Z j` of the root components
`a` on the level `j` at which it gives a tree, and at the other such points it says that `G a`
is `0`. -/
theorem tendsto_energy_of_chain_of_bubbleLevelTree (hω : ω.IsClosed)
    (x : ℕ → Trajectory σ γx γy β)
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
          ∑ d with IsAncestor p a d, D d)))
    (R : Fin N → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ j z, (R j z).ι → OnePoint ℂ → M)
    (P : Fin N → Finset (ℝ × ℝ))
    (hRZ : ∀ j, ∀ z ∈ Z j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
        OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
      m j z + ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, D d)
    (hP : ∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z j ∧ ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
        OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
      ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, ∑ d with IsAncestor p a d, D d)
    (hroot : ∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (i a) →
      (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) →
      ∑ d with IsAncestor p a d, D d = 0) :
    Tendsto (fun ν ↦ (x (ψ ν)).energy) atTop
      (𝓝 (∑ j, ((∫ y in univ ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y) +
        ∑ z ∈ Z j ∪ P j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ))
            (U j z X)))) := by
  convert tendsto_energy_of_chain hω x c τ hlost hsep hZ hvper hvint hm hdens hψ f hp i s₀ t₀ D hD
    using 2
  set G : Fin k → ℝ := fun a ↦ ∑ d with IsAncestor p a d, D d
  set r : Fin k → ℝ × ℝ := fun a ↦ (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ))
  have hdisj (j : Fin N) : Disjoint (Z j) (P j) :=
    Finset.disjoint_right.2 fun z hz ↦ (hP j z hz).2.1
  -- At a point of the strip, the roots that fall there are those placed there by `r`.
  have hfilt (j : Fin N) (z : ℝ × ℝ) (hz : z ∈ univ ×ˢ Ico (0 : ℝ) 1) :
      Finset.univ.filter (fun a ↦ p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2) =
        (Finset.univ.filter fun a ↦ p a = none ∧ i a = j).filter (r · = z) := by
    have hz2 : z.2 ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hz.2
    refine Finset.ext fun a ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3, by rw [h4, AddCircle.equivIco_coe_of_mem hz2]⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [← h4, AddCircle.coe_equivIco]⟩
  -- On one level, the groups at the points of `Z j ∪ P j` hold every root with `G a ≠ 0`.
  have hlevel (j : Fin N) :
      ∑ z ∈ Z j ∪ P j, ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, G a =
        ∑ a with p a = none ∧ i a = j, G a := by
    have hstrip : ∀ z ∈ Z j ∪ P j, z ∈ univ ×ˢ Ico (0 : ℝ) 1 := fun z hz ↦
      (Finset.mem_union.1 hz).elim (fun h ↦ hZ j h) fun h ↦ (hP j z h).1
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [hfilt j z (hstrip z hz)],
      Finset.sum_fiberwise_eq_sum_filter, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun a ↦ p a = none ∧ i a = j) (r · ∈ Z j ∪ P j),
      Finset.sum_eq_zero (s := Finset.filter (r · ∉ Z j ∪ P j) _), add_zero]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or] at ha
    obtain ⟨⟨h1, rfl⟩, hZa, hPa⟩ := ha
    exact hroot a h1 hZa hPa
  -- Summed over the levels, the roots.
  have hroots : ∑ j, ∑ a with p a = none ∧ i a = j, G a = ∑ a with p a = none, G a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := i) (t := Finset.univ) fun _ _ ↦
      Finset.mem_univ _]
    simp only [Finset.filter_filter]
  have htree (j : Fin N) :
      ∑ z ∈ Z j ∪ P j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
        ∑ z ∈ Z j, m j z + ∑ a with p a = none ∧ i a = j, G a := by
    rw [Finset.sum_union (hdisj j), Finset.sum_congr rfl (hRZ j),
      Finset.sum_congr rfl fun z hz ↦ (hP j z hz).2.2, Finset.sum_add_distrib, add_assoc,
      ← Finset.sum_union (hdisj j), hlevel]
  have hint (j : Fin N) : ∫ y in univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y =
        ∫ y in univ ×ˢ Ico (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y :=
    setIntegral_congr_set (Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc.symm)
  simp only [htree, hint, ← hroots, ← Finset.sum_add_distrib, add_assoc]

end SymplecticGeometry.Floer.Trajectory

end

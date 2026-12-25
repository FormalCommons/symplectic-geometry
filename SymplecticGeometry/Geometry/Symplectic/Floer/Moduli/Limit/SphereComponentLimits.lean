/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereLevel
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Mobius
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Order.Monotone.Subsequence
import TauCeti.Topology.Sequences.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limits of the sphere components of a fixed combinatorial type, along one subsequence

Let `x ν` be stable Floer trajectories of bounded energy on a compact boundaryless manifold with a
closed `ω`, with a chain of levels along them between which no energy is lost.
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_parent_eq_optionMap_attachedIndex_eq`
gives a subsequence along which their sphere components form one forest `Fin k`, with a parent
map `p`, identified with the sphere components of each `x ν` by equivalences `f ν`, each
component on a fixed level with converging attachment coordinates. This file finds, along one
further subsequence, the limit of every component of that forest at once.

For a single component, the limit is that of
`Floer.Trajectory.exists_pos_forall_exists_le_exists_strictMono_bubbleTreeSpheres_sphereMap`:
a smooth pseudoholomorphic limit sphere, its bubbling points in the two charts of the Riemann
sphere with their masses, the convergence of the energy of the component to the energy of the
limit plus the masses, and at each bubbling point a balanced, stable tree of spheres, attached to
each other and to the limit sphere. The predicate
`SymplecticGeometry.Floer.Trajectory.IsSphereBubbleTreeLimit` collects these facts along a
sequence, and they pass to every subsequence
(`SymplecticGeometry.Floer.Trajectory.IsSphereBubbleTreeLimit.comp_strictMono`), the trees by
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`.

## The reparametrizations

A sphere component is read through a Möbius transformation `g ν a` of the Riemann sphere, which is
pseudoholomorphic on both sides
(`SymplecticGeometry.exists_diffeomorphSmul_GL_infty_eq_and_isPseudoholomorphic`), chosen so that
`g ν a ∞` is the point of the component `f ν a` at its node toward its parent, the flag point of
`SymplecticGeometry.Floer.TrajectoryDomain.parentDart`; for a root of the forest, this is the node
toward the cylinder to which it is attached. So, in the reparametrized sphere, the node toward the
parent sits at `∞`. The points of `f ν a` toward the other components, in particular at its nodes
toward its children, are read through `(g ν a).symm`; as `OnePoint ℂ` is compact, they converge
along a subsequence.

## Proof

The components are treated one at a time: the theorem for one component is applied along the
subsequence found for the earlier ones, with a gap of the trees below its threshold, and the
earlier conclusions pass to the new subsequence. As there are finitely many components, one
subsequence serves all (`Finite.exists_strictMono_forall_of_forall_exists_comp`).

Nothing is merged here: a child whose point on its parent tends to a bubbling point of the parent,
or to the limit of the point of a sibling, is recorded as it is; a later step merges such
components.

## Main definitions and results

* `SymplecticGeometry.Floer.Trajectory.IsSphereBubbleTreeLimit`: a sequence of reparametrized
  sphere components converges to a limit sphere with bubbling points, masses and attached trees of
  spheres, with the convergence of the energy.
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_isSphereBubbleTreeLimit`:
  for every gap small enough, a sequence of sphere components has such a limit along a
  subsequence.
* `Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_isSphereBubbleTreeLimit`:
  along one subsequence, the sphere components have a fixed combinatorial type and fixed levels,
  and every one of them, read through the reparametrization above, has such a limit; the points
  toward the other components converge too.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti NodalGluing
open SymplecticGeometry.StableCurve
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F]
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-! ### The limit of one sphere component with its trees of spheres -/

open scoped Classical in
/-- **The limit of a sphere component with its trees of spheres.** For trajectories `x k`,
components `v k` of their domains that are not cylinders, diffeomorphisms `g k` of the Riemann
sphere, a bound `δ` and a gap `η`, write `w_k = (x k).sphereMap (v k).property ∘ g k` and `D_s` for
the Euclidean disc `|z| < s` in the real coordinates `Complex.equivRealProdCLM`. The predicate says
that there are a point `b₀` of the simplex, a radius `r ∈ (1, 2)`, finite sets `Z ⊆ D_2` and
`Z' ⊆ D_2` of bubbling points, none on the circles `|z| = r` and `|z| = r⁻¹` respectively, maps
`v₀`, `v₀'`, `C¹` with integrable energy densities off `Z` and `Z'` on `D_2`, masses `m`, `m'`, at
least `δ` at the points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`, and a smooth sphere `w₀`,
pseudoholomorphic for the complex structure of the Riemann sphere and `σ.J b₀`, whose readings in
the affine chart and in the chart `invChart.symm` at `∞` are `v₀` off `Z` and `v₀'` off `Z'` on
`D_2`, such that:

* the point of the simplex at the attachment point of `v k` tends to `b₀`;
* off `Z`, the affine readings of the `w_k` converge to `v₀` in the sense of
  `SymplecticGeometry.TendstoLocallyC1On`, and their energy densities converge locally uniformly
  to that of `v₀`; likewise in the chart at `∞`, off `Z'`, with `v₀'`;
* every point `z` of `Z` in `D_r` carries the mass `m z`: for small `ε > 0`, the energies of the
  affine readings over `ball z ε` converge to `m z` plus the energy of `v₀` over the punctured
  ball; likewise at the points of `Z'` in `D_{r⁻¹}`, with `m'` and `v₀'`;
* the energies `Trajectory.sphereEnergy` of the `v k` converge to the energy of `w₀` plus the
  masses of the points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`;
* every point `z` of `Z` in `D_r` carries a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` of the
  affine readings of the `w_k`, for the zero Hamiltonians, the structure `σ.J b₀`, the root at `z`
  with centres `0` and scales `1` and the mass `m z`, which is balanced for `η` and stable, whose
  spheres are attached to each other, and whose root sphere takes at `∞` the value `w₀ z`;
  likewise at every point `z` of `Z'` in `D_{r⁻¹}`, for the readings at `∞` and the masses `m'`,
  with the value `w₀ (invChart.symm z)`.

These are the conclusions of
`exists_pos_forall_exists_le_exists_strictMono_bubbleTreeSpheres_sphereMap` along a subsequence. -/
def IsSphereBubbleTreeLimit (e : M → F) (δ η : ℝ) (x : ℕ → Trajectory σ γx γy β)
    (v : ∀ k, {v // v ∉ range (x k).domain.cylinders})
    (g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ) : Prop :=
  ∃ (b₀ : orderPolytope (Fin n)) (r : ℝ) (Z Z' : Finset (ℝ × ℝ)) (v₀ v₀' : ℝ × ℝ → M)
    (m m' : ℝ × ℝ → ℝ) (w₀ : OnePoint ℂ → M),
    1 < r ∧ r < 2 ∧
    ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
    ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
    (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) ∧ (∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹) ∧
    -- The limit sphere and its readings.
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀ ∧
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J b₀) w₀ ∧
    (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      w₀ (equivRealProdCLM.symm y) = v₀ y) ∧
    (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀ (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀)
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀')
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
    (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → δ ≤ m z) ∧
    (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → δ ≤ m' z) ∧
    -- The point of the simplex at the attachment point.
    Tendsto (fun k ↦ ((x k).flowLine
        ((x k).domain.attachedIndex (v k))).curve
      (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1)
      atTop (𝓝 b₀) ∧
    -- The convergence off the bubbling points.
    TendstoLocallyC1On I e
      (fun k y ↦ (x k).sphereMap (v k).property
        ((g k) (equivRealProdCLM.symm y))) v₀
      atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
    TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ (x k).sphereMap (v k).property
          ((g k) (equivRealProdCLM.symm y))))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀) atTop
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
    TendstoLocallyC1On I e
      (fun k y ↦ (x k).sphereMap (v k).property
        ((g k) (invChart.symm (equivRealProdCLM.symm y)))) v₀'
      atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
    TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ (x k).sphereMap (v k).property
          ((g k) (invChart.symm (equivRealProdCLM.symm y)))))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀') atTop
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
    -- The masses and the energy.
    (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (v k).property
              ((g k) (equivRealProdCLM.symm y))) y)
        atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y))) ∧
    (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (v k).property
              ((g k) (invChart.symm (equivRealProdCLM.symm y)))) y)
        atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y))) ∧
    Tendsto (fun k ↦ (x k).sphereEnergy (v k).property) atTop
      (𝓝 (ω.energy (σ.J b₀)
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (complexCurveOrientation ℂ (OnePoint ℂ)) w₀ +
        ((∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
          ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z))) ∧
    -- The trees of spheres at the bubbling points, attached.
    (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
          (fun k y ↦ (x k).sphereMap (v k).property
            ((g k) (equivRealProdCLM.symm y)))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
        T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
        T.sphere T.root ∞ = w₀ (equivRealProdCLM.symm z)) ∧
    (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
          (fun k y ↦ (x k).sphereMap (v k).property
            ((g k) (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
        T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
        T.sphere T.root ∞ = w₀ (invChart.symm (equivRealProdCLM.symm z)))

open scoped Classical in
/-- The definition of `IsSphereBubbleTreeLimit`. -/
theorem isSphereBubbleTreeLimit_iff {e : M → F} {δ η : ℝ} {x : ℕ → Trajectory σ γx γy β}
    {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} :
    IsSphereBubbleTreeLimit e δ η x v g ↔
      ∃ (b₀ : orderPolytope (Fin n)) (r : ℝ) (Z Z' : Finset (ℝ × ℝ)) (v₀ v₀' : ℝ × ℝ → M)
        (m m' : ℝ × ℝ → ℝ) (w₀ : OnePoint ℂ → M),
        1 < r ∧ r < 2 ∧
        ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) ∧ (∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹) ∧
        -- The limit sphere and its readings.
        ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀ ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b₀) w₀ ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          w₀ (equivRealProdCLM.symm y) = v₀ y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀ (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀)
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀')
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → δ ≤ m z) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → δ ≤ m' z) ∧
        -- The point of the simplex at the attachment point.
        Tendsto (fun k ↦ ((x k).flowLine
            ((x k).domain.attachedIndex (v k))).curve
          (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1)
          atTop (𝓝 b₀) ∧
        -- The convergence off the bubbling points.
        TendstoLocallyC1On I e
          (fun k y ↦ (x k).sphereMap (v k).property
            ((g k) (equivRealProdCLM.symm y))) v₀
          atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (v k).property
              ((g k) (equivRealProdCLM.symm y))))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀) atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        TendstoLocallyC1On I e
          (fun k y ↦ (x k).sphereMap (v k).property
            ((g k) (invChart.symm (equivRealProdCLM.symm y)))) v₀'
          atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (v k).property
              ((g k) (invChart.symm (equivRealProdCLM.symm y)))))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀') atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        -- The masses and the energy.
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ (x k).sphereMap (v k).property
                  ((g k) (equivRealProdCLM.symm y))) y)
            atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y))) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ (x k).sphereMap (v k).property
                  ((g k) (invChart.symm (equivRealProdCLM.symm y)))) y)
            atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y))) ∧
        Tendsto (fun k ↦ (x k).sphereEnergy (v k).property) atTop
          (𝓝 (ω.energy (σ.J b₀)
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              (complexCurveOrientation ℂ (OnePoint ℂ)) w₀ +
            ((∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
              ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z))) ∧
        -- The trees of spheres at the bubbling points, attached.
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
          ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
              (fun k y ↦ (x k).sphereMap (v k).property
                ((g k) (equivRealProdCLM.symm y)))
              (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
            T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
            T.sphere T.root ∞ = w₀ (equivRealProdCLM.symm z)) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
          ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
              (fun k y ↦ (x k).sphereMap (v k).property
                ((g k) (invChart.symm (equivRealProdCLM.symm y))))
              (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
            T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
            T.sphere T.root ∞ = w₀ (invChart.symm (equivRealProdCLM.symm z))) :=
  Iff.rfl

/-- The limit of a sphere component with its trees of spheres stays a limit along every
subsequence: the limit sphere, the bubbling points, the masses and the trees are the same, the
trees read along the subsequence (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`). -/
theorem IsSphereBubbleTreeLimit.comp_strictMono {e : M → F} {δ η : ℝ}
    {x : ℕ → Trajectory σ γx γy β} {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (h : IsSphereBubbleTreeLimit e δ η x v g) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    IsSphereBubbleTreeLimit e δ η (fun k ↦ x (χ k)) (fun k ↦ v (χ k)) (fun k ↦ g (χ k)) := by
  obtain ⟨b₀, r, Z, Z', v₀, v₀', m, m', w₀, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol, hw₀,
    hw₀', hv₀, hint, hv₀', hint', hmδ, hmδ', hb, hconv, hdens, hconv', hdens', hm, hm', hlim, hT,
    hT'⟩ := isSphereBubbleTreeLimit_iff.1 h
  have hχt := hχ.tendsto_atTop
  have hP (z : ℝ × ℝ) : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄,
      IsConvergentRoot z s ε w → IsConvergentRoot z (s ∘ χ) (ε ∘ χ) w :=
    fun _ _ _ h ↦ h.comp_tendsto hχt
  refine isSphereBubbleTreeLimit_iff.2 ⟨b₀, r, Z, Z', v₀, v₀', m, m', w₀, hr1, hr2, hZ, hZ', hZr,
    hZr', hw₀C, hw₀hol, hw₀, hw₀', hv₀, hint, hv₀', hint', hmδ, hmδ', hb.comp hχt,
    hconv.comp_tendsto hχt, hdens.comp_tendsto hχt, hconv'.comp_tendsto hχt,
    hdens'.comp_tendsto hχt, fun z hz hzr ↦ (hm z hz hzr).mono fun _ h ↦ h.comp hχt,
    fun z hz hzr ↦ (hm' z hz hzr).mono fun _ h ↦ h.comp hχt, hlim.comp hχt,
    fun z hz hzr ↦ ?_, fun z hz hzr ↦ ?_⟩
  · obtain ⟨T, hTb, hTs, hTa, hTr⟩ := hT z hz hzr
    exact ⟨T.compStrictMono hχ (hP z), (T.isBalanced_compStrictMono_iff hχ (hP z)).2 hTb,
      (T.isStable_compStrictMono_iff hχ (hP z)).2 hTs, hTa, hTr⟩
  · obtain ⟨T, hTb, hTs, hTa, hTr⟩ := hT' z hz hzr
    exact ⟨T.compStrictMono hχ (hP z), (T.isBalanced_compStrictMono_iff hχ (hP z)).2 hTb,
      (T.isStable_compStrictMono_iff hχ (hP z)).2 hTs, hTa, hTr⟩

/-- **The limit of a sphere component, for every gap small enough.** Let `σ` be a family of Floer
data over the `n`-simplex on a compact boundaryless manifold, and `e : M → F` an injective `C¹`
map into a normed space. There is `δ > 0` such that for trajectories `x k` of energy at most `E₀`,
components `v k` of their domains that are not cylinders, diffeomorphisms `g k` of the Riemann
sphere that are pseudoholomorphic for its complex structure, and every `η₀ > 0`, there are a gap
`0 < η ≤ η₀` and a subsequence along which the `v k`, read through the `g k`, have a limit with
trees of spheres balanced for `η` and masses at least `δ`
(`IsSphereBubbleTreeLimit e δ η`). -/
theorem exists_pos_forall_exists_strictMono_isSphereBubbleTreeLimit [I.Boundaryless]
    [CompactSpace M] [NormedSpace ℝ F] (σ : JHSimplex ω n) {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)⦄
      ⦃x : ℕ → Trajectory σ γx γy β⦄ (v : ∀ k, {v // v ∉ range (x k).domain.cylinders})
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄ ⦃E₀ : ℝ⦄,
      (∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k)) →
      (∀ k, (x k).energy ≤ E₀) → ∀ ⦃η₀ : ℝ⦄, 0 < η₀ →
      ∃ η, 0 < η ∧ η ≤ η₀ ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧
        IsSphereBubbleTreeLimit e δ η (fun k ↦ x (χ k)) (fun k ↦ v (χ k)) (fun k ↦ g (χ k)) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_exists_le_exists_strictMono_bubbleTreeSpheres_sphereMap σ he he_inj
  refine ⟨δ, hδ, fun γx γy β x v g E₀ hg hE η₀ hη₀ ↦ ?_⟩
  obtain ⟨b₀, r, Z, Z', v₀, v₀', m, m', w₀, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol, hw₀,
      hw₀', hv₀, hint, hv₀', hint', hmδ, hmδ', η₁, hη₁, htree⟩ :=
    H (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x)
      (v := fun k ↦ (v k).val) (fun k ↦ (v k).property) hg hE
  obtain ⟨χ, hχ, hrest⟩ := htree (lt_min hη₀ hη₁) (min_le_right _ _)
  exact ⟨min η₀ η₁, lt_min hη₀ hη₁, min_le_left _ _, χ, hχ,
    isSphereBubbleTreeLimit_iff.2 ⟨b₀, r, Z, Z', v₀, v₀', m, m', w₀, hr1, hr2, hZ, hZ', hZr, hZr',
      hw₀C, hw₀hol, hw₀, hw₀', hv₀, hint, hv₀', hint', hmδ, hmδ', hrest⟩⟩

/-! ### All the sphere components along one subsequence -/

/-- **The limits of the sphere components of a fixed combinatorial type, along one
subsequence.** Let `ω` be a closed two-form on a compact boundaryless manifold, and `e : M → F` an
injective `C¹` map into a normed space. There is `δ > 0` with the following property.

Let `x ν` be stable trajectories of type `(σ, γx, γy, β)` of energy at most `E₀`, and `L` levels
along them, the level `l` on the cylinder `c ν l` of `x ν` with the shift `τ ν l`, such that no
energy is lost between the levels, as in
`exists_strictMono_parent_eq_optionMap_attachedIndex_eq`, and let `η₀ > 0`. Then there are a
strictly monotone `φ : ℕ → ℕ`, a number `k`, a map `p : Fin k → Option (Fin k)`, equivalences
`f ν` between `Fin k` and the components of the domain of `x (φ ν)` that are not cylinders,
levels `i a`, reals `s₀ a`, points `t₀ a` of the circle, diffeomorphisms `g ν a` of the Riemann
sphere, points `ζ a b` of the Riemann sphere and gaps `η a` such that:

* `f ν` carries `p` to the parent map of the domain of `x (φ ν)`; the component `f ν a` is
  attached to the cylinder `c (φ ν) (i a)`, and the coordinates `(s, t)` of its attachment point
  satisfy `s - τ (φ ν) (i a) → s₀ a` and `t → t₀ a`;
* `g ν a` is pseudoholomorphic for the complex structure of the Riemann sphere and takes `∞` to the
  point of `f ν a` at its node toward its parent (toward its cylinder, for a root);
* for all `a` and `b`, the point of `f ν a` toward `f ν b`, read through `(g ν a).symm`, tends to
  `ζ a b`; for a child `b` of `a`, this is the point where `b` is attached to `a`;
* for every `a`, `0 < η a ≤ η₀`, and the components `f ν a`, read through `g ν a`, have a limit
  sphere with bubbling points, masses at least `δ`, trees of spheres balanced for `η a` and the
  convergence of their energies (`IsSphereBubbleTreeLimit`).

Children whose points tend to a bubbling point of their parent, or to the limit of the point of a
sibling, are not merged. -/
theorem exists_pos_forall_exists_strictMono_parent_eq_isSphereBubbleTreeLimit
    [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] (hω : ω.IsClosed) {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃E₀ : ℝ⦄ (x : ℕ → Trajectory σ γx γy β), (∀ ν, (x ν).IsStable) →
      (∀ ν, (x ν).energy ≤ E₀) → ∀ ⦃L : ℕ⦄ (c : ∀ ν, Fin L → Fin ((x ν).domain.length + 1))
      (τ : ℕ → Fin L → ℝ), (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
        (x ν).energyOn (fun j ↦ {s | ∀ l, c ν l = j → R < |s - τ ν l|}) < ε) →
      ∀ ⦃η₀ : ℝ⦄, 0 < η₀ →
      ∃ (φ : ℕ → ℕ) (k : ℕ) (p : Fin k → Option (Fin k))
        (f : ∀ ν, Fin k ≃ {v // v ∉ range (x (φ ν)).domain.cylinders})
        (i : Fin k → Fin L) (s₀ : Fin k → ℝ) (t₀ : Fin k → AddCircle (1 : ℝ))
        (g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ)
        (ζ : Fin k → Fin k → OnePoint ℂ) (η : Fin k → ℝ), StrictMono φ ∧
        -- The combinatorial type and the levels.
        (∀ ν a, (x (φ ν)).domain.parent (f ν a) = (p a).map (f ν)) ∧
        (∀ a, (∀ ν, (x (φ ν)).domain.attachedIndex (f ν a) = c (φ ν) (i a)) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (φ ν)).domain.attachmentPoint (f ν a))).1 - τ (φ ν) (i a)) atTop (𝓝 (s₀ a)) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (φ ν)).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))) ∧
        -- The reparametrizations: `∞` goes to the node toward the parent.
        (∀ ν a, g ν a ∞ =
            (flagPoint (x (φ ν)).domain.data ((x (φ ν)).domain.parentDart (f ν a))).2 ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν a)) ∧
        -- The points toward the other components, read through the reparametrizations.
        (∀ a b, Tendsto (fun ν ↦ (g ν a).symm
          ((x (φ ν)).domain.flagPointToward (f ν a) (f ν b))) atTop (𝓝 (ζ a b))) ∧
        -- Each component: its limit sphere, bubbling points, masses, energy and trees.
        ∀ a, 0 < η a ∧ η a ≤ η₀ ∧ IsSphereBubbleTreeLimit e δ (η a) (fun ν ↦ x (φ ν))
          (fun ν ↦ f ν a) (fun ν ↦ g ν a) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_exists_strictMono_isSphereBubbleTreeLimit σ he he_inj
  refine ⟨δ, hδ, fun E₀ x hx hE L c τ hlost η₀ hη₀ ↦ ?_⟩
  -- The combinatorial type and the levels, along `φ₀`.
  obtain ⟨φ₀, k, p, f₀, i, s₀, t₀, hφ₀, hp, hlev⟩ :=
    exists_strictMono_parent_eq_optionMap_attachedIndex_eq hω x hx hE c τ hlost
  -- The reparametrizations, Möbius transformations taking `∞` to the node toward the parent.
  have hmob (q : OnePoint ℂ) : ∃ g : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ,
      g ∞ = q ∧ IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) g := by
    obtain ⟨A, hA, hAhol⟩ := exists_diffeomorphSmul_GL_infty_eq_and_isPseudoholomorphic q
    exact ⟨_, hA, hAhol⟩
  choose G hG hGhol using fun ν a ↦
    hmob (flagPoint (x (φ₀ ν)).domain.data ((x (φ₀ ν)).domain.parentDart (f₀ ν a))).2
  -- The points toward the other components converge in the compact sphere along `χ`.
  obtain ⟨χ, hχ, hζ⟩ := Set.countable_univ.exists_strictMono_forall_tendsto isCompact_univ
    (g := fun ν (ab : Fin k × Fin k) ↦ (G ν ab.1).symm
      ((x (φ₀ ν)).domain.flagPointToward (f₀ ν ab.1) (f₀ ν ab.2))) fun _ _ _ ↦ mem_univ _
  choose ζ _ hζ using fun ab ↦ hζ ab (mem_univ ab)
  -- Every component along one further subsequence `ψ`, treating them one at a time.
  obtain ⟨ψ, hψ, hQ⟩ := Finite.exists_strictMono_forall_of_forall_exists_comp
    (Q := fun a ψ ↦ ∃ η, 0 < η ∧ η ≤ η₀ ∧ IsSphereBubbleTreeLimit e δ η
      (fun ν ↦ x (φ₀ (χ (ψ ν)))) (fun ν ↦ f₀ (χ (ψ ν)) a) (fun ν ↦ G (χ (ψ ν)) a))
    (fun _ _ _ hχ' ⟨η, hη, hηη₀, h⟩ ↦ ⟨η, hη, hηη₀, h.comp_strictMono hχ'⟩)
    fun a ψ _ ↦ by
      obtain ⟨η, hη, hηη₀, χ', hχ', h⟩ := H (x := fun ν ↦ x (φ₀ (χ (ψ ν))))
        (fun ν ↦ f₀ (χ (ψ ν)) a) (g := fun ν ↦ G (χ (ψ ν)) a) (fun _ ↦ hGhol _ _)
        (fun _ ↦ hE _) hη₀
      exact ⟨χ', hχ', η, hη, hηη₀, h⟩
  choose η hη hηη₀ hQ using hQ
  have hχψ := (hχ.comp hψ).tendsto_atTop
  exact ⟨φ₀ ∘ χ ∘ ψ, k, p, fun ν ↦ f₀ (χ (ψ ν)), i, s₀, t₀, fun ν ↦ G (χ (ψ ν)),
    fun a b ↦ ζ (a, b), η, hφ₀.comp (hχ.comp hψ), fun ν ↦ hp _,
    fun a ↦ ⟨fun ν ↦ (hlev a).1 _, (hlev a).2.1.comp hχψ, (hlev a).2.2.comp hχψ⟩,
    fun ν a ↦ ⟨hG _ _, hGhol _ _⟩, fun a b ↦ (hζ (a, b)).comp hψ.tendsto_atTop,
    fun a ↦ ⟨hη a, hηη₀ a, hQ a⟩⟩

end SymplecticGeometry.Floer.Trajectory

end

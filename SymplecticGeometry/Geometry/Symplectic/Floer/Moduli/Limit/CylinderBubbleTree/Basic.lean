/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Bubble trees at the bubbling points of the cylinders of a sequence of trajectories

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, let `x_ν` be Floer
trajectories of type `(σ, γx, γy ν, β ν)`, and for every `ν` pick a cylinder `i_ν` of `x_ν` and a
shift `c_ν`. The convergence theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling` finds a subsequence
along which the starting points `ℓ_{i_ν}(c_ν)` of the shifted flow lines converge to the starting
point of a flow line `ℓ`, and the shifted cylinder maps
`u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)` converge off the translates of a finite set `Z` of
the strip `ℝ × [0, 1)`, every `z ∈ Z` carrying a mass `m z > 0`.

This file proves that there is `η₁ > 0` such that, for every `η` with `0 < η ≤ η₁`, a further
subsequence, chosen after `η`, carries at every `z ∈ Z`, all at once, a bubble tree of mass `m z`
with mass gap `η` (Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure
`σ.J (ℓ (z.1))`: the structure of the family frozen at the point of `ℓ` over `z`, which is the
limit of the points `ℓ_{i_ν}(c_ν + z.1)` of the shifted flow lines. Given moreover a threshold
`δ > η`, the subsequence can be chosen so that these trees have neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`): at every parent/child pair, the outer collars of the
parent and the inner collars of the child eventually carry arbitrarily little energy, and the
annulus between them less than `δ`. These are the hypotheses of Tau Ceti's neck theorems.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`, for any sequence of trajectories with the
convergence and the masses that the theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
provides along its subsequence:

* `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`: the trees
  with mass gap `η` and neck energy below `δ`, for every `δ` and `η` with `0 < η ≤ η₁` and
  `η < δ`;
* `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap`: the trees with
  mass gap `η` alone.

The parametrization, the parameters of the shifted cylinders and the data uniform over a closed
ball about a finite set, which the files on these trees share, are
`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`. The hypotheses on the
shifted cylinders that the parametric theorems take, at these parameters and on a ball, are
`cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap`: the
Hamiltonians are those along the flow lines, and, stated eventually in `k` as the parametric
theorems take them, the shifted cylinders are `C³`, solve the Floer equation and have integrable
energy densities. The two together, with these hypotheses along any subsequence and on the open
ball about `0` whose closure is the window of the data, are
`exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_cylinderMap`.

## Proof

The shifted cylinder maps solve the Floer equation for the data `σ.cylinderJ φ r_ν`,
`σ.cylinderKt φ r_ν dt` of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`
at parameters `r_ν` of a parametrization `φ` of the simplex, smooth on an open set and onto the
simplex from a compact set `C`, with `φ r_ν = ℓ_{i_ν}(c_ν)`, `r_ν ∈ C` converging along a
subsequence to some `r₀ ∈ C` and `ℓ_{i_ν}(c_ν)` along it to `φ r₀`, so that `φ r₀ = ℓ 0`
(`SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`).
The parametric theorem with one small gap and small neck energy, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic`),
`exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric`,
applies to this family on a bounded open set about `Z` of height two in `t`, on which the energy
densities are integrable: those of the `u_ν` because they are continuous, and that of the limit
because it has period one in `t` and is integrable over the strip. This follows the proof of Tau
Ceti's `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`), which does the same for fixed
data of period one in `t`. The trees with mass gap alone are those trees, for the threshold
`δ = η + 1`, without their neck bounds (`TauCeti.SmoothTwoForm.IsBubbleTreeWith.isBubbleTree`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

omit [I.Boundaryless] in
/-- **Uniform data along the shifted cylinders over a ball about a finite set.** Let `M` be a
compact manifold, `σ` a family of Floer data over the `n`-simplex, and `e : M → F` a
`C¹` map into a normed space. For trajectories `x_ν` of type `(σ, γx, γy ν, β ν)`, cylinders `i_ν`
of `x_ν`, reals `c_ν` and a finite set `Z` of `ℝ²`, there are a compact set `C` of parameters, a map
`φ` from the parameters to the simplex, parameters `r_ν ∈ C`, a radius `S`, constants `c'`, `B`
and a set `W` such that:

* `φ r_ν` is the point at time `c_ν` of the flow line `ℓ_ν` of the cylinder `i_ν`;
* the Hamiltonian `σ.cylinderKt φ r_ν` at `(s, t)` is that along `ℓ_ν` at `(c_ν + s, t)`;
* `Z` lies in the open ball `ball 0 S`;
* the data `σ.cylinderJ φ`, `0`, `σ.cylinderKt φ` satisfy `IsUniformFloerData` on `W` over the
  window `C × closedBall 0 S`, with the constants `c'` and `B`.

The shifted cylinders `(s, t) ↦ x_ν.cylinderMap i_ν (c_ν + s, t)` then solve the Floer equation
for the data at `r_ν` (`isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt`), which are
uniform over a closed ball whose interior holds `Z`. -/
theorem exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall
    (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    (i : (k : ℕ) → Fin ((x k).domain.length + 1)) (c : ℕ → ℝ) (Z : Finset (ℝ × ℝ)) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n))
      (r : ℕ → Fin (n + 1) → ℝ) (S c' B : ℝ) (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧ (∀ k, r k ∈ C) ∧ (∀ k, (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k)) ∧
      (∀ k, σ.cylinderKt φ (r k) =
        fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2)) ∧
      (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧
      σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0) (σ.cylinderKt φ) W
        C (closedBall 0 S) c' B := by
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U := hφ.of_le (by simp)
  choose r hrC hr' hKt using fun k ↦ (x k).exists_mem_cylinderKt_eq hφC (i k) (c k)
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball 0
  obtain ⟨c', B, hF⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt_closedBall hU hCU hφ he S
  exact ⟨C, φ, r, S, c', B, _, hC, hrC, hr', hKt, hS, hF⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The shifted cylinders solve the Floer equation for the data at their parameters.** Let
`x_k` be trajectories of type `(σ, γx, γy k, β k)`, `i_k` a cylinder of `x_k` and `c_k` a real,
and let `r_k` be parameters with `φ r_k` the point at time `c_k` of the flow line `ℓ_k` of the
cylinder `i_k`. Write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. Then:

* the Hamiltonians `σ.cylinderKt φ r_k` at `(s, t)` are those along `ℓ_k` at `(c_k + s, t)`;
* on every ball `B` of `ℝ²`, eventually in `k`, the `u_k` are `C³`, they solve the Floer
  equation for the structures `σ.cylinderJ φ r_k` and the perturbations `σ.cylinderKt φ r_k dt`,
  written as complex linearity of their perturbed derivatives, and their energy densities for these
  data are integrable.

The proof gives these three facts for every `k`; they are stated eventually in `k`, the form in
which the parametric theorems take them. These are the hypotheses on the maps that the
parametric theorems on bubble trees and their necks take, for the shifted cylinders and the data
of the family at their parameters. -/
theorem cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap
    {P : Type*}
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} (φ : P → orderPolytope (Fin n))
    {r : ℕ → P} (hr' : ∀ k, (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k)) (y : ℝ × ℝ)
    (R : ℝ) :
    (fun k ↦ σ.cylinderKt φ (r k)) =
        (fun k w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2)) ∧
      (∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
        (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) (ball y R)) ∧
      (∀ᶠ k in atTop, ∀ w ∈ ball y R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (r k) w ((x k).cylinderMap (i k) (c k + w.1, w.2)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (r k))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) w).toLinearMap) ∧
      (∀ᶠ k in atTop, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r k))
        (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) (ball y R)) :=
  ⟨funext fun k ↦ funext (σ.cylinderKt_eq_of_eq φ (hr' k)),
    .of_forall fun k ↦ (((x k).contMDiff_cylinderMap_comp_add (i k) (c k)).of_le
      (by simp)).contMDiffOn,
    .of_forall fun k w _ ↦
      (x k).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i k) (hr' k) w,
    .of_forall fun k ↦ ((x k).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r k) (i k)
      (c k)).continuousOn.integrableOn_ball⟩

omit [I.Boundaryless] in
/-- **Uniform data along the shifted cylinders and their regularity, in parametric form.** Let
`M` be a compact manifold, `σ` a family of Floer data over the `n`-simplex, and `e : M → F` a
`C¹` map into a normed space. For trajectories `x_k` of type `(σ, γx, γy k, β k)`, cylinders
`i_k` of `x_k`, reals `c_k` and a finite set `Z` of `ℝ²`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. There are a compact set `C`, a map `φ`,
parameters `r_k ∈ C`, a radius `S`, constants `c'`, `B` and a set `W` as in
`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`, such that for every map
`χ : ℕ → ℕ`:

* the Hamiltonians `σ.cylinderKt φ r_{χ k}` at `(s, t)` are those along the flow line of the
  cylinder `i_{χ k}` at `(c_{χ k} + s, t)`;
* on `ball 0 S`, eventually in `k`, the `u_{χ k}` are `C³`, solve the Floer equation for the data
  `σ.cylinderJ φ r_{χ k}`, `σ.cylinderKt φ r_{χ k} dt`, and have integrable energy densities for
  these data.

These are the data and the hypotheses on the maps that the parametric theorems on bubble levels
and trees take, for the shifted cylinders; the data do not depend on `χ`. -/
theorem exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    (i : (k : ℕ) → Fin ((x k).domain.length + 1)) (c : ℕ → ℝ) (Z : Finset (ℝ × ℝ)) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n))
      (r : ℕ → Fin (n + 1) → ℝ) (S c' B : ℝ) (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧ (∀ k, r k ∈ C) ∧ (∀ k, (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k)) ∧
      (∀ k, σ.cylinderKt φ (r k) =
        fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2)) ∧
      (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧
      σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0) (σ.cylinderKt φ) W
        C (closedBall 0 S) c' B ∧
      ∀ χ : ℕ → ℕ,
      (fun k ↦ σ.cylinderKt φ (r (χ k))) =
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2)) ∧
        (∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (ball (0 : ℝ × ℝ) S)) ∧
        (∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℝ × ℝ) S,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (σ.cylinderJ φ (r (χ k)) w ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) w).toLinearMap) ∧
        ∀ᶠ k in atTop, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)))
          (ball (0 : ℝ × ℝ) S) := by
  obtain ⟨C, φ, r, S, c', B, W, hC, hrC, hr', hKt, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  exact ⟨C, φ, r, S, c', B, W, hC, hrC, hr', hKt, hS, hF, fun χ ↦
    cylinderKt_eq_and_eventually_contMDiffOn_isComplexLinearMap_integrableOn_cylinderMap φ
      (fun k ↦ hr' (χ k)) 0 S⟩

/-- **Bubble trees with small neck energy at the bubbling points of the shifted cylinders of
trajectories.** Let `M` be a compact boundaryless manifold, `σ` a family of Floer data over the
`n`-simplex, and `e : M → F` an injective `C¹` map into a normed space. Let `x_ν` be
trajectories of type `(σ, γx, γy ν, β ν)`, `i_ν` a cylinder of `x_ν` and `c_ν` a real, and write
`u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)` and
`K_ν (s, t) = σ.flowLineHamiltonian ℓ_ν (c_ν + s, t)`, `ℓ_ν` being the flow line of the cylinder
`i_ν`. Let `ℓ` be a flow line of the simplex with `ℓ_ν (c_ν) → ℓ 0`, let `v` be a map of period
one in `t` whose energy density for the Hamiltonian along `ℓ` is integrable over the strip
`ℝ × [0, 1)`, and let a finite set `Z` in the strip carry masses `m z > 0`: for small `ε > 0`, the
energies of `u_ν` over `B_ε(z)` converge to `m z` plus the energy of `v` over `B_ε(z) \ {z}`.

Then there is `η₁ > 0` such that for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and
`η < δ` there is one subsequence `χ` along which every `z ∈ Z` carries a bubble tree of mass `m z`
with mass gap `η` and neck energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), for the
rescalings `w ↦ u_{χ k}(0 + 1 • w)`, the energies of the data `0`, `K_{χ k} dt`, and the structure
`σ.J (ℓ (z.1))` frozen at the point of `ℓ` over `z`. So for every `δ > 0`, taking
`η = min η₁ (δ / 2)`, the trees at all points of `Z` along one subsequence have neck energy
below `δ`.

These are the convergence of the starting points and the masses that
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
provides along its subsequence, so the trees are found along a further subsequence of it. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η δ
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) := by
  classical
  have hω := σ.isNondegenerate
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset.
  obtain ⟨U, C, φ, hU, hCU, -, hφ, hφC⟩ :=
    exists_isCompact_forall_exists_tendsto_subseq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U := hφ.of_le (by simp)
  -- Parameters of the shifted cylinders, converging along a subsequence to `r₀` with
  -- `φ r₀ = ℓ 0`.
  obtain ⟨r, r₀, ψ, -, hr, hr₀C, hψ, hrψ, hφψ⟩ := hφC fun k ↦
    ⟨(x k).flowLine (i k) (c k), ((x k).flowLine (i k)).apply_mem_orderPolytope (c k)⟩
  have hr' (k : ℕ) : (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k) :=
    congrArg Subtype.val (hr k)
  have hKt (k : ℕ) : σ.cylinderKt φ (r k) =
      fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2) :=
    funext (σ.cylinderKt_eq_of_eq φ (hr' k))
  have hr₀ : (φ r₀ : Fin n → ℝ) = ℓ 0 :=
    tendsto_nhds_unique (tendsto_subtype_rng.1 hφψ) (hℓ.comp hψ.tendsto_atTop)
  have hK₀ : σ.cylinderKt φ r₀ = σ.flowLineHamiltonian ℓ :=
    funext fun w ↦ by rw [σ.cylinderKt_eq_of_eq φ hr₀, zero_add]
  -- The trees are built on a bounded open set `V` about `Z`, of height two in `t`.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  set V : Set (ℝ × ℝ) := ball 0 S ∩ univ ×ˢ Ioo (-1) 1
  -- The energy densities of the shifted cylinders are continuous, so integrable on `V`.
  have hint (k : ℕ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r k))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) V :=
    ((x k).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r k) (i k) (c k)
      ).continuousOn.integrableOn_ball.mono_set inter_subset_left
  -- The energy density of the limit has period one in `t`, so it is integrable on `V`.
  have hvV : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ r₀) v) V := by
    rw [hK₀]
    exact (ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic 0 (fun _ _ ↦ rfl)
      (σ.flowLineHamiltonian_add_one ℓ) hvper hvint).mono_set fun y hy ↦ by simpa using hy.2
  have hJ₀ (z : ℝ × ℝ) (y : M) (w : TangentSpace I y) :
      σ.cylinderJ φ r₀ z y w = σ.J (ℓ.curve z.1) y w := by
    rw [σ.cylinderJ_eq_of_eq φ hr₀, zero_add,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  obtain ⟨c', B, hFU⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt hU hφ he
  obtain ⟨η₁, hη₁, htree⟩ :=
    hω.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric
      (J := σ.cylinderJ φ) (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) (W := U ×ˢ univ)
      (C := U) (p₀ := r₀) (U := V) (p := r ∘ ψ)
      (u := fun k (w : ℝ × ℝ) ↦ (x (ψ k)).cylinderMap (i (ψ k)) (c (ψ k) + w.1, w.2))
      (Z := Z) (m := m)
      (he := fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj
      (hU.mem_nhds (hCU hr₀C)) (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
      (fun D _ _ ↦ ⟨c', B, hFU.mono subset_rfl (subset_univ D)⟩)
      hrψ (fun k ↦ ((x (ψ k)).contMDiff_cylinderMap_comp_add (i (ψ k)) (c (ψ k))).contMDiffOn)
      (fun k z _ ↦ (x (ψ k)).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i (ψ k))
        (hr' (ψ k)) z)
      (fun k ↦ hint (ψ k))
      (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩)
      (fun z _ ↦ ⟨σ.J (ℓ.curve z.1), hJ₀ z⟩) (hvV.mono_set sdiff_subset)
      (fun z hz ↦ (hm z hz).mono fun _ h ↦ by
        simpa only [comp_def, hKt, hK₀] using h.comp hψ.tendsto_atTop) hm₀
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨χ, hχ, htree⟩ := htree hη hηη₁ hηδ id strictMono_id
  refine ⟨ψ ∘ χ, hψ.comp hχ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, hT⟩ := htree z hz
  have hJ : J₀ = σ.J (ℓ.curve z.1) :=
    SmoothAlmostComplexStructure.ext fun y w ↦ ((hJ₀z y w).symm.trans (hJ₀ z y w))
  subst hJ
  simpa only [comp_def, id_eq, hKt] using hT

/-- **Bubble trees at the bubbling points of the shifted cylinders of trajectories.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`,
there is `η₁ > 0` such that for every `η` with `0 < η ≤ η₁` there is one subsequence `χ` along
which every `z ∈ Z` carries a bubble tree of mass `m z` with mass gap `η`, for the rescalings
`w ↦ u_{χ k}(0 + 1 • w)`, the energies of the data `0`, `K_{χ k} dt`, and the structure
`σ.J (ℓ (z.1))` frozen at the point of `ℓ` over `z`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) := by
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap he he_inj hℓ hZ
      hvper hvint hm hm₀
  refine ⟨η₁, hη₁, fun η hη hηη₁ ↦ ?_⟩
  -- Any threshold above `η` will do; the neck bounds are then forgotten.
  obtain ⟨χ, hχ, hT⟩ := htree (δ := η + 1) hη hηη₁ (lt_add_one η)
  exact ⟨χ, hχ, fun z hz ↦ (hT z hz).isBubbleTree⟩

end SymplecticGeometry.Floer.Trajectory

end

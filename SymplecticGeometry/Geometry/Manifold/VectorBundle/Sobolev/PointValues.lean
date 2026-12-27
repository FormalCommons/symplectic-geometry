/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Values of Sobolev sections at finitely many points

Let `V` be a `Cᵏ` vector bundle over a Hausdorff `Cᵏ` manifold with a finite bundle atlas `A`.
The continuous representatives (`TauCeti.SobolevSection.toSection`) of the elements of
`W^{k,p}(V)` take any prescribed values at the points of a finite set
(`TauCeti.SobolevSection.exists_forall_toSection_eq_of_finite`). When every element of `W^{k,p}(V)`
has a continuous representative, as for `k = 1` and `p` above the dimension, this says that
evaluation at the points of a finite set, `TauCeti.SobolevSection.evalL` at each point taken
together, is onto the product of the fibres
(`TauCeti.SobolevSection.pi_evalL_surjective_of_finite`).

The section is smooth: a `Cᵏ` section with the prescribed values
(`ContMDiffSection.exists_forall_apply_eq_of_finite`), viewed as an element of `W^{k,p}(V)`, is its
own continuous representative (`TauCeti.SobolevSection.toSection_ofContMDiffSection`).

## Main results

* `TauCeti.SobolevSection.exists_forall_toSection_eq_of_finite`: an element of `W^{k,p}(V)` whose
  continuous representative has prescribed values on a finite set.
* `TauCeti.SobolevSection.pi_evalL_surjective_of_finite`: evaluation at the points of a finite set
  is onto the product of the fibres.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ENNReal

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

/-- **Prescribed values at finitely many points.** For a finite set `S` of points of `M` and
vectors `v x ∈ V x`, there is an element `w` of `W^{k,p}(V)` whose continuous representative
takes the value `v x` at each `x ∈ S`. -/
theorem exists_forall_toSection_eq_of_finite {S : Set M} (hS : S.Finite) (v : ∀ x, V x) :
    ∃ w : SobolevSection A μ p k, ∀ x ∈ S, toSection w x = v x := by
  obtain ⟨s, hs⟩ := ContMDiffSection.exists_forall_apply_eq_of_finite (I := 𝓘(ℝ, E))
    (F := F) (n := k) hS v
  exact ⟨ofContMDiffSection A μ p k s, fun x hx ↦ by rw [toSection_ofContMDiffSection, hs x hx]⟩

/-- **Evaluation at finitely many points is onto.** When every element of `W^{k,p}(V)` has a
continuous representative, evaluation of the continuous representative at the points of a finite
set `S` maps `W^{k,p}(V)` onto the product of the fibres of `V` over `S`. -/
theorem pi_evalL_surjective_of_finite [IsManifold 𝓘(ℝ, E) 1 M]
    (h : HasContinuousRepresentatives A μ p k) {S : Set M} (hS : S.Finite) :
    Function.Surjective (ContinuousLinearMap.pi fun x : S ↦ evalL h (x : M)) := by
  classical
  intro v
  obtain ⟨w, hw⟩ := exists_forall_toSection_eq_of_finite (A := A) (μ := μ) (p := p) (k := k) hS
    fun x ↦ if hx : x ∈ S then v ⟨x, hx⟩ else 0
  exact ⟨w, funext fun x ↦ by simp [hw x x.property]⟩

end SobolevSection

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Strong
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Existence of smooth torsion-free connections

The tangent bundle of a σ-compact Hausdorff smooth manifold modelled on a finite-dimensional
real space carries a smooth torsion-free covariant derivative
(`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`).
`CovariantDerivative.torsionFreeConnection I M` is one such covariant derivative, chosen once and
for all, with the lemmas that it is smooth and torsion-free.

The proof takes the Levi-Civita connection of a smooth Riemannian metric: Tau Ceti's
`TauCeti.nonempty_contMDiffRiemannianMetric` gives the metric, which is strong since the model
is finite-dimensional (`TauCeti.Manifold.ContMDiffNondegenerateMetric.isStrong`), and
`TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_leviCivitaConnection` gives its smooth
torsion-free connection.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed.,
  Springer GTM 218 (2013), Proposition 13.3 (existence of Riemannian metrics).
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed.,
  Springer GTM 176 (2018), Theorem 5.10 (the fundamental theorem of Riemannian geometry).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Existence of smooth torsion-free connections.** The tangent bundle of a σ-compact
Hausdorff smooth manifold modelled on a finite-dimensional real space, possibly with boundary or
corners, carries a smooth covariant derivative which is torsion-free. -/
theorem exists_contMDiffCovariantDerivative_isTorsionFree :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      ContMDiffCovariantDerivative cov ∞ ∧ cov.IsTorsionFree := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨cov, hcov, -, htor⟩ := g.toNondegenerateMetric.exists_leviCivitaConnection
    le_rfl (by simp) g.toNondegenerateMetric.isStrong
  exact ⟨cov, hcov, htor⟩

variable (I M) in
/-- A smooth torsion-free covariant derivative on the tangent bundle of `M`, chosen by
`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`. -/
noncomputable def torsionFreeConnection : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  exists_contMDiffCovariantDerivative_isTorsionFree.choose

/-- The chosen torsion-free connection is smooth. -/
theorem contMDiffCovariantDerivative_torsionFreeConnection :
    ContMDiffCovariantDerivative (torsionFreeConnection I M) ∞ :=
  exists_contMDiffCovariantDerivative_isTorsionFree.choose_spec.1

/-- The chosen torsion-free connection is torsion-free. -/
theorem isTorsionFree_torsionFreeConnection : (torsionFreeConnection I M).IsTorsionFree :=
  exists_contMDiffCovariantDerivative_isTorsionFree.choose_spec.2

end CovariantDerivative

end

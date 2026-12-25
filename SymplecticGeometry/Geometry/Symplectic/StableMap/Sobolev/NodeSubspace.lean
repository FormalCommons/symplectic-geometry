/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# The node subspace of Sobolev sections

Let `C i` be the components of the normalization of a nodal curve, with nodes given by
`d : NodalGluing.FlagPairData ι Flag C`, and on each component let `u i : C i → M` be a smooth
map and `J i` an almost complex structure on `M`, so that
`(J i).pullbackComplexStructure (u i)` is Tau Ceti's complex bundle `u_i^*(TM, J_i)`. For a stable
map, `u i` is the restriction `SymplecticGeometry.StableMap.componentMap hu₀ i` of a map `u₀`
smooth on each component and `J i = J` is the same on every component; the structure may also
change from component to component, as on the spheres of a thickened Floer trajectory, where
`SymplecticGeometry.Floer.ThickenedTrajectory.sobolevEvalL` reads its spheres through
`SymplecticGeometry.StableMap.sobolevEvalL`. Given a finite bundle atlas `A i` of
`u_i^*(TM, J_i)` on each component, this file takes the
Sobolev sections of order `k + 1` and exponent `p` (`TauCeti.SobolevSection (A i) volume p (k + 1)`)
with `2 < (k + 1) p`, so that each of them has a continuous representative
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_two_lt_mul`), and defines:

* `SymplecticGeometry.StableMap.sobolevEvalL A p k hkp z`: the continuous linear map that sends a
  family of such sections, one on each component, to the value at the point `z` of the
  normalization, read in the model space `E'` of `M`; it is Tau Ceti's
  `TauCeti.SobolevSection.evalL` followed by
  `TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`, which identifies each fibre of
  `u_i^*(TM, J_i)` with `E'`;
* `SymplecticGeometry.StableMap.sobolevNodeDiffL E A p k d hkp`: on pairs `(w, ė)` with `ė : E`,
  the differences of the values of `w` at the two points of each node, in `Flag → E'`;
* `SymplecticGeometry.StableMap.sobolevDomain E A p k d hkp`: its kernel, the pairs whose sections
  take equal values at the two points of each node
  (`SymplecticGeometry.StableMap.mem_sobolevDomain_iff`). It is closed
  (`SymplecticGeometry.StableMap.isClosed_sobolevDomain`) and, for finitely many flags and
  finite-dimensional `M`, of finite codimension
  (`SymplecticGeometry.StableMap.coFG_sobolevDomain`), at most the number of flags times the
  dimension of `M` (`SymplecticGeometry.StableMap.finrank_quotient_sobolevDomain_le`).

This is the domain of the Sobolev realization of the linearization of the thickened
Cauchy–Riemann operator at a stable map: a Sobolev order `k ≥ 1` is written `k + 1` here, and
Pardon's `W^{1,p}`, `p > 2`, is `k = 0`.

## Implementation notes

The two points of a node may lie on different components, and then the values there lie in
fibres of different bundles. All of these fibres are tangent spaces of `M`, and so `E'`, by
definition, and the values are compared in `E'` through
`TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`.

The real vector bundle structure of `u_i^*(TM, J_i)` is the restriction of scalars of its complex
one, the library's scoped instance `VectorBundle.ComplexToReal.vectorBundle`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
  {J : ι → SmoothAlmostComplexStructure I M} {u : ∀ i, C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Flag : Type*}

variable [FiniteDimensional ℝ E']
  (A : ∀ i, FiniteBundleAtlas ℂ (C i) G ((J i).pullbackComplexStructure (u i)).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The value at a point `z` of the normalization of a family of Sobolev sections of order
`k + 1` of the bundles `u_i^*(TM, J_i)`, one on each component `C i`: the value at `z.2` of the
continuous representative of the section on `C z.1`, read in the model space `E'` of `M`. The
continuous representative exists since `2 < (k + 1) p`. -/
def sobolevEvalL (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (z : Σ i, C i) :
    (∀ i, SobolevSection (A i) volume p (k + 1)) →L[ℝ] E' :=
  (((J z.1).pullbackFiberEquivModel (u z.1) z.2 : _ →L[ℝ] E').comp
    (SobolevSection.evalL (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul hkp) z.2)).comp
    (ContinuousLinearMap.proj z.1)

/-- The value at `z` is that of the continuous representative of the section on `C z.1`. -/
@[simp]
theorem sobolevEvalL_apply (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (z : Σ i, C i)
    (w : ∀ i, SobolevSection (A i) volume p (k + 1)) :
    sobolevEvalL A p k hkp z w =
      (J z.1).pullbackFiberEquivModel (u z.1) z.2 (SobolevSection.toSection (w z.1) z.2) := by
  rw [sobolevEvalL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, SobolevSection.evalL_apply, ContinuousLinearEquiv.coe_coe]

variable (E) (d : NodalGluing.FlagPairData ι Flag C)

/-- The differences, at the nodes `d`, of the values of a family of Sobolev sections: at a flag
`f`, the value at `NodalGluing.fstPoint d f` minus the value at `NodalGluing.sndPoint d f`, both
read in `E'` (`SymplecticGeometry.StableMap.sobolevEvalL`). The parameter direction in `E` is
ignored. -/
def sobolevNodeDiffL (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    ((∀ i, SobolevSection (A i) volume p (k + 1)) × E) →L[ℝ] (Flag → E') :=
  ContinuousLinearMap.pi fun f ↦
    (sobolevEvalL A p k hkp (NodalGluing.fstPoint d f) -
      sobolevEvalL A p k hkp (NodalGluing.sndPoint d f)).comp (ContinuousLinearMap.fst ℝ _ E)

/-- At a flag `f`, the node difference is the value at the first point of `f` minus the value at
the second. -/
@[simp]
theorem sobolevNodeDiffL_apply (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
    (x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E) (f : Flag) :
    sobolevNodeDiffL E A p k d hkp x f =
      sobolevEvalL A p k hkp (NodalGluing.fstPoint d f) x.1 -
        sobolevEvalL A p k hkp (NodalGluing.sndPoint d f) x.1 := by
  simp only [sobolevNodeDiffL, ContinuousLinearMap.sub_comp, ContinuousLinearMap.coe_pi',
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

/-- The **node subspace** of Sobolev sections: the pairs `(w, ė)` of a family `w` of Sobolev
sections of order `k + 1` of the bundles `u_i^*(TM, J_i)`, one on each component, and a parameter
direction `ė : E`, such that the sections take equal values, in `E'`, at the two points of each
node of `d`. It is closed (`SymplecticGeometry.StableMap.isClosed_sobolevDomain`). For finitely
many flags it has finite codimension (`SymplecticGeometry.StableMap.coFG_sobolevDomain`), at most
the number of flags times the dimension of `M`
(`SymplecticGeometry.StableMap.finrank_quotient_sobolevDomain_le`).

The two values at a node are compared in `E'`, which has a geometric meaning only where the maps
`u i` send both points of the node to the same point of `M`; the definition does not assume
this. -/
def sobolevDomain (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    Submodule ℝ ((∀ i, SobolevSection (A i) volume p (k + 1)) × E) :=
  (sobolevNodeDiffL E A p k d hkp).ker

/-- The node subspace is the kernel of the node differences. -/
theorem sobolevDomain_def (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    sobolevDomain E A p k d hkp = (sobolevNodeDiffL E A p k d hkp).ker :=
  (rfl)

variable {E A p k d} in
/-- A pair is in the node subspace exactly when its sections take equal values, in `E'`, at the
two points of each node. -/
theorem mem_sobolevDomain_iff {hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p}
    {x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E} :
    x ∈ sobolevDomain E A p k d hkp ↔ ∀ f,
      sobolevEvalL A p k hkp (NodalGluing.fstPoint d f) x.1 =
        sobolevEvalL A p k hkp (NodalGluing.sndPoint d f) x.1 := by
  simp only [sobolevDomain_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff,
    sobolevNodeDiffL_apply, Pi.zero_apply, sub_eq_zero]

/-- The node subspace is closed, as the kernel of a continuous linear map. -/
theorem isClosed_sobolevDomain (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    IsClosed (sobolevDomain E A p k d hkp :
      Set ((∀ i, SobolevSection (A i) volume p (k + 1)) × E)) :=
  (sobolevNodeDiffL E A p k d hkp).isClosed_ker

/-- The node subspace has finite codimension. -/
instance coFG_sobolevDomain [Finite Flag] (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    (sobolevDomain E A p k d hkp).CoFG := by
  rw [sobolevDomain_def]
  exact LinearMap.HasFiniteRange.cofg_ker (IsNoetherian.noetherian _)

/-- The node subspace has codimension at most the number of flags times the dimension of `M`. -/
theorem finrank_quotient_sobolevDomain_le [Finite Flag] (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    Module.finrank ℝ
        (((∀ i, SobolevSection (A i) volume p (k + 1)) × E) ⧸ sobolevDomain E A p k d hkp) ≤
      Nat.card Flag * Module.finrank ℝ E' := by
  rw [sobolevDomain_def, (sobolevNodeDiffL E A p k d hkp).toLinearMap.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fun_eq_nat_card_mul ℝ Flag E')

end StableMap

end SymplecticGeometry

end

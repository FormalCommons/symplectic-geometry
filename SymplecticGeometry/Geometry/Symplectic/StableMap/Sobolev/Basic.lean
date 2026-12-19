/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator

/-!
# The node subspace of Sobolev sections along a stable map

Let `u₀ : (Σ i, C i) → M` be a map from the normalization of a nodal curve, smooth on each
component (`hu₀`), with nodes given by `d : NodalGluing.FlagPairData ι Flag C`. On the component
`C i`, the restriction of `u₀` is the smooth map `SymplecticGeometry.StableMap.componentMap hu₀ i`,
and `J.pullbackComplexStructure (componentMap hu₀ i)` is Tau Ceti's complex bundle
`f_i^*(TM, J)`. Given a finite bundle atlas `A i` of it on each component, this file takes the
Sobolev sections of order `k + 1` and exponent `p` (`TauCeti.SobolevSection (A i) volume p (k + 1)`)
with `2 < (k + 1) p`, so that each of them has a continuous representative
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_two_lt_mul`), and defines:

* `SymplecticGeometry.StableMap.sobolevEvalL A p k hkp z`: the continuous linear map that sends a
  family of such sections, one on each component, to the value at the point `z` of the
  normalization, read in the model space `E'` of `M`; it is Tau Ceti's
  `TauCeti.SobolevSection.evalL` followed by
  `TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`, which identifies each fibre of
  `f^*(TM, J)` with `E'`;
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

The two points of a node lie on different components, so the values there lie in fibres of
different bundles; both are tangent spaces of `M`, and so `E'`, by definition. They are compared
in `E'` through `pullbackFiberEquivModel`, which is Tau Ceti's
`Bundle.ContinuousComplexStructure.fiberEquiv` with its codomain, the fibre of the pullback of
`TM`, written as `E'`: the two are the same type only after unfolding `Bundle.Pullback`, and a
composition whose stated codomain differs from the inferred one in this way cannot be rewritten
with `ContinuousLinearMap.comp_apply`.

The real vector bundle structure of `f^*(TM, J)` is the restriction of scalars of its complex
one, as a local instance, as in Tau Ceti's
`Geometry/Symplectic/Manifold/CauchyRiemann/Cokernel.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.
-/

public section

open Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TauCeti.SmoothAlmostComplexStructure

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {X K : Type*} [TopologicalSpace X] [FunLike K X M] [ContinuousMapClass K X M]

/-- The fibre at `x` of the complex bundle `f^*(TM, J)`, as a real vector space, is the model
space `E'` of `M`: both are the tangent space of `M` at `f x`. -/
def pullbackFiberEquivModel (J : SmoothAlmostComplexStructure I M) (f : K) (x : X) :
    (J.pullbackComplexStructure f).Fiber x ≃L[ℝ] E' :=
  (J.pullbackComplexStructure f).fiberEquiv x

/-- `pullbackFiberEquivModel` is `fiberEquiv`, with its codomain written as `E'`. -/
theorem pullbackFiberEquivModel_apply (J : SmoothAlmostComplexStructure I M) (f : K) (x : X)
    (v : (J.pullbackComplexStructure f).Fiber x) :
    J.pullbackFiberEquivModel f x v = (J.pullbackComplexStructure f).fiberEquiv x v :=
  (rfl)

end TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

namespace StableMap

open TauCeti MeasureTheory

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u₀ : (Σ i, C i) → M}

/-- The restriction of `u₀` to the component `C i`, as a smooth map, for `u₀` smooth on each
component. -/
def componentMap (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι) :
    C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯ :=
  ⟨fun y ↦ u₀ ⟨i, y⟩, hu₀ i⟩

/-- The restriction of `u₀` to `C i`, at a point `y`, is `u₀ ⟨i, y⟩`. -/
@[simp]
theorem componentMap_apply (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι)
    (y : C i) : componentMap hu₀ i y = u₀ ⟨i, y⟩ :=
  (rfl)

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
  {J : SmoothAlmostComplexStructure I M}
  {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Flag : Type*}

/-- `f^*(TM, J)` as a real vector bundle, by restriction of scalars. -/
local instance {X K : Type*} [TopologicalSpace X] [FunLike K X M] [ContinuousMapClass K X M]
    [FiniteDimensional ℝ E'] (f : K) :
    VectorBundle ℝ G (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure f).Fiber

variable [FiniteDimensional ℝ E']
  (A : ∀ i, FiniteBundleAtlas ℂ (C i) G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The value at a point `z` of the normalization of a family of Sobolev sections of order
`k + 1` of the bundles `f_i^*(TM, J)`, one on each component `C i`: the value at `z.2` of the
continuous representative of the section on `C z.1`, read in the model space `E'` of `M`. The
continuous representative exists since `2 < (k + 1) p`. -/
def sobolevEvalL (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (z : Σ i, C i) :
    (∀ i, SobolevSection (A i) volume p (k + 1)) →L[ℝ] E' :=
  ((J.pullbackFiberEquivModel (componentMap hu₀ z.1) z.2 : _ →L[ℝ] E').comp
    (SobolevSection.evalL (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul hkp) z.2)).comp
    (ContinuousLinearMap.proj z.1)

/-- The value at `z` is that of the continuous representative of the section on `C z.1`. -/
theorem sobolevEvalL_apply (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (z : Σ i, C i)
    (w : ∀ i, SobolevSection (A i) volume p (k + 1)) :
    sobolevEvalL A p k hkp z w =
      J.pullbackFiberEquivModel (componentMap hu₀ z.1) z.2
        (SobolevSection.toSection (w z.1) z.2) := by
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
theorem sobolevNodeDiffL_apply (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
    (x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E) (f : Flag) :
    sobolevNodeDiffL E A p k d hkp x f =
      sobolevEvalL A p k hkp (NodalGluing.fstPoint d f) x.1 -
        sobolevEvalL A p k hkp (NodalGluing.sndPoint d f) x.1 := by
  simp only [sobolevNodeDiffL, ContinuousLinearMap.sub_comp, ContinuousLinearMap.coe_pi',
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

/-- The **node subspace** of Sobolev sections: the pairs `(w, ė)` of a family `w` of Sobolev
sections of order `k + 1` of the bundles `f_i^*(TM, J)`, one on each component, and a parameter
direction `ė : E`, such that the sections take equal values, in `E'`, at the two points of each
node of `d`. It is closed (`SymplecticGeometry.StableMap.isClosed_sobolevDomain`) and of finite
codimension (`SymplecticGeometry.StableMap.finrank_quotient_sobolevDomain_le`). -/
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
  have := Fintype.ofFinite Flag
  rw [sobolevDomain_def, (sobolevNodeDiffL E A p k d hkp).toLinearMap.quotKerEquivRange.finrank_eq]
  refine (Submodule.finrank_le _).trans_eq ?_
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end StableMap

end SymplecticGeometry

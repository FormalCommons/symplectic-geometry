/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections

/-!
# Splittings of the vertical linearization and the node subspace of Sobolev sections

The vertical linearization `SymplecticGeometry.StableMap.linearization η u e` of the thickened
Cauchy–Riemann operator `(u, e) ↦ ∂bar_J u + η u e` is defined along families `t ↦ (u t, e t)`,
so it has no Sobolev extension of its own. This file gives the data, at a point `(u₀, e₀)` with
`u₀` smooth on each component `C i` of the normalization, that write it in the form
`(ξ, ė) ↦ D_i (ξ|_{C_i}) + K_i ((ξ x)_{x ∈ P}, ė)` on `C i`: an elliptic part plus a part of finite
rank.

* `SymplecticGeometry.StableMap.componentMap hu₀ i`: the restriction `f i` of `u₀` to the
  component `C i`, as a smooth map.
* `SymplecticGeometry.StableMap.LinearizationSplitting G d η u₀ e₀ hu₀`: on each component a
  smooth real Cauchy–Riemann operator `D i` on the complex bundle
  `V i = (f i)^*(TM, J)`
  (Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure`, with complex model
  fibre `G`), a finite set `P` of points of the normalization and on each component a linear
  map `K i` from the tangent vectors of `M` at the images of the points of `P` and a parameter
  direction to smooth `V i`-valued `(0,1)`-forms, such that along every smooth family through
  `(u₀, e₀)` that respects the nodes `d`, the vertical linearization at `⟨i, y⟩` is
  `D i ξ y + K i ((∂_t u t x)_{x ∈ P}, ∂_t e t) y` at `t = 0`, read in `TM` through `fiberEquiv`,
  for `ξ` the variation along `C i` read as a section of `V i`.
  `LinearizationSplitting.K_mem_smoothZeroOneSections`: the values of `K i` lie in Tau Ceti's
  `TauCeti.smoothZeroOneSections`.

The operators `D i` collect the derivative of `∂bar_J` and the dependence of `η` on the value
`u z`, and the `K i` its dependence on the parameter and, through finitely many moving points, on
the values of the variation there; this is the form of the terms in Pardon's proof of Lemma
9.2.9.
The two hypotheses on `D i` are those of Tau Ceti's Sobolev realizations of real Cauchy–Riemann
operators (`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`). The identity
`linearization_eq` has the form of
`SymplecticGeometry.StableMap.linearization_zero_eq_fiberEquiv_linearizedCauchyRiemannOperator`:
the section `ξ` of `V i` is given with the hypothesis that it reads as the variation in `TM`.

*Why `K i` takes values in smooth sections.* The values of `K i` are smooth `V i`-valued
one-forms, with the field `isZeroOneForm` saying that they are `(0,1)`-forms, rather than
elements of the submodule `TauCeti.smoothZeroOneSections`: with the submodule as codomain, Lean
does not generate the structure's lemmas within the default limits. The field has the form of the
hypothesis of `TauCeti.ofContMDiffSection_mem_zeroOneSobolevSections`.

## The node subspace of Sobolev sections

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

### Implementation notes

The two points of a node may lie on different components, and then the values there lie in
fibres of different bundles. All of these fibres are tangent spaces of `M`, and so `E'`, by
definition, and the values are compared in `E'` through
`TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`.

The real vector bundle structure of `f^*(TM, J)` is the restriction of scalars of its complex
one, the library's scoped instance `VectorBundle.ComplexToReal.vectorBundle`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 and Appendix B.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u₀ : (Σ i, C i) → M}

/-- The restriction of a map `u₀` on the normalization to the component `C i`, as a smooth map,
for `u₀` smooth on each component (`hu₀`). -/
def componentMap (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι) :
    C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯ :=
  ⟨fun y ↦ u₀ ⟨i, y⟩, hu₀ i⟩

/-- The restriction of `u₀` to `C i`, at a point `y`, is `u₀ ⟨i, y⟩`. -/
@[simp]
theorem componentMap_apply (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι)
    (y : C i) : componentMap hu₀ i y = u₀ ⟨i, y⟩ :=
  (rfl)

section SobolevDomain

open MeasureTheory

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
  {J : SmoothAlmostComplexStructure I M}
  {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Flag : Type*}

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
@[simp]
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
@[simp]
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
node of `d`. It is closed (`SymplecticGeometry.StableMap.isClosed_sobolevDomain`). For finitely
many flags it has finite codimension (`SymplecticGeometry.StableMap.coFG_sobolevDomain`), at most
the number of flags times the dimension of `M`
(`SymplecticGeometry.StableMap.finrank_quotient_sobolevDomain_le`).

The two values at a node are compared in `E'`, which has a geometric meaning only where `u₀`
sends both points of the node to the same point of `M`; the definition does not assume this. -/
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

end SobolevDomain

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [FiniteDimensional ℝ E']
  {J : SmoothAlmostComplexStructure I M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Flag : Type*}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]

/-- A **splitting of the vertical linearization** at `(u₀, e₀)`, for the nodes `d`, the
perturbation term `η` and `u₀` smooth on each component (`hu₀`). With `f i` the restriction of
`u₀` to the component `C i` and `V i = (f i)^*(TM, J)`, a complex vector bundle with model fibre
`G`, it consists of

* on each component, a real Cauchy–Riemann operator `D i` on `V i` that sends smooth sections to
  smooth one-forms;
* a finite set `point` of points of the normalization;
* on each component, a real linear map `K i` from pairs of tangent vectors of `M` at the images
  of these points and a parameter direction to smooth `V i`-valued one-forms on `C i`, whose
  values are `(0,1)`-forms,

such that along every smooth family `t ↦ (u t, e t)` through `(u₀, e₀)` whose maps take equal
values at the two points of each node, the vertical linearization `linearization η u e` at
`⟨i, y⟩` is `D i ξ + K i ((∂_t u t x)_{x ∈ point}, ∂_t e t)` at `y` and `t = 0`, read in `TM`
through `fiberEquiv`, for `ξ` the section of `V i` given by the variation `∂_t u t` at `t = 0`
along `C i`. -/
@[ext]
structure LinearizationSplitting (d : NodalGluing.FlagPairData ι Flag C) (η : Perturbation C E J)
    (u₀ : (Σ i, C i) → M) (e₀ : E) (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) where
  /-- The operator on the sections of `(f i)^*(TM, J)` over the component `C i`. -/
  D (i : ι) : (Π y : C i, (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y) →
    Π y : C i,
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y
  /-- Each `D i` is a real Cauchy–Riemann operator. -/
  isRealCauchyRiemannOperator (i : ι) :
    IsRealCauchyRiemannOperator G (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) (D i)
  /-- Each `D i` sends smooth sections to smooth one-forms. -/
  contMDiffCovariantDerivativeOn (i : ι) : ContMDiffCovariantDerivativeOn G ∞ (D i) univ
  /-- The finitely many points at which the values of the variation enter. -/
  point : Finset (Σ i, C i)
  /-- The part of finite rank on the component `C i`, in the values of the variation at the
  points and the parameter direction. -/
  K (i : ι) : ((∀ x : point, TangentSpace I (u₀ x)) × E) →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯
  /-- The values of `K i` are `(0,1)`-forms. -/
  isZeroOneForm (i : ι) (p : (∀ x : point, TangentSpace I (u₀ x)) × E) (y : C i) :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm (K i p y)
  /-- Along a smooth family through `(u₀, e₀)` that respects the nodes, the vertical linearization
  on `C i` is `D i ξ` plus `K i` of the values of the variation at the points and of `∂_t e t` at
  `t = 0`. -/
  linearization_eq (u : ℝ → (Σ i, C i) → M) (e : ℝ → E) (hu0 : u 0 = u₀) (he0 : e 0 = e₀)
    (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e)
    (hn : ∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) (i : ι)
    (ξ : Π y : C i, (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y)
    (hξ : ∀ y, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (ξ y) =
      variation I u ⟨i, y⟩) (y : C i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    linearization η u e ⟨i, y⟩ v = (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
      (D i ξ y v + K i (fun x ↦ variation I u x, deriv e 0) y v)

namespace LinearizationSplitting

variable {G} {d : NodalGluing.FlagPairData ι Flag C} {η : Perturbation C E J} {e₀ : E}
  {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}

/-- The values of `K i` are smooth forms of type `(0,1)` on `C i`. -/
theorem K_mem_smoothZeroOneSections (S : LinearizationSplitting G d η u₀ e₀ hu₀) (i : ι)
    (p : (∀ x : S.point, TangentSpace I (u₀ x)) × E) :
    S.K i p ∈ smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber :=
  mem_smoothZeroOneSections_iff.2 (S.isZeroOneForm i p)

end LinearizationSplitting

end StableMap

end SymplecticGeometry

end

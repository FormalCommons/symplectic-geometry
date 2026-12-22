/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import SymplecticGeometry.Geometry.Symplectic.StableMap.VerticalLinearization
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density
import SymplecticGeometry.Analysis.Normed.Operator.Fredholm
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Geometry.Symplectic.StableMap.LinearizedOperator
import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Splittings of the vertical linearization and the node subspace of Sobolev sections

The vertical linearization `SymplecticGeometry.StableMap.linearization η u e` of the thickened
Cauchy–Riemann operator `(u, e) ↦ ∂bar_J u + η u e` is defined along families `t ↦ (u t, e t)`,
so it has no Sobolev extension of its own. This file gives the data, at a point `(u₀, e₀)` with
`u₀` smooth on each component `C i` of the normalization, that write it in the form
`(ξ, ė) ↦ D_i (ξ|_{C_i}) + K_i ((ξ x)_{x ∈ P}, ė)` on `C i`: an elliptic part plus a part of finite
rank.

Write `f i` for the restriction of `u₀` to the component `C i`, as a smooth map
(`SymplecticGeometry.StableMap.componentMap hu₀ i`, from
`SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization`).

* `SymplecticGeometry.StableMap.pullbackFormSection J G hu₀ i s hs`: a family `s` of real linear
  maps `T_y C_i → T_{u₀ ⟨i, y⟩} M`, smooth as a map `T C_i → TM`, read through the inverse of
  `fiberEquiv` as a smooth `V i`-valued one-form on `C i`, for `V i` the bundle below; its
  values are `(0,1)`-forms exactly where those of `s` are complex antilinear
  (`isZeroOneForm_pullbackFormSection_iff`). `pullbackFormSectionₗ J G hu₀ i T hT` is the same
  for a real linear family `T` of such maps, as a real linear map; the fields `K` of the
  splittings below are built from it.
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
* `SymplecticGeometry.StableMap.LinearizationSplitting.ofDelbarEqZero G h hη`: at a map `u₀` with
  `∂bar_J u₀ = 0` and the parameter `0`, for a perturbation term with `η u₀ · e` smooth on each
  component, the splitting with `D i` Tau Ceti's linearized operator
  `TauCeti.linearizedCauchyRiemannOperator (f i) J`, no points, and `K i (_, ė) = η u₀ · ė` on
  `C i`, read in `V i`. Its identity comes from the comparison
  `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_fiberEquiv_linearizedCauchyRiemannOperator`
  and from `SymplecticGeometry.StableMap.Perturbation.sectionDeriv_eq_toFun_deriv_of_eq_zero`: at
  the parameter `0` the derivative of the perturbation term along a family is `η u₀ · (∂_t e t)`,
  whatever the variation of the map.
  `LinearizationSplitting.ofDelbarEqZero_K_apply_eq_iff`: `K i (_, ė)` is a smooth form `σ`
  exactly when `σ`, read in `TM`, is `η u₀ · ė`; `K i` vanishes where `ė = 0`
  (`LinearizationSplitting.ofDelbarEqZero_K_apply_of_snd_eq_zero`), and everywhere for the zero
  perturbation (`LinearizationSplitting.ofDelbarEqZero_zero_K`). For the zero perturbation the
  hypothesis `hη` is `SymplecticGeometry.StableMap.Perturbation.contMDiff_zero_toFun_comp`, in
  `SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization`.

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

## The Sobolev realization of a splitting

For a splitting `S`, this file defines

* `SymplecticGeometry.StableMap.LinearizationSplitting.sobolevK S A p k i`: the map `K i`, with
  its smooth `(0,1)`-forms read as Sobolev `(0,1)`-forms of order `k` through Tau Ceti's
  `TauCeti.SobolevSection.ofContMDiffSection` (`TauCeti.smoothZeroOneSectionsToSobolev` is the
  case `k = 0`); it is continuous since its domain is finite-dimensional;
* `SymplecticGeometry.StableMap.LinearizationSplitting.pointEvalL`: the values of a family of
  Sobolev sections at the points of `S`, with the parameter direction;
* `SymplecticGeometry.StableMap.LinearizationSplitting.sobolevL S A p k hkp`: the continuous linear
  map from `sobolevDomain` to the Sobolev `(0,1)`-forms of order `k` on the components that sends
  `(w, ė)` to `D i (w i) + K i ((w x)_{x ∈ point}, ė)` on `C i`, with `D i` acting through Tau
  Ceti's `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`
  (`SymplecticGeometry.StableMap.LinearizationSplitting.sobolevL_apply`).

`SymplecticGeometry.StableMap.LinearizationSplitting.sobolevL_ofContMDiffSection`: on the Sobolev
sections of `C^{k+1}` sections that read as the variation of a smooth family respecting the nodes,
and on the parameter direction of that family, `sobolevL` gives the Sobolev forms of the vertical
linearization along the family. Its proof uses
`TauCeti.IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection`: the realization of
`D i` at order `k + 1` agrees with `D i` on `C^{k+1}` sections.

### Implementation notes

The two points of a node may lie on different components, and then the values there lie in
fibres of different bundles. All of these fibres are tangent spaces of `M`, and so `E'`, by
definition, and the values are compared in `E'` through
`TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`.

The real vector bundle structure of `f^*(TM, J)` is the restriction of scalars of its complex
one, the library's scoped instance `VectorBundle.ComplexToReal.vectorBundle`.

## Fredholm property and the cokernel

* `SymplecticGeometry.StableMap.LinearizationSplitting.isFredholm_sobolevL`: for finitely many
  components and nodes and `1 < p < ∞`, `sobolevL` is Fredholm.
* `SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel`: for
  `2 < p < ∞` and a finite set `Z` of points of the normalization, finitely many families of
  smooth `(0,1)`-forms supported away from `Z` give, with the range of `sobolevL` at order
  `W^{1,p} → L^p`, the whole space (`Codisjoint`). The range is closed of finite codimension,
  and the Sobolev forms of such families are dense
  (`TauCeti.dense_image_smoothZeroOneSectionsToSobolev_disjoint_tsupport` on each component),
  so `Submodule.exists_finset_subset_codisjoint_span_of_dense` gives finitely many.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 and Appendices B and C.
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
  rw [sobolevDomain_def, (sobolevNodeDiffL E A p k d hkp).toLinearMap.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fun_eq_nat_card_mul ℝ Flag E')

end SobolevDomain

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [FiniteDimensional ℝ E']
  {J : SmoothAlmostComplexStructure I M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Flag : Type*}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]

section PullbackFormSection

variable (J) in
/-- **A one-form along a component, read in `(f i)^*(TM, J)`.** Let `u₀` be smooth on each
component, `f i` its restriction to `C i`, and `s` a family of real linear maps
`T_y C_i → T_{u₀ ⟨i, y⟩} M` such that the map of total spaces `v ↦ (u₀ ⟨i, y⟩, s y v)` from
`T C_i` to `TM` is smooth, where `y` is the base point of `v`. This is the smooth one-form
`y ↦ (fiberEquiv y)⁻¹ ∘ s y` on `C i` with values in `(f i)^*(TM, J)`. -/
def pullbackFormSection (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι)
    (s : ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩))
    (hs : ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, s v.proj v.snd⟩ : TangentBundle I M)) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯ :=
  ⟨_, (J.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff G (componentMap hu₀ i).contMDiff s).2
    (hs.congr fun v ↦ by rw [componentMap_apply])⟩

variable {G} {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩} {i : ι}
  {s : ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩)}
  {hs : ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
    (⟨u₀ ⟨i, v.proj⟩, s v.proj v.snd⟩ : TangentBundle I M)}

/-- `pullbackFormSection`, read in `TM` through `fiberEquiv`, is the family it is built from. -/
@[simp]
theorem fiberEquiv_pullbackFormSection_apply (y : C i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
        (pullbackFormSection J G hu₀ i s hs y v) = s y v :=
  ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y).apply_symm_apply _

/-- A smooth form `σ` is `pullbackFormSection` of `s` exactly when `σ`, read in `TM` through
`fiberEquiv`, is `s`. -/
theorem pullbackFormSection_eq_iff
    {σ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯} :
    pullbackFormSection J G hu₀ i s hs = σ ↔
      ∀ y v, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (σ y v) = s y v := by
  refine ⟨fun hσ y v ↦ by rw [← hσ, fiberEquiv_pullbackFormSection_apply], fun hσ ↦ ?_⟩
  refine ContMDiffSection.ext fun y ↦ ContinuousLinearMap.ext fun v ↦
    ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y).injective ?_
  rw [fiberEquiv_pullbackFormSection_apply, hσ]

/-- A value of `pullbackFormSection` of `s` is a `(0,1)`-form exactly when the corresponding
value of `s` is complex antilinear for `J`. -/
theorem isZeroOneForm_pullbackFormSection_iff (y : C i) :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm
        (pullbackFormSection J G hu₀ i s hs y) ↔
      IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).almostComplexStructureAt
          y).toLinearMap
        (J.almostComplexStructureAt (u₀ ⟨i, y⟩)).toLinearMap (s y).toLinearMap :=
  componentMap_apply hu₀ i y ▸
    J.isZeroOneForm_pullback_fiberEquiv_symm_comp_iff _ (componentMap hu₀ i) (s y)

variable (J G) in
/-- **A linear family of one-forms along a component, read in `(f i)^*(TM, J)`.** For a real
linear map `T` from a real vector space `P` to the families of real linear maps
`T_y C_i → T_{u₀ ⟨i, y⟩} M`, each value of which is smooth in the sense of
`pullbackFormSection`, the real linear map `q ↦ pullbackFormSection (T q)` into the smooth
`(f i)^*(TM, J)`-valued one-forms on `C i`. -/
def pullbackFormSectionₗ (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι)
    {P : Type*} [AddCommMonoid P] [Module ℝ P]
    (T : P →ₗ[ℝ] ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩))
    (hT : ∀ q, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, T q v.proj v.snd⟩ : TangentBundle I M)) :
    P →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯ where
  toFun q := pullbackFormSection J G hu₀ i (T q) (hT q)
  -- Each side is read in `TM` through `fiberEquiv`; the two sums, and the two scalar multiples,
  -- are taken in `TangentSpace I (u₀ ⟨i, y⟩)` and in the fibre of the pull-back of `TM`, which is
  -- the same space with instances that agree only up to unfolding.
  map_add' q q' := pullbackFormSection_eq_iff.2 fun y v ↦ by simp; rfl
  map_smul' c q := pullbackFormSection_eq_iff.2 fun y v ↦ by simp; rfl

/-- `pullbackFormSectionₗ` at `q` is `pullbackFormSection` of `T q`. -/
@[simp]
theorem pullbackFormSectionₗ_apply {P : Type*} [AddCommMonoid P] [Module ℝ P]
    {T : P →ₗ[ℝ] ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩)}
    {hT : ∀ q, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, T q v.proj v.snd⟩ : TangentBundle I M)} (q : P) :
    pullbackFormSectionₗ J G hu₀ i T hT q = pullbackFormSection J G hu₀ i (T q) (hT q) :=
  (rfl)

/-- `pullbackFormSectionₗ` at `q`, read in `TM` through `fiberEquiv`, is `T q`. Unlike
`pullbackFormSectionₗ_apply`, this applies where the domain `P` is written in another form. -/
theorem fiberEquiv_pullbackFormSectionₗ_apply {P : Type*} [AddCommMonoid P] [Module ℝ P]
    {T : P →ₗ[ℝ] ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩)}
    {hT : ∀ q, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, T q v.proj v.snd⟩ : TangentBundle I M)} (q : P) (y : C i)
    (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
        (pullbackFormSectionₗ J G hu₀ i T hT q y v) = T q y v := by
  rw [pullbackFormSectionₗ_apply, fiberEquiv_pullbackFormSection_apply]

/-- A value of `pullbackFormSectionₗ` at `q` is a `(0,1)`-form exactly when the corresponding
value of `T q` is complex antilinear for `J`. -/
theorem isZeroOneForm_pullbackFormSectionₗ_apply_iff {P : Type*} [AddCommMonoid P] [Module ℝ P]
    {T : P →ₗ[ℝ] ∀ y : C i, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩)}
    {hT : ∀ q, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, T q v.proj v.snd⟩ : TangentBundle I M)} (q : P) (y : C i) :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm
        (pullbackFormSectionₗ J G hu₀ i T hT q y) ↔
      IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).almostComplexStructureAt
          y).toLinearMap
        (J.almostComplexStructureAt (u₀ ⟨i, y⟩)).toLinearMap (T q y).toLinearMap := by
  rw [pullbackFormSectionₗ_apply, isZeroOneForm_pullbackFormSection_iff]

end PullbackFormSection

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

section OfDelbarEqZero

variable [I.Boundaryless]

variable (G) in
/-- **The splitting at a zero of `∂bar_J`.** Let `u₀` be smooth on each component and
pseudoholomorphic, `∂bar_J u₀ = 0`, and let the perturbation term `η u₀ · e` be smooth on each
component for every parameter `e`. Then at `(u₀, 0)` the vertical linearization splits with
`D i` Tau Ceti's linearized Cauchy–Riemann operator `D_{f i}` of the restriction `f i` of `u₀` to
`C i` (`TauCeti.linearizedCauchyRiemannOperator`), no points, and `K i (_, ė)` the one-form
`η u₀ · ė` on `C i`, read in `(f i)^*(TM, J)`: at the parameter `0` the derivative of the
perturbation term along a family does not see the variation of the map
(`SymplecticGeometry.StableMap.Perturbation.sectionDeriv_eq_toFun_deriv_of_eq_zero`).

The operators `D i` are the operator `D_u` of McDuff–Salamon, Proposition 3.1.1, and this is the
splitting that Pardon's proof of Lemma 9.2.9 uses at a stable map. -/
def ofDelbarEqZero (h : ∀ z, delbar J u₀ z = 0)
    (hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M)) :
    LinearizationSplitting G d η u₀ 0 hu₀ :=
  -- Each restriction of `u₀` is pseudoholomorphic.
  have hf (i : ι) : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
      (componentMap hu₀ i) := by
    rw [show ⇑(componentMap hu₀ i) = fun y ↦ u₀ ⟨i, y⟩ from funext (componentMap_apply hu₀ i)]
    exact (forall_delbar_mk_eq_zero_iff ((hu₀ i).mdifferentiable (by simp))).1 fun x ↦ h ⟨i, x⟩
  { D i := linearizedCauchyRiemannOperator (componentMap hu₀ i) J
    isRealCauchyRiemannOperator i :=
      isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator (G := G)
        (f := componentMap hu₀ i) (J := J) (hf i)
    contMDiffCovariantDerivativeOn i :=
      contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator (G := G)
        (f := componentMap hu₀ i) (J := J) (hf i)
    point := ∅
    K i := pullbackFormSectionₗ J G hu₀ i
      ((LinearMap.pi fun y ↦ (η.toFun u₀ ⟨i, y⟩).toLinearMap) ∘ₗ LinearMap.snd ℝ _ E)
      fun p ↦ by simpa using hη i p.2
    isZeroOneForm i p y := by
      rw [pullbackFormSectionₗ_apply, isZeroOneForm_pullbackFormSection_iff]
      simpa using η.isComplexAntilinear u₀ ⟨i, y⟩ p.2
    linearization_eq u e hu0 he0 hu he _hn i ξ hξ y v := by
      subst hu0
      have hD := sectionDeriv_delbar_eq_fiberEquiv_linearizedCauchyRiemannOperator J hu
        (h ⟨i, y⟩) (componentMap_apply hu₀ i) hξ v
      rw [linearization_eq_add η hu he, η.sectionDeriv_eq_toFun_deriv_of_eq_zero hu he he0,
        map_add, ← hD]
      -- The sum is of maps between tangent spaces, which `add_apply` matches only up to unfolding.
      refine (add_apply _ _ _).trans (congrArg (_ + ·) ?_)
      simp only [pullbackFormSectionₗ_apply, fiberEquiv_pullbackFormSection_apply,
        LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.pi_apply,
        ContinuousLinearMap.coe_coe] }

variable {h : ∀ z, delbar J u₀ z = 0}
  {hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
    fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M)}

/-- The operators of `ofDelbarEqZero` are Tau Ceti's linearized Cauchy–Riemann operators of the
restrictions of `u₀`. -/
@[simp]
theorem ofDelbarEqZero_D (i : ι) :
    (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).D i =
      linearizedCauchyRiemannOperator (componentMap hu₀ i) J :=
  (rfl)

/-- `ofDelbarEqZero` has no points. -/
@[simp]
theorem ofDelbarEqZero_point : (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).point = ∅ :=
  (rfl)

/-- The part of finite rank of `ofDelbarEqZero` at `(_, ė)` is the perturbation term `η u₀ · ė`
on `C i`, read in `(f i)^*(TM, J)`. -/
@[simp]
theorem fiberEquiv_ofDelbarEqZero_K_apply (i : ι)
    (p : (∀ x : (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).point, TangentSpace I (u₀ x)) × E)
    (y : C i)
    (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
        ((ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).K i p y v) =
      η.toFun u₀ ⟨i, y⟩ p.2 v :=
  fiberEquiv_pullbackFormSectionₗ_apply p y v

/-- The part of finite rank of `ofDelbarEqZero` at `(_, ė)` is the smooth form `σ` exactly when
`σ`, read in `TM` through `fiberEquiv`, is the perturbation term `η u₀ · ė` on `C i`. -/
theorem ofDelbarEqZero_K_apply_eq_iff (i : ι)
    (p : (∀ x : (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).point, TangentSpace I (u₀ x)) × E)
    (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯) :
    (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).K i p = σ ↔
      ∀ y v, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (σ y v) =
        η.toFun u₀ ⟨i, y⟩ p.2 v := by
  refine ⟨fun hσ y v ↦ by rw [← hσ, fiberEquiv_ofDelbarEqZero_K_apply], fun hσ ↦ ?_⟩
  refine ContMDiffSection.ext fun y ↦ ContinuousLinearMap.ext fun v ↦
    ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y).injective ?_
  rw [fiberEquiv_ofDelbarEqZero_K_apply, hσ]

/-- The part of finite rank of `ofDelbarEqZero` vanishes at a pair whose parameter variation is
`0`. -/
theorem ofDelbarEqZero_K_apply_of_snd_eq_zero (i : ι)
    {p : (∀ x : (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).point, TangentSpace I (u₀ x)) × E}
    (hp : p.2 = 0) :
    (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).K i p = 0 := by
  -- The zero of the fibre of the pull-back of `TM` is that of `TM` only up to unfolding.
  refine (ofDelbarEqZero_K_apply_eq_iff i p 0).2 fun _ _ ↦ ?_
  simp [hp]
  rfl

/-- For the zero perturbation, the part of finite rank of `ofDelbarEqZero` vanishes. -/
@[simp]
theorem ofDelbarEqZero_zero_K
    {hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, (0 : Perturbation C E J).toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ :
          TangentBundle I M)} (i : ι) :
    (ofDelbarEqZero G (d := d) (hu₀ := hu₀) h hη).K i = 0 :=
  -- As above, the two zeros agree only up to unfolding.
  LinearMap.ext fun p ↦ (ofDelbarEqZero_K_apply_eq_iff i p 0).2 fun _ _ ↦ by simp; rfl

end OfDelbarEqZero

end LinearizationSplitting

section Sobolev

open MeasureTheory

variable [∀ i, T2Space (C i)] [FiniteDimensional ℝ E] {d : NodalGluing.FlagPairData ι Flag C}
  {η : Perturbation C E J} {e₀ : E} {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}
  (A : ∀ i, FiniteBundleAtlas ℂ (C i) G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

variable {G}

omit [∀ i, T2Space (C i)] [FiniteDimensional ℝ E] in
variable {A p k} in
/-- The Sobolev sections of `C^{k+1}` sections `ξ i` that read as the variation of a family whose
maps take equal values at the two points of each node, with any parameter direction, lie in the
node subspace. -/
theorem ofContMDiffSection_mem_sobolevDomain (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
    {u : ℝ → (Σ i, C i) → M}
    (hn : ∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f))
    {ξ : ∀ i, Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber⟯}
    (hξ : ∀ i y, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (ξ i y) =
      variation I u ⟨i, y⟩) (ė : E) :
    ((fun i ↦ SobolevSection.ofContMDiffSection (A i) volume p (k + 1) (ξ i)), ė) ∈
      sobolevDomain E A p k d hkp := by
  refine mem_sobolevDomain_iff.2 fun f ↦ ?_
  simp only [sobolevEvalL_apply, SobolevSection.toSection_ofContMDiffSection,
    SmoothAlmostComplexStructure.pullbackFiberEquivModel_apply, hξ]
  exact variation_fstPoint_eq hn f

namespace LinearizationSplitting

/-- The part of finite rank `K i` of a splitting, with its smooth `(0,1)`-forms read as Sobolev
`(0,1)`-forms of order `k` on `C i`. It is continuous since its domain is finite-dimensional. -/
def sobolevK (S : LinearizationSplitting G d η u₀ e₀ hu₀) (i : ι) :
    ((∀ x : S.point, TangentSpace I (u₀ x)) × E) →L[ℝ] zeroOneSobolevSections (A i) volume p k :=
  LinearMap.toContinuousLinearMap <|
    ((SobolevSection.ofContMDiffSection (A i).tangentHom volume p k).comp
      ((ContMDiffSection.ofLE (by simp)).comp (S.K i))).codRestrict _ fun x ↦
        ofContMDiffSection_mem_zeroOneSobolevSections fun y ↦ by
          simpa only [LinearMap.comp_apply, ContMDiffSection.coe_ofLE] using S.isZeroOneForm i x y

omit [∀ i, T2Space (C i)] in
/-- `sobolevK` is the Sobolev form of order `k` of the smooth form `K i x`. -/
theorem coe_sobolevK (S : LinearizationSplitting G d η u₀ e₀ hu₀) (i : ι)
    (x : (∀ x : S.point, TangentSpace I (u₀ x)) × E) :
    (S.sobolevK A p k i x : SobolevSection (A i).tangentHom volume p k) =
      SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
        (ContMDiffSection.ofLE (by simp) (S.K i x)) :=
  (rfl)

/-- The values at the points of `S` of a family of Sobolev sections of order `k + 1`, one on each
component, read in the tangent spaces of `M` (`SymplecticGeometry.StableMap.sobolevEvalL`), together
with the parameter direction: the argument of the parts `K i` in the Sobolev realization. -/
def pointEvalL (S : LinearizationSplitting G d η u₀ e₀ hu₀)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    ((∀ i, SobolevSection (A i) volume p (k + 1)) × E) →L[ℝ]
      (∀ x : S.point, TangentSpace I (u₀ x)) × E :=
  ((ContinuousLinearMap.pi fun x : S.point ↦ sobolevEvalL A p k hkp (x : Σ i, C i)) ∘L
    ContinuousLinearMap.fst ℝ _ E).prod (ContinuousLinearMap.snd ℝ _ E)

omit [∀ i, T2Space (C i)] [FiniteDimensional ℝ E] in
/-- The values at the points of `S`, and the parameter direction. -/
@[simp]
theorem pointEvalL_apply (S : LinearizationSplitting G d η u₀ e₀ hu₀)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E) :
    S.pointEvalL A p k hkp x =
      (fun z : S.point ↦ (sobolevEvalL A p k hkp (z : Σ i, C i) x.1 : TangentSpace I (u₀ z)),
        x.2) :=
  (rfl)

/-- The Sobolev realization of the vertical linearization given by a splitting `S`: the continuous
linear map from the node subspace of Sobolev sections of order `k + 1` to the Sobolev
`(0,1)`-forms of order `k` on the components, that sends `(w, ė)` to
`D i (w i) + K i ((w x)_{x ∈ point}, ė)` on `C i`. Here `D i` acts through its realization
`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`, the values of `w` at the points are those of
its continuous representatives (`pointEvalL`), and the smooth forms of `K i` are read as Sobolev
forms (`sobolevK`). -/
def sobolevL (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    sobolevDomain E A p k d hkp →L[ℝ] ∀ i, zeroOneSobolevSections (A i) volume p k :=
  (ContinuousLinearMap.pi fun i ↦
    ((S.isRealCauchyRiemannOperator i).sobolevSuccL (A i) (S.contMDiffCovariantDerivativeOn i)
        volume p k ∘L
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ SobolevSection (A i) volume p (k + 1)) i ∘L
          ContinuousLinearMap.fst ℝ _ E) :
        ((∀ i, SobolevSection (A i) volume p (k + 1)) × E) →L[ℝ]
          zeroOneSobolevSections (A i) volume p k) +
      S.sobolevK A p k i ∘L S.pointEvalL A p k hkp) ∘L
    (sobolevDomain E A p k d hkp).subtypeL

/-- On `C i`, the Sobolev realization sends `(w, ė)` to the realization of `D i` at `w i` plus
`K i` of the values of `w` at the points and of `ė`, read as a Sobolev form. -/
theorem sobolevL_apply (S : LinearizationSplitting G d η u₀ e₀ hu₀)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (x : sobolevDomain E A p k d hkp) (i : ι) :
    S.sobolevL A p k hkp x i =
      (S.isRealCauchyRiemannOperator i).sobolevSuccL (A i) (S.contMDiffCovariantDerivativeOn i)
          volume p k ((x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E).1 i) +
        S.sobolevK A p k i (fun z : S.point ↦ (sobolevEvalL A p k hkp (z : Σ i, C i)
          (x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E).1 : TangentSpace I (u₀ z)),
          (x : (∀ i, SobolevSection (A i) volume p (k + 1)) × E).2) :=
  (rfl)

/-- **Agreement with the linearization on smooth sections.** Let `t ↦ (u t, e t)` be a smooth
family through `(u₀, e₀)` whose maps take equal values at the two points of each node, so that its
first-order data are a realized pair (`SymplecticGeometry.StableMap.IsRealizedAt`), and let the
`C^{k+1}` sections `ξ i` of `f_i^*(TM, J)` read as its variation along each component. If the
`Cᵏ` one-forms `σ i` read as the vertical linearization along the family, then the Sobolev
realization sends the pair of the Sobolev sections of the `ξ i` and `∂_t e t` at `t = 0` to the
Sobolev forms of the `σ i`. -/
theorem sobolevL_ofContMDiffSection (S : LinearizationSplitting G d η u₀ e₀ hu₀)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) {u : ℝ → (Σ i, C i) → M} {e : ℝ → E}
    (hu0 : u 0 = u₀) (he0 : e 0 = e₀) (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e)
    (hn : ∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f))
    {ξ : ∀ i, Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber⟯}
    (hξ : ∀ i y, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (ξ i y) =
      variation I u ⟨i, y⟩)
    {σ : ∀ i, Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯}
    (hσ : ∀ i y v, (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (σ i y v) =
      linearization η u e ⟨i, y⟩ v) (i : ι) :
    (S.sobolevL A p k hkp
        ⟨_, ofContMDiffSection_mem_sobolevDomain (A := A) hkp hn hξ (deriv e 0)⟩ i :
        SobolevSection (A i).tangentHom volume p k) =
      SobolevSection.ofContMDiffSection (A i).tangentHom volume p k (σ i) := by
  have hval : (fun z : S.point ↦ sobolevEvalL A p k hkp (z : Σ i, C i)
      (fun i ↦ SobolevSection.ofContMDiffSection (A i) volume p (k + 1) (ξ i))) =
      fun z : S.point ↦ (variation I u (z : Σ i, C i) : E') := by
    funext z
    rw [sobolevEvalL_apply, SobolevSection.toSection_ofContMDiffSection,
      SmoothAlmostComplexStructure.pullbackFiberEquivModel_apply, hξ]
  set κ : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯ :=
    ContMDiffSection.ofLE (by simp) (S.K i (fun z ↦ variation I u z, deriv e 0)) with hκ
  have hD : ∀ y, S.D i (ξ i) y = (σ i - κ) y := fun y ↦ ContinuousLinearMap.ext fun v ↦
    (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y |>.injective <| by
      have h := S.linearization_eq u e hu0 he0 hu he hn i (ξ i) (hξ i) y v
      rw [map_add, ← hσ] at h
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, map_sub, h,
        hκ, ContMDiffSection.coe_ofLE, add_sub_cancel_right]
  have hsum : σ i - κ + κ = σ i := ContMDiffSection.ext fun y ↦ by
    rw [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      sub_add_cancel]
  rw [sobolevL_apply, Submodule.coe_add, coe_sobolevK, hval,
    IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection _ _ _ _ _ _ hD,
    ← hκ, ← map_add, hsum]

/-- **The Sobolev realization is Fredholm.** For finitely many components and nodes and
`1 < p < ∞`, the Sobolev realization `sobolevL` of a splitting, from the node subspace of
Sobolev sections of order `k + 1` to the Sobolev `(0,1)`-forms of order `k`, is a Fredholm
operator. -/
theorem isFredholm_sobolevL [Finite ι] [Finite Flag] (S : LinearizationSplitting G d η u₀ e₀ hu₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    (S.sobolevL A p k hkp).IsFredholm := by
  have hD (i : ι) : ((S.isRealCauchyRiemannOperator i).sobolevSuccL (A i)
      (S.contMDiffCovariantDerivativeOn i) volume p k).IsFredholm :=
    IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL (A i)
    (S.isRealCauchyRiemannOperator i) (S.contMDiffCovariantDerivativeOn i) hp hp_top k
  exact ContinuousLinearMap.isFredholm_of_apply_eq_piMap_fst_add
    (isClosed_sobolevDomain E A p k d hkp) hD
    (K := (ContinuousLinearMap.pi fun i ↦ S.sobolevK A p k i) ∘L S.pointEvalL A p k hkp)
    (LinearMap.HasFiniteRange.of_finite_dom.comp_right _) fun x i ↦ sobolevL_apply A p k S hkp x i

/-- **Finitely many smooth forms supported away from a finite set span a cokernel.** For finitely
many components and nodes, `2 < p < ∞` and a finite set `Z` of points of the normalization, there
are finitely many families `σ` of smooth `(0,1)`-forms, `σ i` on the component `C i`, whose closed
supports miss the points of `Z` on `C i`, such that the range of the Sobolev realization
`W^{1,p} → L^p` of a splitting and the span of the Sobolev forms of these families together are
the whole space of Sobolev `(0,1)`-forms of order `0`. The span need not be a complement of the
range: the two may meet. -/
theorem exists_finite_span_cokernel [Finite ι] [Finite Flag]
    (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 2 < p) (hp_top : p ≠ ⊤)
    (Z : Set (Σ i, C i)) (hZ : Z.Finite) :
    ∃ s : Finset (∀ i,
        smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber),
      (∀ σ ∈ s, ∀ i, Disjoint (σ i).val.tsupport (Sigma.mk i ⁻¹' Z)) ∧
      Codisjoint (S.sobolevL A p 0 (by simpa using hp)).range (Submodule.span ℝ
        ((fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)) '' (s : Set (∀ i,
          smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)))) := by
  classical
  set Φ : (∀ i, smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber) →
      ∀ i, zeroOneSobolevSections (A i) volume p 0 :=
    fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)
  have hT := S.isFredholm_sobolevL A p 0 (ENNReal.one_lt_two.trans hp) hp_top (by simpa using hp)
  -- The Sobolev forms of the families of forms supported away from `Z` are dense, componentwise
  -- by the density of smooth forms supported away from a finite set.
  have hdense : Dense (Φ '' {σ | ∀ i, Disjoint (σ i).val.tsupport (Sigma.mk i ⁻¹' Z)}) := by
    refine (dense_pi univ fun i _ ↦ dense_image_smoothZeroOneSectionsToSobolev_disjoint_tsupport
      (A i) hp_top (hZ.preimage sigma_mk_injective.injOn)).mono ?_
    intro y hy
    choose σ hσ hσy using fun i ↦ hy i (mem_univ i)
    exact ⟨σ, hσ, funext hσy⟩
  have := hT.finite_coker
  obtain ⟨t, htD, ht⟩ := Submodule.exists_finset_subset_codisjoint_span_of_dense hT.isClosed_range
    hdense
  obtain ⟨s, hsD, rfl⟩ := Finset.subset_set_image_iff.1 htD
  exact ⟨s, hsD, by rwa [Finset.coe_image] at ht⟩

end LinearizationSplitting

end Sobolev

end StableMap

end SymplecticGeometry

end

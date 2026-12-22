/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# Regularity and the Sobolev realization of the linearization

Let `S` be a splitting of the vertical linearization at `(u₀, e₀)`
(`SymplecticGeometry.StableMap.LinearizationSplitting`), and `S.sobolevL A p k hkp` its Sobolev
realization, from the node subspace of Sobolev sections of order `k + 1` to the Sobolev
`(0,1)`-forms of order `k` on the components. This file compares the regularity of `(u₀, e₀)`
(`SymplecticGeometry.StableMap.IsRegularAt`), which asks for the surjectivity of the
linearization on smooth sections, with the surjectivity of `S.sobolevL`.

* `SymplecticGeometry.StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`: for
  finitely many components and nodes and `1 < p < ∞`, at a regular point the Sobolev realization
  is onto.
* `SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_of_surjective_sobolevL`: for
  `M` σ-compact, Hausdorff and boundaryless, at a zero of the thickened operator whose map agrees
  at the nodes, surjectivity of the Sobolev realization gives regularity.
* `SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_iff_surjective_sobolevL`: the
  two together, the Sobolev form of regularity.
* `SymplecticGeometry.StableMap.LinearizationSplitting.surjective_sobolevL_ofDelbarEqZero`: at a
  zero `u₀` of `∂bar_J`, the Sobolev realization `W^{1,p} → L^p` of the splitting
  `ofDelbarEqZero` of a perturbation term `η` is onto if `η u₀` reaches finitely many smooth
  `(0,1)`-forms that span a cokernel of the realization for the zero perturbation.
* `SymplecticGeometry.StableMap.LinearizationSplitting.range_sobolevL_ofDelbarEqZero_zero_eq`: the
  range of the realization of `ofDelbarEqZero` for the zero perturbation is the same for every
  finite-dimensional parameter space, so a cokernel found for one parameter space serves for any.
* `SymplecticGeometry.StableMap.LinearizationSplitting.isRegularAt_of_codisjoint`: at such a
  zero `u₀` whose values agree at the nodes, on `M` σ-compact, Hausdorff and boundaryless, if
  `η u₀` reaches finitely many smooth `(0,1)`-forms that span a cokernel of the realization for
  the zero perturbation over any parameter space, then `(u₀, 0)` is a regular point of `η`.

It first reads the variation of a smooth family through `u₀` in the bundles
`V i = (f i)^*(TM, J)` on the components, as `sobolevL` reads sections:
`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_fiberEquiv_symm_variation` says that it
is a smooth section of `V i`. The translations, in both directions, between smooth
`V i`-valued `(0,1)`-forms and the smooth antilinear sections along `u₀` that `IsRegularAt`
reads, and between smooth sections of `V i` and of `TM` along `u₀`, are the general ones of
`Manifold/AlmostComplex/PullbackFiber`.

The proof is that of Pardon's Lemma 9.2.9. The range of `S.sobolevL` is closed, since it is
Fredholm (`SymplecticGeometry.StableMap.LinearizationSplitting.isFredholm_sobolevL`). A family
`σ` of smooth `(0,1)`-forms, one on each component, read in `TM` through `fiberEquiv`, is a smooth
antilinear section along `u₀`; at a regular point it is the vertical linearization along a smooth
family through `(u₀, e₀)` that respects the nodes. The variation of this family, read in the
bundles `V i`, is sent by `S.sobolevL` to the Sobolev forms of `σ`
(`SymplecticGeometry.StableMap.LinearizationSplitting.sobolevL_ofContMDiffSection`). These forms
are dense, by Tau Ceti's `TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections` on each
component, so the closed range is everything. The last step is that of the surjectivity in Tau
Ceti's `bijective_torusCauchyRiemannSobolevL_phase` (`Symplectic/JHolomorphic/Normal/Torus/Index`),
where a closed range contains the dense set of Sobolev forms of smooth forms.

The converse is the other half of the same proof, through smooth range regularity at order
`k + 1`, the library's
`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection`
(`Manifold/VectorBundle/Sobolev/CauchyRiemann/HigherOrder`).
A smooth antilinear section along `u₀` is read on each component as a smooth `(0,1)`-form `σ i`
with values in `V i`, and a preimage `(w, ė)` of their Sobolev forms is taken. On `C i`,
`D i (w i)` is then the Sobolev form of the smooth form `σ i - K i (...)`, so `w i` is the
Sobolev section of a smooth section, and these agree at the nodes since `w` lies in the node
subspace. With `ė` they form a realized pair
(`SymplecticGeometry.StableMap.isRealizedAt_of_contMDiff`), and along a family that realizes it
the vertical linearization is `σ` by the identity of the splitting
(`SymplecticGeometry.StableMap.LinearizationSplitting.exists_linearization_eq_of_sobolevL_eq`).

The surjectivity at a zero of `∂bar_J` compares two splittings `ofDelbarEqZero`, for `η` and for
the zero perturbation. They have the same operators `D i`, so their realizations of the `D i`
agree (`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL_congr_of_eq`), and the part of finite
rank of the first sends a parameter `e` to the Sobolev forms of `η u₀ · e`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Theorems C.1.10 and C.2.3.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace StableMap

open TauCeti MeasureTheory

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u₀ : (Σ i, C i) → M}
  [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [FiniteDimensional ℝ E']
  {J : SmoothAlmostComplexStructure I M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Flag : Type*}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
  {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}

/-- **The variation as a smooth section of the pulled back bundle.** On the component `C i`, the
variation of a smooth family `u` with `u 0 = u₀`, read in the bundle `(f i)^*(TM, J)` through the
inverse of `fiberEquiv`, is a smooth section. -/
theorem IsSmoothFamily.contMDiff_fiberEquiv_symm_variation {u : ℝ → (Σ i, C i) → M}
    (hu : IsSmoothFamily I u) (hu0 : u 0 = u₀) (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ fun y : C i ↦
      TotalSpace.mk' G (E := (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber) y
        (((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y).symm
          (variation I u ⟨i, y⟩)) := by
  subst hu0
  exact J.contMDiff_pullback_fiberEquiv_symm G (componentMap hu₀ i).contMDiff
    ((hu.contMDiff_variation i).congr fun y ↦ by rw [componentMap_apply])

section Sobolev

variable [∀ i, T2Space (C i)] [FiniteDimensional ℝ E] {d : NodalGluing.FlagPairData ι Flag C}
  {η : Perturbation C E J} {e₀ : E}
  (A : ∀ i, FiniteBundleAtlas ℂ (C i) G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace LinearizationSplitting

/-- **At a regular point the Sobolev realization is onto.** For finitely many components and
nodes, `1 < p < ∞` and `2 < (k + 1) p`, if `(u₀, e₀)` is a regular point of the thickened
Cauchy–Riemann operator, then the Sobolev realization `sobolevL` of a splitting at `(u₀, e₀)`,
from the node subspace of Sobolev sections of order `k + 1` to the Sobolev `(0,1)`-forms of
order `k` on the components, is surjective.

This is one direction of the equivalence in Pardon's proof of Lemma 9.2.9, which works with
`W^{1,p}`, `p > 2`, the case `k = 0` here. -/
theorem surjective_sobolevL_of_isRegularAt [Finite ι] [Finite Flag]
    (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (h : IsRegularAt d η u₀ e₀) :
    Function.Surjective (S.sobolevL A p k hkp) := by
  have hclosed := (S.isFredholm_sobolevL A p k hp hp_top hkp).isClosed_range
  -- The families of Sobolev forms of smooth `(0,1)`-forms, one on each component.
  set D : Set (∀ i, zeroOneSobolevSections (A i) volume p k) := {w | ∀ i,
      ∃ σ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
        TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯,
        (∀ y, (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm (σ y)) ∧
          (w i : SobolevSection (A i).tangentHom volume p k) =
            SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
              (ContMDiffSection.ofLE ENat.LEInfty.out σ)}
  have hdense : Dense D := by
    refine (dense_pi univ fun i _ ↦
      dense_ofContMDiffSection_zeroOneSobolevSections (A i) volume k hp_top).mono ?_
    intro w hw i
    exact hw i (mem_univ i)
  -- Each of them is in the range: read in `TM`, it is the vertical linearization along a smooth
  -- family that respects the nodes, and `sobolevL` sends the variation of that family to it.
  have hsub : D ⊆ range (S.sobolevL A p k hkp) := by
    intro w hw
    choose σ hσ hw using hw
    obtain ⟨u, e, hu0, he0, hu, he, hn, hlin⟩ := (isRegularAt_iff.1 h).2.2
      (fun z ↦ (((J.pullbackComplexStructure (componentMap hu₀ z.1)).fiberEquiv z.2 :
          _ →L[ℝ] ((componentMap hu₀ z.1 : C z.1 → M) *ᵖ (TangentSpace I)) z.2).comp
        (σ z.1 z.2) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z)))
      -- The general lemmas have the base point `componentMap hu₀ i y`, which is `u₀ ⟨i, y⟩` by
      -- `componentMap_apply`; for smoothness, `σ i` is the inverse of `fiberEquiv` composed with
      -- its reading in `TM`.
      (fun i ↦ ((J.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff G
          (componentMap hu₀ i).contMDiff fun y ↦
            ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y :
              _ →L[ℝ] ((componentMap hu₀ i : C i → M) *ᵖ (TangentSpace I)) y).comp (σ i y)).1
          ((σ i).contMDiff.congr fun y ↦ congrArg _ (ContinuousLinearMap.ext fun v ↦
            ContinuousLinearEquiv.symm_apply_apply _ _))).congr fun v ↦ by
        rw [componentMap_apply])
      (fun z ↦ componentMap_apply hu₀ z.1 z.2 ▸
        (J.isZeroOneForm_pullback_fiberEquiv_symm_comp_iff _ (componentMap hu₀ z.1) _).1 <| by
          convert hσ z.1 z.2 using 1
          exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearEquiv.symm_apply_apply _ _)
    let ξ (i : ι) : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
        (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber⟯ :=
      ⟨_, (hu.contMDiff_fiberEquiv_symm_variation hu0 i).of_le (by simp)⟩
    have hξ (i : ι) (y : C i) : (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
        (ξ i y) = variation I u ⟨i, y⟩ :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    refine ⟨⟨_, ofContMDiffSection_mem_sobolevDomain (A := A) hkp hn hξ (deriv e 0)⟩,
      funext fun i ↦ Subtype.ext ?_⟩
    rw [S.sobolevL_ofContMDiffSection A p k hkp hu0 he0 hu he hn hξ
      (σ := fun i ↦ ContMDiffSection.ofLE ENat.LEInfty.out (σ i))
      (fun i y v ↦ by
        rw [hlin, ContMDiffSection.coe_ofLE, ← ContinuousLinearEquiv.coe_coe]
        -- As above, the composite is typed into `TangentSpace I (u₀ ⟨i, y⟩)`.
        exact (ContinuousLinearMap.comp_apply _ _ _).symm) i, hw i]
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hclosed
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)

/-- **Smooth preimages under the Sobolev realization.** On a σ-compact Hausdorff boundaryless
manifold `M` modelled on a finite-dimensional space, let `u₀` take equal values at the two points
of each node, and let `1 < p` and `2 < (k + 1) p`. If the Sobolev realization `sobolevL` of a
splitting at `(u₀, e₀)` sends a pair `x` of the node subspace to the Sobolev forms of smooth
one-forms `σ i` with values in the bundles `(f i)^*(TM, J)`, then there is a smooth family
`t ↦ (u t, e t)` through `(u₀, e₀)` whose maps take equal values at the two points of each node,
along which the vertical linearization on `C i` is `σ i`, read in `TM` through `fiberEquiv`.

By smooth range regularity the sections of `x` are those of smooth sections, which agree at the
nodes, and the family realizes them with the parameter direction of `x`. -/
theorem exists_linearization_eq_of_sobolevL_eq [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f))
    (σ : ∀ i, Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯)
    (x : sobolevDomain E A p k d hkp)
    (hx : ∀ i, (S.sobolevL A p k hkp x i : SobolevSection (A i).tangentHom volume p k) =
      SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
        (ContMDiffSection.ofLE ENat.LEInfty.out (σ i))) :
    ∃ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), u 0 = u₀ ∧ e 0 = e₀ ∧ IsSmoothFamily I u ∧
      ContDiff ℝ ∞ e ∧ (∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) ∧
      ∀ i y v, linearization η u e ⟨i, y⟩ v =
        (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (σ i y v) := by
  obtain ⟨⟨w, ė⟩, hw⟩ := x
  -- The argument of the parts `K i` at `x`.
  set q : (∀ x : S.point, TangentSpace I (u₀ x)) × E :=
    (fun z : S.point ↦ (sobolevEvalL A p k hkp (z : Σ i, C i) w : TangentSpace I (u₀ z)), ė)
    with hq
  -- On each component, `D i (w i)` is the Sobolev form of the smooth form `σ i - K i q`, so by
  -- smooth range regularity `w i` is the Sobolev section of a smooth section `ξ i`.
  have hDw (i : ι) : ((S.isRealCauchyRiemannOperator i).sobolevSuccL (A i)
      (S.contMDiffCovariantDerivativeOn i) volume p k (w i) :
        SobolevSection (A i).tangentHom volume p k) =
      SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
        ⟨⇑(σ i - S.K i q), (σ i - S.K i q).contMDiff.of_le (by simp)⟩ := by
    have hi : ((S.isRealCauchyRiemannOperator i).sobolevSuccL (A i)
        (S.contMDiffCovariantDerivativeOn i) volume p k (w i) :
          SobolevSection (A i).tangentHom volume p k) +
        SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
          (ContMDiffSection.ofLE (by simp) (S.K i q)) =
        SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
          (ContMDiffSection.ofLE ENat.LEInfty.out (σ i)) := by
      have hi := hx i
      rwa [sobolevL_apply, Submodule.coe_add, coe_sobolevK] at hi
    rw [eq_sub_of_add_eq hi, ← map_sub]
    refine congrArg _ (ContMDiffSection.ext fun y ↦ ?_)
    simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_ofLE, ContMDiffSection.coeFn_mk,
      Pi.sub_apply]
  choose ξ hξw hξD using fun i ↦
    IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection
      (A := A i) (hD := S.isRealCauchyRiemannOperator i)
      (hDs := S.contMDiffCovariantDerivativeOn i) (p := p) (k := k) hp (η := σ i - S.K i q)
      (hDw i)
  -- Read in `TM`, the `ξ i` are the values of `w`, so they agree at the nodes, and with `ė` they
  -- form a realized pair.
  have hval (z : Σ i, C i) : sobolevEvalL A p k hkp z w =
      (J.pullbackComplexStructure (componentMap hu₀ z.1)).fiberEquiv z.2 (ξ z.1 z.2) := by
    rw [sobolevEvalL_apply, hξw, SobolevSection.toSection_ofContMDiffSection,
      SmoothAlmostComplexStructure.pullbackFiberEquivModel_apply, ContMDiffSection.coeFn_mk]
  obtain ⟨u, e, hu0, he0, hu, he, hnu, hvar, hė⟩ := isRealizedAt_iff.1
    (isRealizedAt_of_contMDiff (p := (fun z ↦
        ((J.pullbackComplexStructure (componentMap hu₀ z.1)).fiberEquiv z.2 (ξ z.1 z.2) :
          TangentSpace I (u₀ z)), ė)) hn e₀
      (fun i ↦ (J.contMDiff_pullback_fiberEquiv G (componentMap hu₀ i).contMDiff
        (ξ i).contMDiff).congr fun y ↦ by rw [componentMap_apply])
      fun f ↦ (hval _).symm.trans ((mem_sobolevDomain_iff.1 hw f).trans (hval _)))
  -- Along this family, the linearization is `D i (ξ i) + K i q = σ i`.
  have hq' : q = (fun x : S.point ↦ (variation I u x : TangentSpace I (u₀ x)), deriv e 0) := by
    rw [hq, hė]
    congr 1
    funext x
    rw [hvar]
    exact hval x
  refine ⟨u, e, hu0, he0, hu, he, hnu, fun i y v ↦ ?_⟩
  have hK : S.K i q = S.K i (fun x ↦ variation I u x, deriv e 0) := congrArg _ hq'
  rw [S.linearization_eq u e hu0 he0 hu he hnu i (ξ i) (fun y ↦ (hvar ⟨i, y⟩).symm) y v, ← hK,
    hξD i, ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, sub_add_cancel]

/-- **Surjectivity of the Sobolev realization gives regularity.** On a σ-compact Hausdorff
boundaryless manifold `M` modelled on a finite-dimensional space, let `(u₀, e₀)` be a zero of the
thickened Cauchy–Riemann operator, with `u₀` taking equal values at the two points of each node,
and let `1 < p` and `2 < (k + 1) p`. If the Sobolev realization `sobolevL` of a splitting at
`(u₀, e₀)` is surjective, then `(u₀, e₀)` is a regular point.

This is the other direction of the equivalence in Pardon's proof of Lemma 9.2.9, which works with
`W^{1,p}`, `p > 2`, the case `k = 0` here. -/
theorem isRegularAt_of_surjective_sobolevL [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (h0 : ∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f))
    (h : Function.Surjective (S.sobolevL A p k hkp)) : IsRegularAt d η u₀ e₀ := by
  refine isRegularAt_iff.2 ⟨hu₀, h0, fun s hsm hsa ↦ ?_⟩
  -- Read `s` on each component as a smooth `(0,1)`-form with values in `V i`.
  let σ (i : ι) := J.pullbackFormSection G (componentMap hu₀ i) (fun y ↦ s ⟨i, y⟩)
    ((hsm i).congr fun v ↦ by rw [componentMap_apply])
  have hσ (i : ι) (y : C i) :
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm (σ i y) :=
    (SmoothAlmostComplexStructure.isZeroOneForm_pullbackFormSection_iff _ y).2
      (componentMap_apply hu₀ i y ▸ hsa ⟨i, y⟩)
  -- A preimage under `sobolevL` of the Sobolev forms of the `σ i` gives the family.
  obtain ⟨x, hx⟩ := h fun i ↦
    ⟨_, ofContMDiffSection_mem_zeroOneSobolevSections (A := A i) (μ := volume) (p := p)
      (σ := ContMDiffSection.ofLE ENat.LEInfty.out (σ i))
      (by simpa only [ContMDiffSection.coe_ofLE] using hσ i)⟩
  obtain ⟨u, e, hu0, he0, hu, he, hnu, hlin⟩ := S.exists_linearization_eq_of_sobolevL_eq A p k hp
    hkp hn σ x fun i ↦ congrArg (fun F ↦ (F i : SobolevSection (A i).tangentHom volume p k)) hx
  exact ⟨u, e, hu0, he0, hu, he, hnu, fun ⟨i, y⟩ ↦ ContinuousLinearMap.ext fun v ↦
    (hlin i y v).trans (SmoothAlmostComplexStructure.fiberEquiv_pullbackFormSection_apply y v)⟩

/-- **Regularity is the surjectivity of the Sobolev realization.** On a σ-compact Hausdorff
boundaryless manifold `M` modelled on a finite-dimensional space, let `(u₀, e₀)` be a zero of the
thickened Cauchy–Riemann operator, with finitely many components and nodes and `u₀` taking equal
values at the two points of each node. For `1 < p < ∞` and `2 < (k + 1) p`, `(u₀, e₀)` is a regular
point exactly when the Sobolev realization `sobolevL` of a splitting at `(u₀, e₀)`, from the node
subspace of Sobolev sections of order `k + 1` to the Sobolev `(0,1)`-forms of order `k`, is
surjective.

This is the equivalence in Pardon's proof of Lemma 9.2.9, which works with `W^{1,p}`, `p > 2`, the
case `k = 0` here. -/
theorem isRegularAt_iff_surjective_sobolevL [Finite ι] [Finite Flag] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
    (h0 : ∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) :
    IsRegularAt d η u₀ e₀ ↔ Function.Surjective (S.sobolevL A p k hkp) :=
  ⟨S.surjective_sobolevL_of_isRegularAt A p k hp hp_top hkp,
    S.isRegularAt_of_surjective_sobolevL A p k hp hkp h0 hn⟩

section OfDelbarEqZero

variable [I.Boundaryless]

/-- **The range for the zero perturbation lies in every range.** Let `u₀` be pseudoholomorphic,
`∂bar_J u₀ = 0`. The range of the Sobolev realization of the splitting `ofDelbarEqZero` of the
zero perturbation over any finite-dimensional parameter space `E₀` is contained in the range of
the Sobolev realization of the splitting `ofDelbarEqZero` of any perturbation term `η` over `E`.

The two splittings have the same operators `D i`, and the part `K` of the splitting of `η`
vanishes at a pair whose parameter variation is `0`, so a pair `(w, ė)` for the zero perturbation
and the pair `(w, 0)` for `η` have the same image. -/
theorem range_sobolevL_ofDelbarEqZero_zero_le {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] (h : ∀ z, delbar J u₀ z = 0)
    (hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M))
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    ((ofDelbarEqZero G (d := d) h fun i ↦
        Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E₀) (hu₀ i)).sobolevL A p k
          hkp).range ≤
      ((ofDelbarEqZero G (d := d) h hη).sobolevL A p k hkp).range := by
  set S := ofDelbarEqZero G (d := d) h hη
  set S₀ := ofDelbarEqZero G (d := d) h
    fun i ↦ Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E₀) (hu₀ i)
  rintro _ ⟨x, rfl⟩
  have hx := mem_sobolevDomain_iff.1 x.property
  refine ⟨⟨((x : _ × E₀).1, 0), mem_sobolevDomain_iff.2 hx⟩, funext fun i ↦ Subtype.ext ?_⟩
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, sobolevL_apply, sobolevL_apply,
    Submodule.coe_add, Submodule.coe_add, coe_sobolevK, coe_sobolevK,
    IsRealCauchyRiemannOperator.sobolevSuccL_congr_of_eq (A i) (S₀.isRealCauchyRiemannOperator i)
      (S₀.contMDiffCovariantDerivativeOn i) volume p k (S.isRealCauchyRiemannOperator i)
      (S.contMDiffCovariantDerivativeOn i) (by rw [ofDelbarEqZero_D, ofDelbarEqZero_D])]
  rw [ofDelbarEqZero_K_apply_of_snd_eq_zero i rfl, ofDelbarEqZero_zero_K, LinearMap.zero_apply]

/-- **The range for the zero perturbation does not depend on the parameter space.** Let `u₀` be
pseudoholomorphic, `∂bar_J u₀ = 0`. The Sobolev realizations of the splittings `ofDelbarEqZero`
of the zero perturbations over two finite-dimensional parameter spaces `E` and `E₀` have the same
range in the Sobolev `(0,1)`-forms on the components.

So a finite set of forms that spans a cokernel of one of them, such as the one that
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel` provides, spans
a cokernel of the other. -/
theorem range_sobolevL_ofDelbarEqZero_zero_eq {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] (h : ∀ z, delbar J u₀ z = 0)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    ((ofDelbarEqZero G (d := d) h fun i ↦
        Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E) (hu₀ i)).sobolevL A p k
          hkp).range =
      ((ofDelbarEqZero G (d := d) h fun i ↦
        Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E₀) (hu₀ i)).sobolevL A p k
          hkp).range :=
  le_antisymm (range_sobolevL_ofDelbarEqZero_zero_le A p k h _ hkp)
    (range_sobolevL_ofDelbarEqZero_zero_le A p k h _ hkp)

/-- **Surjectivity from forms reached by the perturbation.** Let `u₀` be pseudoholomorphic,
`∂bar_J u₀ = 0`, with the perturbation term `η u₀ · e` smooth on each component, and let
`2 < (0 + 1) p`, that is `2 < p`. Let `s` be a finite set of families of smooth `(0,1)`-forms,
one on each component, whose Sobolev forms together with the range of the Sobolev realization
`W^{1,p} → L^p` of the splitting `ofDelbarEqZero` of the zero perturbation span all Sobolev
`(0,1)`-forms of order `0`. If each family of `s`, read in `TM` through `fiberEquiv`, is the
perturbation term `η u₀ · e` for some parameter `e`, then the Sobolev realization of the
splitting `ofDelbarEqZero` of `η` at `(u₀, 0)` is surjective.

The two splittings have the same operators `D i`, so the range for `η` contains that for the zero
perturbation, and it contains the Sobolev forms of the forms `η u₀ · e`. This is a step of the
surjectivity of the linearization in Pardon's proof of Lemma 9.2.9;
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_finite_span_cokernel` provides `s`. -/
theorem surjective_sobolevL_ofDelbarEqZero (h : ∀ z, delbar J u₀ z = 0)
    (hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M))
    (hkp : 2 < ((0 + 1 : ℕ) : ℝ≥0∞) * p)
    (s : Finset (∀ i,
      smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber))
    (hs : Codisjoint ((ofDelbarEqZero G (d := d) h fun i ↦
        Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E) (hu₀ i)).sobolevL A p 0 hkp).range
      (Submodule.span ℝ ((fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)) ''
        (s : Set (∀ i,
          smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)))))
    (hK : ∀ σ ∈ s, ∃ e : E, ∀ i y v,
      (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y ((σ i).val y v) =
        η.toFun u₀ ⟨i, y⟩ e v) :
    Function.Surjective ((ofDelbarEqZero G (d := d) h hη).sobolevL A p 0 hkp) := by
  set S := ofDelbarEqZero G (d := d) h hη
  set S₀ := ofDelbarEqZero G (d := d) h
    fun i ↦ Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E) (hu₀ i)
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  have h₀ : (S₀.sobolevL A p 0 hkp).range ≤ (S.sobolevL A p 0 hkp).range :=
    range_sobolevL_ofDelbarEqZero_zero_le A p 0 h hη hkp
  -- `S` sends `(0, e)` to the Sobolev forms of `K i (_, e)`, which are those of `σ`.
  have hσ : Submodule.span ℝ ((fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)) ''
      (s : Set (∀ i,
        smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber))) ≤
      (S.sobolevL A p 0 hkp).range := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, hσs, rfl⟩
    obtain ⟨e, he⟩ := hK σ (Finset.mem_coe.1 hσs)
    refine ⟨⟨(0, e), mem_sobolevDomain_iff.2 fun f ↦
      (ContinuousLinearMap.map_zero _).trans (ContinuousLinearMap.map_zero _).symm⟩,
      funext fun i ↦ Subtype.ext ?_⟩
    rw [ContinuousLinearMap.coe_coe, sobolevL_apply, Submodule.coe_add, coe_sobolevK,
      (ofDelbarEqZero_K_apply_eq_iff (G := G) (d := d) (hu₀ := hu₀) (h := h) (hη := hη)
        i _ (σ i).val).2 (he i)]
    dsimp only
    rw [Pi.zero_apply, ContinuousLinearMap.map_zero, ZeroMemClass.coe_zero, zero_add,
      coe_smoothZeroOneSectionsToSobolev, ContMDiffSection.ofLE_eq_mk]
  exact codisjoint_self.1 (hs.mono h₀ hσ)

/-- **Regularity from forms reached by the perturbation.** On a σ-compact Hausdorff boundaryless
manifold `M` modelled on a finite-dimensional space, let `u₀` be pseudoholomorphic,
`∂bar_J u₀ = 0`, take equal values at the two points of each node, and let the perturbation term
`η u₀ · e` be smooth on each component; let `2 < p`. Let `s` be a finite set of families of smooth
`(0,1)`-forms, one on each component, whose Sobolev forms together with the range of the Sobolev
realization `W^{1,p} → L^p` of the splitting `ofDelbarEqZero` of the zero perturbation, over any
finite-dimensional parameter space `E₀`, span all Sobolev `(0,1)`-forms of order `0`. If each
family of `s`, read in `TM` through `fiberEquiv`, is the perturbation term `η u₀ · e` for some
parameter `e`, then `(u₀, 0)` is a regular point of `η`.

The range for the zero perturbation does not depend on its parameter space
(`range_sobolevL_ofDelbarEqZero_zero_eq`), so the Sobolev realization of the splitting
`ofDelbarEqZero` of `η` is onto (`surjective_sobolevL_ofDelbarEqZero`), which gives regularity
(`isRegularAt_of_surjective_sobolevL`). This is the surjectivity of the linearization in Pardon's
proof of Lemma 9.2.9, which works with `W^{1,p}`, `p > 2`, the case of order `0` here. -/
theorem isRegularAt_of_codisjoint [T2Space M] [SigmaCompactSpace M] {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (h : ∀ z, delbar J u₀ z = 0)
    (hη : ∀ i (e : E), ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M))
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) (hp : 2 < p)
    (s : Finset (∀ i,
      smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber))
    (hs : Codisjoint ((ofDelbarEqZero G (d := d) h fun i ↦
        Perturbation.contMDiff_zero_toFun_comp (J := J) (E := E₀) (hu₀ i)).sobolevL A p 0
          (by simpa using hp)).range
      (Submodule.span ℝ ((fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)) ''
        (s : Set (∀ i,
          smoothZeroOneSections G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)))))
    (hK : ∀ σ ∈ s, ∃ e : E, ∀ i y v,
      (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y ((σ i).val y v) =
        η.toFun u₀ ⟨i, y⟩ e v) :
    IsRegularAt d η u₀ 0 := by
  have hkp : 2 < ((0 + 1 : ℕ) : ℝ≥0∞) * p := by simpa using hp
  refine (ofDelbarEqZero G h hη).isRegularAt_of_surjective_sobolevL A p 0
    (ENNReal.one_lt_two.trans hp) hkp (fun z ↦ by simp [h]) hn ?_
  exact surjective_sobolevL_ofDelbarEqZero A p h hη hkp s
    (by rwa [range_sobolevL_ofDelbarEqZero_zero_eq (E₀ := E₀) A p 0 h hkp]) hK
end OfDelbarEqZero

end LinearizationSplitting

end Sobolev

end StableMap

end SymplecticGeometry

end

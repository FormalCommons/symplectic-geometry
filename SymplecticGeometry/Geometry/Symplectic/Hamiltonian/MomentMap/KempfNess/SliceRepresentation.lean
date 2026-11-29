/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.HolomorphicSlice
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stabilizer
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Analysis.Normed.Operator.InvariantSubmodule
public import SymplecticGeometry.Geometry.Lie.Subgroup.IdentityComponent
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import SymplecticGeometry.Geometry.Manifold.GroupAction.TangentRepresentation.Smooth
import SymplecticGeometry.Geometry.Manifold.GroupAction.TangentRepresentation.AlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.HolomorphicChart

/-!
# The stabilizer in `Gc` of a zero of the moment map acting on the complex orbit normal space

Let the action of a complexification `Gc` of `G` on `M` be a complexified action for `C` and an
integrable almost complex structure `J` that `G` preserves, let `-μ` be an equivariant moment map
for `σ`, let the metric be `g(u, w) = σ(u, J w)`, and let `x` be a zero of `μ` whose stabilizer in
`G` is compact and preserves `σ`. This file shows that the differential at `x` of every element
`g` of the stabilizer of `x` in `Gc`, in particular of every element of its identity component
`Gc₀`, maps the complex orbit normal space `S` at `x` into itself and commutes with `J x`. Step 4
of the proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021] uses both facts to let `Gc₀` act
on `S`.

By `SymplecticGeometry.IsComplexifiedAction.mem_stabilizer_iff_of_moment_eq_zero`, such a `g` is
`C.expI ξ * C.toHom u` with `ξ` in the isotropy algebra of `x` and `u` in the stabilizer of `x`
in `G`. As `u` fixes `x`, the chain rule splits `dg_x` as `d(C.expI ξ)_x ∘ du_x`, and the first
factor is `exp (J x ∘ A_ξ)`, with `A_ξ` the linearized isotropy action, by
`SymplecticGeometry.mfderiv_expI_smul_eq_exp` in a linearizing chart in which `J` is constant
(`SymplecticGeometry.exists_equivariant_holomorphic_chart`). The factor `du_x` preserves `S` and
commutes with `J x`. The operator `J x ∘ A_ξ` preserves the closed subspace `S`, so its
exponential does too (`ContinuousLinearMap.forall_exp_smul_mem_invtSubmodule_iff`), and the
exponential commutes with `J x` (`TauCeti.commute_exp_toEndomorphism_comp_isotropyLinearization`).

So `Gc₀` acts on `S` by `g ↦ dg_x`, `J x`-linearly: this is Tau Ceti's
`TauCeti.tangentRepresentation` of the stabilizer, restricted along the inclusion of `Gc₀`
(`ContRepresentation.restrict`) and to `S` (`ContRepresentation.subrepresentation`). For the Lie
group structure of `Gc₀` as a closed subgroup it is smooth, by
`TauCeti.contMDiff_tangentRepresentation_restrict_inclusion`.

The linearized isotropy action `A^{Gc}` of `Gc` at `x` turns `C.cplx` into `J x`, for every
complexified action and with no chart: `A^{Gc} (C.cplx ζ) = J x ∘ A^{Gc} ζ` for `ζ` in the
isotropy algebra of `x` in `Gc`. Each `A` is the derivative at `x` of a fundamental vector field
read in the chart at `x`, that is, its linearization at the zero `x`
(`TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm`). The field of `C.cplx ζ` is
`J X_ζ`, and since `X_ζ` vanishes at `x` its linearization there is `J x` composed with that of
`X_ζ` (`TauCeti.sectionLinearization_clm_apply_of_eq_zero`). On the image of the isotropy algebra
`𝔥` of `x` in `G` this gives `A^{Gc} (C.lieMap ξ + C.cplx (C.lieMap η)) = A_ξ + J x ∘ A_η` for
`ξ, η ∈ 𝔥`, as `C.lieMap ξ` and `ξ` have the same fundamental vector field.

## Main results

* `SymplecticGeometry.IsComplexifiedAction.exists_mfderiv_smul_eq_exp_comp`: the differential at
  `x` of an element of the stabilizer of `x` in `Gc` is `exp (J x ∘ A_ξ) ∘ du_x`.
* `SymplecticGeometry.IsComplexifiedAction.mfderiv_smul_apply_mem_complexOrbitNormal`: it maps the
  complex orbit normal space at `x` into itself.
* `SymplecticGeometry.IsComplexifiedAction.commute_mfderiv_smul_toEndomorphism`: it commutes with
  `J x`.
* `SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx`: the linearized
  isotropy action of `Gc` at `x` on `C.cplx ζ` is `J x ∘ A_ζ`.
* `SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_lieMap_add_cplx_lieMap`
  says that the linearized isotropy action of `Gc` at `x` on `C.lieMap ξ + C.cplx (C.lieMap η)` is
  `A_ξ + J x ∘ A_η`, from its values on `C.lieMap ξ`
  (`SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_lieMap`) and on
  `C.cplx (C.lieMap η)`
  (`SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx_lieMap`).
* `SymplecticGeometry.IsComplexifiedAction.sliceRepresentation`: the representation of `Gc₀` on
  `S`, with its value `SymplecticGeometry.IsComplexifiedAction.coe_sliceRepresentation_apply`.
* `SymplecticGeometry.complexOrbitNormalAlmostComplex`: the restriction of `J x` to `S`, which
  preserves norms, and `SymplecticGeometry.complexOrbitNormalInnerProductSpace`, the complex
  inner product space structure it gives `S`.
* `SymplecticGeometry.IsComplexifiedAction.sliceRepresentation_apply_almostComplex`: it commutes
  with `J x`, and
  `IsComplexifiedAction.sliceRepresentation_apply_complexOrbitNormalAlmostComplex` with its
  restriction to `S`.
* `SymplecticGeometry.IsComplexifiedAction.contMDiff_sliceRepresentation_apply`: it is smooth on
  `Gc₀`.
* `SymplecticGeometry.IsComplexifiedAction.coe_sliceRepresentation_expI_apply`: for `Gc₀` as a
  complexification of the identity component of the stabilizer of `x` in `G`, its element
  `expI l` acts as `exp (J x ∘ A_ξ)`, with `ξ` the image of `l` in the isotropy algebra.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, proof of Theorem 12.5,
  Step 4.
-/

public section

open Set Manifold MulAction TauCeti _root_.Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [MulAction Gc M] [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul IC I' ∞ Gc M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {C : LieComplexification I G IC Gc}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **The differential of an element of the stabilizer of a zero of the moment map.** Let the
action of `Gc` be a complexified action for `C` and an integrable almost complex structure `J`
preserved by `G`, let `-μ` be an equivariant moment map for `σ`, let the metric be
`g(u, w) = σ(u, J w)`, and let `x` be a zero of `μ` with compact stabilizer in `G`. Then for every
`g` in the stabilizer of `x` in `Gc` there are `ξ` in the isotropy algebra of `x` and `u` in the
stabilizer of `x` in `G` such that the differential at `x` of `g • ·` is `exp (J x ∘ A_ξ) ∘ du_x`,
where `A_ξ` is the linearized isotropy action (`TauCeti.isotropyLinearization`). -/
theorem IsComplexifiedAction.exists_mfderiv_smul_eq_exp_comp (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    {x : M} (hx : μ x = 0) (hK : IsCompact (stabilizer G x : Set G)) {g : Gc}
    (hgx : g ∈ stabilizer Gc x) :
    ∃ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x, ∃ u ∈ stabilizer G x,
      (mfderiv I' I' (fun y : M ↦ g • y) x : E' →L[ℝ] E') =
        NormedSpace.exp (J.toEndomorphism x ∘L isotropyLinearization I' x ξ : E' →L[ℝ] E') ∘L
          (mfderiv I' I' (fun y : M ↦ u • y) x : E' →L[ℝ] E') := by
  have hpolar := C.expI_mul_toHom_polar_symm g
  rw [h.mem_stabilizer_iff_of_moment_eq_zero hμ hg hx] at hgx
  generalize C.polar.symm g = p at hpolar hgx
  -- Read the first polar coordinate as an element of the Lie algebra, as `C.expI` takes it.
  obtain ⟨ξ, u⟩ : GroupLieAlgebra I G × G := p
  subst hpolar
  obtain ⟨hξ, hu⟩ := hgx
  have hξ' : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x := by simpa using hξ
  refine ⟨⟨ξ, hξ'⟩, u, hu, ?_⟩
  obtain ⟨e, he⟩ := exists_equivariant_holomorphic_chart I hJi hJG hK
  have hux : u • x = x := hu
  -- `(C.expI ξ * C.toHom u) • ·` is `C.expI ξ • ·` after `u • ·`, and `u` fixes `x`.
  have hcomp : (fun y : M ↦ (C.expI ξ * C.toHom u) • y) =
      (fun y : M ↦ C.expI ξ • y) ∘ fun y : M ↦ u • y := by
    ext y
    rw [mul_smul, h.toHom_smul, Function.comp_apply]
  have hd₁ : MDifferentiableAt I' I' (fun y : M ↦ C.expI ξ • y) (u • x) :=
    ContMDiffSMul.mdifferentiable_const_smul (I := IC) (n := ∞) (by simp) _ _
  have hd₂ : MDifferentiableAt I' I' (fun y : M ↦ u • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) _ _
  have hexp := mfderiv_expI_smul_eq_exp h e he ⟨ξ, hξ'⟩
  rw [hcomp, mfderiv_comp x hd₁ hd₂, hux]
  exact congrArg (· ∘L _) hexp

/-- **The stabilizer in `Gc` of a zero of the moment map preserves the complex orbit normal
space.** In the setting of `IsComplexifiedAction.exists_mfderiv_smul_eq_exp_comp`, let the
stabilizer of `x` in `G` also preserve `σ`. Then for every `g` in the stabilizer of `x` in `Gc`,
in particular in its identity component, the differential `dg_x` maps the complex orbit normal
space at `x` into itself. -/
theorem IsComplexifiedAction.mfderiv_smul_apply_mem_complexOrbitNormal
    (h : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    {x : M} (hx : μ x = 0) (hK : IsCompact (stabilizer G x : Set G))
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {g : Gc} (hgx : g ∈ stabilizer Gc x) {v : TangentSpace I' x}
    (hv : v ∈ complexOrbitNormal I G J x) :
    ((mfderiv I' I' (fun y : M ↦ g • y) x : E' →L[ℝ] E') v : TangentSpace I' x) ∈
      complexOrbitNormal I G J x := by
  have : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := I) ∞
  obtain ⟨ξ, u, hu, hdg⟩ := h.exists_mfderiv_smul_eq_exp_comp hμ hg hJi hJG hx hK hgx
  have hJx : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I' x,
      mfderiv I' I' (fun y : M ↦ g • y) x (J x v) =
        J (g • x) (mfderiv I' I' (fun y : M ↦ g • y) x v) :=
    fun g _ v ↦ hJG g x v
  -- `J x ∘ A_ξ` preserves `S`, so its exponential does.
  have hinv := (ContinuousLinearMap.forall_exp_smul_mem_invtSubmodule_iff
    (J.toEndomorphism x ∘L isotropyLinearization I' x ξ : E' →L[ℝ] E')
    (isClosed_complexOrbitNormal J x)).2
    (fun w hw ↦ apply_mem_complexOrbitNormal (v := isotropyLinearization I' x ξ w) hg
      (isotropyLinearization_apply_mem_complexOrbitNormal hσG hJx hg ξ hw)) 1
  rw [one_smul] at hinv
  have hmem := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hinv _
    (SymplecticGeometry.mfderiv_smul_apply_mem_complexOrbitNormal hσG hJx hg hu hv)
  rw [ContinuousLinearMap.coe_coe] at hmem
  -- `dg_x v` is `exp (J x ∘ A_ξ) (du_x v)`.
  exact (congrArg (fun w : TangentSpace I' x ↦ w ∈ complexOrbitNormal I G J x)
    (DFunLike.congr_fun hdg v)).mpr hmem

/-- **The stabilizer in `Gc` of a zero of the moment map acts `J x`-linearly.** In the setting of
`IsComplexifiedAction.exists_mfderiv_smul_eq_exp_comp`, for every `g` in the stabilizer of `x`
in `Gc`, in particular in its identity component, the differential `dg_x` commutes with `J x`, as
operators on `T_x M`. -/
theorem IsComplexifiedAction.commute_mfderiv_smul_toEndomorphism
    (h : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    {x : M} (hx : μ x = 0) (hK : IsCompact (stabilizer G x : Set G))
    {g : Gc} (hgx : g ∈ stabilizer Gc x) :
    @Commute (E' →L[ℝ] E') _ (mfderiv I' I' (fun y : M ↦ g • y) x)
      (J.toEndomorphism x : E' →L[ℝ] E') := by
  have : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := I) ∞
  obtain ⟨ξ, u, hu, hdg⟩ := h.exists_mfderiv_smul_eq_exp_comp hμ hg hJi hJG hx hK hgx
  have hux : u • x = x := hu
  -- `du_x` commutes with `J x`, since `u` preserves `J` and fixes `x`.
  have hu' : @Commute (E' →L[ℝ] E') _ (mfderiv I' I' (fun y : M ↦ u • y) x)
      (J.toEndomorphism x) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h' := hJG u x v
    rw [hux] at h'
    exact h'
  rw [hdg]
  exact (commute_exp_toEndomorphism_comp_isotropyLinearization
    (fun g _ v ↦ hJG g x v) ξ).mul_left hu'

/-! ### The linearized isotropy action of `Gc` on the image of the isotropy algebra of `G` -/

omit [T2Space M] [RiemannianBundle fun x : M ↦ TangentSpace I' x] in
/-- **The linearized isotropy action of `Gc` on `C.lieMap ξ`.** For a complexified action and
`ξ` in the isotropy algebra of `x` for the action of `G`, the linearized isotropy action of the
element `C.lieMap ξ` of the isotropy algebra of `x` for `Gc` is that of `ξ` for `G`. -/
theorem IsComplexifiedAction.isotropyLinearization_of_coe_eq_lieMap
    (h : IsComplexifiedAction C J) {x : M}
    {ζ : (InfinitesimalAction.fundamental IC Gc I' M).isotropy x}
    {ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x}
    (hζ : (ζ : GroupLieAlgebra IC Gc) = C.lieMap ξ) :
    isotropyLinearization I' x ζ = isotropyLinearization I' x ξ := by
  rw [isotropyLinearization_apply, isotropyLinearization_apply, hζ,
    h.fundamentalVectorField_lieMap]

omit [T2Space M] [RiemannianBundle fun x : M ↦ TangentSpace I' x] [ContMDiffSMul I I' ∞ G M] in
/-- **The linearized isotropy action of `Gc` on `C.cplx ζ`.** For a complexified action and `ζ` in
the isotropy algebra of `x` for the action of `Gc`, with linearized isotropy action `A_ζ`, the
linearized isotropy action of an element `ζ'` of that isotropy algebra with `ζ' = C.cplx ζ` is
`J x ∘ A_ζ`. -/
theorem IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx
    (h : IsComplexifiedAction C J) {x : M}
    {ζ ζ' : (InfinitesimalAction.fundamental IC Gc I' M).isotropy x}
    (hζ' : (ζ' : GroupLieAlgebra IC Gc) = C.cplx ζ) :
    isotropyLinearization I' x ζ' =
      (J.toEndomorphism x ∘L isotropyLinearization I' x ζ : E' →L[ℝ] E') := by
  -- Both sides are linearizations at `x` of vector fields, and the field of `ζ'` is `J X_ζ`, with
  -- `X_ζ` the field of `ζ`, which vanishes at `x`.
  have hX : fundamentalVectorField I' (ζ' : GroupLieAlgebra IC Gc) =
      fun y ↦ J.toEndomorphism y (fundamentalVectorField I' (ζ : GroupLieAlgebra IC Gc) y) := by
    ext1 y
    rw [hζ', h.fundamentalVectorField_cplx_apply]
  have hζ : fundamentalVectorField I' (ζ : GroupLieAlgebra IC Gc) x = 0 := by
    rw [← InfinitesimalAction.fundamental_apply]
    exact (InfinitesimalAction.mem_isotropy_iff _ x).1 ζ.property
  have hd := (contMDiff_fundamentalVectorField (I' := I') (m := 1) (n := ∞) (by simp)
    (ζ : GroupLieAlgebra IC Gc) x).mdifferentiableAt one_ne_zero
  rw [isotropyLinearization_apply, isotropyLinearization_apply, I'.range_eq_univ,
    VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ,
    ← sectionLinearization_eq_fderiv_mpullback_extChartAt_symm,
    ← sectionLinearization_eq_fderiv_mpullback_extChartAt_symm, hX]
  exact sectionLinearization_clm_apply_of_eq_zero (b := id)
    (J.toEndomorphism.contMDiff x).continuousAt
    ((mdifferentiableAt_section I' _).1 hd) hζ

omit [T2Space M] [RiemannianBundle fun x : M ↦ TangentSpace I' x] in
/-- **The linearized isotropy action of `Gc` on `C.cplx (C.lieMap η)`.** For a complexified action
and `η` in the isotropy algebra of `x` for the action of `G`, with linearized isotropy action
`A_η`, the linearized isotropy action of the element `C.cplx (C.lieMap η)` of the isotropy algebra
of `x` for `Gc` is `J x ∘ A_η`. -/
theorem IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx_lieMap
    (h : IsComplexifiedAction C J) {x : M}
    {ζ : (InfinitesimalAction.fundamental IC Gc I' M).isotropy x}
    {η : (InfinitesimalAction.fundamental I G I' M).isotropy x}
    (hζ : (ζ : GroupLieAlgebra IC Gc) = C.cplx (C.lieMap η)) :
    isotropyLinearization I' x ζ =
      (J.toEndomorphism x ∘L isotropyLinearization I' x η : E' →L[ℝ] E') := by
  rw [h.isotropyLinearization_of_coe_eq_cplx (ζ := ⟨_, h.lieMap_mem_isotropy η⟩) hζ,
    h.isotropyLinearization_of_coe_eq_lieMap rfl]

omit [T2Space M] [RiemannianBundle fun x : M ↦ TangentSpace I' x] in
/-- **The linearized isotropy action of `Gc` on the image of the isotropy algebra of `G`.** For a
complexified action and `ξ`, `η` in the isotropy algebra of `x` for the action of `G`, with
linearized isotropy actions `A_ξ` and `A_η`, the linearized isotropy action of the element
`C.lieMap ξ + C.cplx (C.lieMap η)` of the isotropy algebra of `x` for `Gc` is `A_ξ + J x ∘ A_η`. -/
theorem IsComplexifiedAction.isotropyLinearization_of_coe_eq_lieMap_add_cplx_lieMap
    (h : IsComplexifiedAction C J) {x : M}
    {ζ : (InfinitesimalAction.fundamental IC Gc I' M).isotropy x}
    {ξ η : (InfinitesimalAction.fundamental I G I' M).isotropy x}
    (hζ : (ζ : GroupLieAlgebra IC Gc) = C.lieMap ξ + C.cplx (C.lieMap η)) :
    isotropyLinearization I' x ζ = isotropyLinearization I' x ξ +
      (J.toEndomorphism x ∘L isotropyLinearization I' x η : E' →L[ℝ] E') := by
  have hsplit : ζ = ⟨_, h.lieMap_mem_isotropy ξ⟩ + ⟨_, h.cplx_lieMap_mem_isotropy η⟩ :=
    Subtype.ext hζ
  rw [hsplit, map_add, h.isotropyLinearization_of_coe_eq_lieMap rfl,
    h.isotropyLinearization_of_coe_eq_cplx_lieMap rfl]

section ComplexOrbitNormal

omit [I'.Boundaryless] [T2Space M]

/-- **The complex structure of the complex orbit normal space.** For a metric with
`g(u, w) = σ(u, J w)`, the restriction of `J x` to the complex orbit normal space at `x`, which it
preserves (`SymplecticGeometry.apply_mem_complexOrbitNormal`). -/
noncomputable def complexOrbitNormalAlmostComplex
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (x : M) :
    AlmostComplexStructure (complexOrbitNormal I G J x) :=
  (J.almostComplexStructureAt x).restrict _ fun _ hv ↦ by
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using apply_mem_complexOrbitNormal hg hv

variable {hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)} {x : M}

/-- On the complex orbit normal space, `complexOrbitNormalAlmostComplex` acts as `J x`. -/
@[simp]
theorem coe_complexOrbitNormalAlmostComplex_apply (v : complexOrbitNormal I G J x) :
    (complexOrbitNormalAlmostComplex hg x v : TangentSpace I' x) = J x v := by
  rw [complexOrbitNormalAlmostComplex, AlmostComplexStructure.coe_restrict_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

/-- `J x` preserves norms on the complex orbit normal space. -/
@[simp]
theorem norm_complexOrbitNormalAlmostComplex_apply (v : complexOrbitNormal I G J x) :
    ‖complexOrbitNormalAlmostComplex hg x v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe v, ← Submodule.norm_coe, coe_complexOrbitNormalAlmostComplex_apply,
    norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg]

variable (I G hg x) in
/-- The complex inner product space structure of the complex orbit normal space given by `J x`
(`TauCeti.AlmostComplexStructure.complexInnerProductSpace`). -/
noncomputable abbrev complexOrbitNormalInnerProductSpace :
    InnerProductSpace ℂ (complexOrbitNormal I G J x) :=
  (complexOrbitNormalAlmostComplex hg x).complexInnerProductSpace
    norm_complexOrbitNormalAlmostComplex_apply

end ComplexOrbitNormal

variable [IsTopologicalGroup Gc]

/-- **The representation of the identity component of the stabilizer on the complex orbit normal
space.** In the setting of `IsComplexifiedAction.mfderiv_smul_apply_mem_complexOrbitNormal`, let
`Gc₀` be the identity component of the stabilizer of `x` in `Gc`. An element `g` of `Gc₀` acts on
the complex orbit normal space `S` at `x` by the differential `dg_x` of `g • ·` at `x`: this is
Tau Ceti's tangent representation of the stabilizer, restricted along the inclusion of `Gc₀` and
then to the invariant subspace `S`. -/
noncomputable def IsComplexifiedAction.sliceRepresentation (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    {x : M} (hx : μ x = 0) (hK : IsCompact (stabilizer G x : Set G))
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    ContRepresentation ℝ (stabilizer Gc x).ambientConnectedComponentOfOne
      (complexOrbitNormal I G J x) :=
  ((tangentRepresentation (I := I') fun g _ ↦
      ContMDiffSMul.mdifferentiable_const_smul (I := IC) (n := ∞) (by simp) g x).restrict
      (Subgroup.inclusion (stabilizer Gc x).ambientConnectedComponentOfOne_le)).subrepresentation
    _ fun g _ hv ↦ by
      rw [ContRepresentation.restrict_apply_apply, tangentRepresentation_apply]
      exact h.mfderiv_smul_apply_mem_complexOrbitNormal hμ hg hJi hJG hx hK hσG
        ((stabilizer Gc x).ambientConnectedComponentOfOne_le g.property) hv

variable {h : IsComplexifiedAction C J} {hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x}
  {hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)} {hJi : J.IsIntegrable}
  {hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
    mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
      J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v)}
  {x : M} {hx : μ x = 0} {hK : IsCompact (stabilizer G x : Set G)}
  {hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ}

/-- An element `g` of the identity component of the stabilizer acts on a vector `v` of the complex
orbit normal space by the differential of `g • ·` at `x`. -/
@[simp]
theorem IsComplexifiedAction.coe_sliceRepresentation_apply
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (v : complexOrbitNormal I G J x) :
    (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v : TangentSpace I' x) =
      mfderiv I' I' (fun y : M ↦ (g : Gc) • y) x v := by
  rw [sliceRepresentation, ContRepresentation.coe_subrepresentation_apply,
    ContRepresentation.restrict_apply_apply, tangentRepresentation_apply, Subgroup.coe_inclusion]
  -- The sides differ only in the type of the right one, `T_{g • x} M`, which is `T_x M`.
  rfl

/-- **The representation on the complex orbit normal space is `J x`-linear.** For `g` in the
identity component of the stabilizer and `v` in the complex orbit normal space `S`, `g` sends
`J x v`, which lies in `S` (`SymplecticGeometry.apply_mem_complexOrbitNormal`), to `J x` of the
image of `v`. -/
theorem IsComplexifiedAction.sliceRepresentation_apply_almostComplex
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (v : complexOrbitNormal I G J x) :
    (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g
        ⟨J x v, apply_mem_complexOrbitNormal hg v.property⟩ : TangentSpace I' x) =
      J x (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v) := by
  rw [h.coe_sliceRepresentation_apply, h.coe_sliceRepresentation_apply]
  exact DFunLike.congr_fun (h.commute_mfderiv_smul_toEndomorphism hμ hg hJi hJG hx hK
    ((stabilizer Gc x).ambientConnectedComponentOfOne_le g.property)).eq (v : TangentSpace I' x)

/-- **The representation on the complex orbit normal space commutes with its complex
structure.** This is `IsComplexifiedAction.sliceRepresentation_apply_almostComplex`, for the
restriction `complexOrbitNormalAlmostComplex` of `J x`. -/
theorem IsComplexifiedAction.sliceRepresentation_apply_complexOrbitNormalAlmostComplex
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (v : complexOrbitNormal I G J x) :
    h.sliceRepresentation hμ hg hJi hJG hx hK hσG g (complexOrbitNormalAlmostComplex hg x v) =
      complexOrbitNormalAlmostComplex hg x (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v) := by
  have hv : complexOrbitNormalAlmostComplex hg x v =
      ⟨J x v, apply_mem_complexOrbitNormal hg v.property⟩ :=
    Subtype.ext (coe_complexOrbitNormalAlmostComplex_apply v)
  rw [hv]
  exact Subtype.ext <| (h.sliceRepresentation_apply_almostComplex g v).trans
    (coe_complexOrbitNormalAlmostComplex_apply _).symm

/-- **Smoothness of the representation on the complex orbit normal space.** Give the identity
component `Gc₀` of the stabilizer of `x` in `Gc` the Lie group structure of a closed subgroup
(`TauCeti.Lie.EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer`). Then for every
vector `v` of the complex orbit normal space, `g ↦ dg_x v` is smooth on `Gc₀`, as a map to
`T_x M`. -/
theorem IsComplexifiedAction.contMDiff_sliceRepresentation_apply [FiniteDimensional ℝ EC]
    (v : complexOrbitNormal I G J x) :
    let _ := (Lie.EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I'
      x).chartedSpace
    -- `T_x M` is `E'` by definition, which `show` exposes to the model `𝓘(ℝ, E')`.
    ContMDiff 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := IC)
        (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, E') ∞
      fun g : (stabilizer Gc x).ambientConnectedComponentOfOne ↦ show E' from
        (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v : TangentSpace I' x) := by
  let d := Lie.EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
  let _ := d.chartedSpace
  dsimp only
  refine (contMDiff_tangentRepresentation_restrict_inclusion
    (stabilizer Gc x).ambientConnectedComponentOfOne_le d
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := IC) (I' := I') (n := ∞) (by simp) g
      x).clm_apply
      (contMDiff_const (c := show E' from (v : TangentSpace I' x)))
    |>.congr fun g ↦ ?_
  -- Both sides are `dg_x v`, by `TauCeti.tangentRepresentation_apply` on the right; `rw` cannot
  -- reach it under the `show` of the statement.
  exact (h.coe_sliceRepresentation_apply g v).trans
    (congrArg (fun L : E' →L[ℝ] E' ↦ L (v : TangentSpace I' x))
      (tangentRepresentation_apply _ (Subgroup.inclusion _ g))).symm

/-- **The representation on the complex orbit normal space on imaginary exponentials.** Let `H₀`
and `Gc₀` be the identity components of the stabilizers of `x` in `G` and in `Gc`, and give `Gc₀`
the structure of a complexification of `H₀`
(`SymplecticGeometry.IsComplexifiedAction.stabilizerComplexification`). For `l` in the Lie algebra
of `H₀` whose image in the Lie algebra of `G` is the element `ξ` of the isotropy algebra of `x`,
the element `expI l` of `Gc₀` acts on the complex orbit normal space as `exp (J x ∘ A_ξ)`, where
`A_ξ` is the linearized isotropy action (`TauCeti.isotropyLinearization`). -/
theorem IsComplexifiedAction.coe_sliceRepresentation_expI_apply
    [FiniteDimensional ℝ EC] [T2Space G] [IsTopologicalGroup G] [I.Boundaryless]
    [IC.Boundaryless] [BoundarylessManifold I' M] :
    let H₀ := (stabilizer G x).ambientConnectedComponentOfOne
    let E₀ := (Lie.lieSubalgebraOfSubgroup (I := I) H₀).toSubmodule
    let dH := Lie.EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer I G I' x
    let dK := Lie.EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
    let _ := dH.chartedSpace
    let _ := dK.chartedSpace
    let _ := dH.lieGroup
    let _ := dK.lieGroup
    ∀ (l : GroupLieAlgebra 𝓘(ℝ, E₀) H₀)
      (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x),
      (ξ : GroupLieAlgebra I G) = H₀.subtype.groupLieAlgebraMap 𝓘(ℝ, E₀) I l →
      ∀ v : complexOrbitNormal I G J x,
        (h.sliceRepresentation hμ hg hJi hJG hx hK hσG
            ((h.stabilizerComplexification hμ hg hx).expI l) v : TangentSpace I' x) =
          NormedSpace.exp (J.toEndomorphism x ∘L isotropyLinearization I' x ξ : E' →L[ℝ] E')
            (v : TangentSpace I' x) := by
  intro H₀ E₀ dH dK _ _ _ _ l ξ hξ v
  obtain ⟨e, he⟩ := exists_equivariant_holomorphic_chart I hJi hJG hK
  rw [h.coe_sliceRepresentation_apply, h.stabilizerComplexification_expI, ← hξ]
  exact DFunLike.congr_fun (mfderiv_expI_smul_eq_exp h e he ξ) (v : TangentSpace I' x)

end SymplecticGeometry

end

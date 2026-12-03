/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.FamilyPrimitive
import SymplecticGeometry.AlgebraicTopology.Singular.ChainsDesc
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral

/-!
# Periods of smooth families of closed one-forms

Let `α_t`, `t ∈ N`, be a smooth family of closed one-forms on a manifold `M`
(`SymplecticGeometry.IsSmoothFamily`). Its periods depend smoothly on the parameter: along a
smooth curve, along a path class, and on a class of the first singular homology group
`H₁(M; ℤ)` (`TauCeti.homologyPeriodHom`).

Along a smooth curve `c : ℝ → M`, the forms `c^* α_t` are a smooth family of one-forms on `ℝ`,
closed since `ℝ` has dimension one. As `ℝ` is smoothly contractible, they have a jointly smooth
family of primitives `f` (the parametric Poincaré lemma of
`SymplecticGeometry.Geometry.Manifold.DeRham.FamilyPrimitive`), and
the line integral from `a` to `b` is `f (t, b) - f (t, a)`. No integral is differentiated
by hand. On a Hausdorff boundaryless manifold every path is homotopic, relative to its
endpoints, to one with a smooth extension to `ℝ` (Tau Ceti's
`Path.exists_homotopic_contMDiff_extend`), which gives the path classes. A class of `H₁(M; ℤ)`
is represented by a cycle, a finite combination of singular simplices, and the period of the
class is the same combination of the periods along the simplices.

The periods also commute with integration in the parameter. If a closed form `β` is, pointwise,
the time integral `∫ₐᵇ α_{u t} dt` along a continuous path `u` of parameters, then each period
of `β` is the time integral of the periods of the `α_{u t}`. Along a smooth curve, `β` is, for
`a ≤ b`, Tau Ceti's parametric integral `TauCeti.RoughForm.parametricIntegral` of the jointly
continuous family `t ↦ α_{u t}` over `[a, b]`, so Tau Ceti's
`TauCeti.RoughForm.pathIntegral_parametricIntegral` applies; swapping `a` and `b` changes both
sides by a sign. The path classes and the homology
classes then follow as before, the periods along the simplices being continuous in the time.

## Main results

* `SymplecticGeometry.IsSmoothFamily.contMDiff_pathIntegral`: line integrals along a smooth curve.
* `SymplecticGeometry.IsSmoothFamily.contMDiff_pathClassIntegral`: integrals over a path class.
* `SymplecticGeometry.IsSmoothFamily.contMDiff_homologyPeriodHom`: periods on a class of
  `H₁(M; ℤ)`.
* `SymplecticGeometry.IsSmoothFamily.pathIntegral_eq_intervalIntegral`,
  `SymplecticGeometry.IsSmoothFamily.pathClassIntegral_eq_intervalIntegral`,
  `SymplecticGeometry.IsSmoothFamily.homologyPeriodHom_eq_intervalIntegral`: line integrals,
  integrals over path classes, and periods on `H₁(M; ℤ)` of a time integral of the family are the
  time integrals of those of its forms.
* `TauCeti.homologyPeriodHom_sub`: the periods of a difference of closed one-forms are the
  differences of their periods.
* `TauCeti.homologyPeriodHom_mpullback_eq_of_homotopic`: homotopic maps pull a closed one-form
  back to forms with the same periods.
* `TauCeti.SmoothIsotopy.homologyPeriodHom_mpullback_eq`: the slices of a smooth isotopy are
  homotopic to its start, so they pull a closed one-form back to forms with the same periods.
* `TauCeti.homologyPeriodHom_loopClass_eq_pathIntegral`,
  `TauCeti.deRhamCohomology.homologyPeriod_mk_loopClass`: the period of a closed one-form, or of
  its de Rham class, on the class of a loop given by a `C¹` curve `c` is the line integral along
  `c` over `[0, 1]`.
* `TauCeti.homologyPeriodHom_mpullback_loopClass`: the period of a pullback `f^* θ` on the class
  of a `C¹` loop `c` is the line integral of `θ` along `f ∘ c`.
* `TauCeti.exists_closedForms_sum_homologyPeriodHom_smul`: on a path-connected σ-compact manifold,
  a homomorphism from `H₁(M; ℤ)` to a real vector space with a finite basis `c` is
  `z ↦ ∑ k, (∫_z b k) • c k` for some closed one-forms `b k`.

## References

* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (the homomorphism of periods
  `H₁(M; ℤ) → ℝ`).
-/

public section

open TauCeti TauCeti.HurewiczOne CategoryTheory TauCeti.TopCat MeasureTheory Set
open scoped Simplicial
open scoped Manifold ContDiff Interval

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The periods on `H₁(M; ℤ)` of the difference of two closed `C¹` one-forms are the differences
of their periods. -/
theorem homologyPeriodHom_sub {φ ψ : RoughForm I M F 1} (hφ : IsSmoothForm I 1 φ)
    (hφc : mextDeriv φ = 0) (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) :
    homologyPeriodHom (φ - ψ) = homologyPeriodHom φ - homologyPeriodHom ψ := by
  rw [sub_eq_add_neg, homologyPeriodHom_add hφ hφc hψ.neg (by rw [mextDeriv_neg, hψc, neg_zero]),
    ← neg_one_smul ℝ ψ, homologyPeriodHom_smul, neg_one_smul, sub_eq_add_neg]

/-- **Homotopic maps pull a closed one-form back to forms with the same periods.** If the `C²`
maps `f, g : P → M` are homotopic, then for every closed `C¹` one-form `θ` on `M` the pullbacks
`f^* θ` and `g^* θ` have the same periods on `H₁(P; ℤ)`. -/
theorem homologyPeriodHom_mpullback_eq_of_homotopic {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] [T2Space P] {f g : P → M} (hf : ContMDiff J I 2 f)
    (hg : ContMDiff J I 2 g)
    (hfg : ContinuousMap.Homotopic ⟨f, hf.continuous⟩ ⟨g, hg.continuous⟩)
    {θ : RoughForm I M F 1} (hθ : IsSmoothForm I 1 θ) (hcl : mextDeriv θ = 0) :
    homologyPeriodHom (mpullback J I f θ) = homologyPeriodHom (mpullback J I g θ) := by
  ext c
  rw [← homologyPeriodHom_singularHomologyMap hf hθ hcl,
    ← homologyPeriodHom_singularHomologyMap hg hθ hcl,
    ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 hfg]

/-- **The slices of a smooth isotopy pull closed one-forms back to forms with the same periods.**
For a smooth isotopy `φ` starting at `f₀` and a closed `C¹` one-form `θ`, the periods on
`H₁(P; ℤ)` of `φ (t, ·)^* θ` are those of `f₀^* θ`, since the slice is homotopic to `f₀`. -/
theorem SmoothIsotopy.homologyPeriodHom_mpullback_eq {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] [T2Space P] {f₀ f₁ : C^∞⟮J, P; I, M⟯}
    (φ : SmoothIsotopy f₀ f₁) {θ : RoughForm I M F 1} (hθ : IsSmoothForm I 1 θ)
    (hcl : mextDeriv θ = 0) (t : unitInterval) :
    homologyPeriodHom (mpullback J I (fun x ↦ φ (t, x)) θ) =
      homologyPeriodHom (mpullback J I f₀ θ) := by
  have hφt : ContMDiff J I ∞ fun x ↦ φ (t, x) :=
    φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- The homotopy `(s, x) ↦ φ (s t, x)` from `f₀` to the slice at `t`.
  let K : _root_.ContinuousMap.Homotopy (⟨f₀, f₀.contMDiff.continuous⟩ : C(P, M))
      ⟨fun x ↦ φ (t, x), hφt.continuous⟩ :=
    { toFun := fun p ↦ φ (p.1 * t, p.2)
      continuous_toFun := φ.contMDiff.continuous.comp (by fun_prop)
      map_zero_left := fun x ↦ by simp [φ.apply_zero]
      map_one_left := fun x ↦ by simp }
  exact (homologyPeriodHom_mpullback_eq_of_homotopic (f₀.contMDiff.of_le (by simp))
    (hφt.of_le (by simp)) ⟨K⟩ hθ hcl).symm

/-- **The period on the class of a `C¹` loop is a line integral.** Let `q` be a loop at `x` that
agrees on `[0, 1]` with a `C¹` curve `c : ℝ → M`. For a closed `C¹` one-form `φ` on `M`, the period
of `φ` on the class of `q` in `H₁(M; ℤ)` is the line integral of `φ` along `c` from `0` to `1`. -/
theorem homologyPeriodHom_loopClass_eq_pathIntegral {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 1 φ) (hcl : mextDeriv φ = 0) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I 1 c)
    {x : M} {q : Path x x} (hq : ∀ t : unitInterval, q t = c t) :
    homologyPeriodHom φ (H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) q)) =
      pathIntegral φ c 0 1 := by
  rw [homologyPeriodHom_loopClass, pathClassIntegral_mk_eq_pathIntegral hφ hcl hc hq]

/-- **The period of a de Rham class on the class of a `C¹` loop is a line integral.** Let `q` be a
loop at `x` that agrees on `[0, 1]` with a `C¹` curve `c : ℝ → M`. For a closed smooth real
one-form `φ` on `M`, the period (`TauCeti.deRhamCohomology.homologyPeriod`) of the de Rham class
of `φ` on the class of `q` in `H₁(M; ℤ)` is the line integral of `φ` along `c` from `0` to `1`. -/
theorem deRhamCohomology.homologyPeriod_mk_loopClass (φ : closedForms I M 1) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I 1 c) {x : M} {q : Path x x} (hq : ∀ t : unitInterval, q t = c t) :
    homologyPeriod (deRhamCohomology.mk I 1 φ)
        (H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) q)) =
      pathIntegral (φ.val : RoughForm I M ℝ 1) c 0 1 := by
  rw [homologyPeriod_mk, homologyPeriodHom_loopClass_eq_pathIntegral
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hc hq]

/-- **The period of a pullback on the class of a loop.** Let `γ` be a loop in `P` that agrees on
`[0, 1]` with a `C¹` curve `c : ℝ → P`. For a `C²` map `f : P → M` and a closed `C¹` one-form `θ`
on `M`, the period of `f^* θ` on the class of `γ` in `H₁(P; ℤ)` is the line integral of `θ` along
`f ∘ c` from `0` to `1`. -/
theorem homologyPeriodHom_mpullback_loopClass {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] [T2Space P] {f : P → M} (hf : ContMDiff J I 2 f)
    {θ : RoughForm I M F 1} (hθ : IsSmoothForm I 1 θ) (hcl : mextDeriv θ = 0) {c : ℝ → P}
    (hc : ContMDiff 𝓘(ℝ) J 1 c) {γ : Path (c 0) (c 0)} (hγ : ∀ t : unitInterval, γ t = c t) :
    homologyPeriodHom (mpullback J I f θ)
        (H₁AddEquivHomology ℤ (.of P) (loopClass ℤ (X := .of P) γ)) =
      pathIntegral θ (f ∘ c) 0 1 := by
  rw [← homologyPeriodHom_singularHomologyMap hf hθ hcl,
    ContinuousMap.singularHomologyMap_loopClass]
  refine homologyPeriodHom_loopClass_eq_pathIntegral hθ hcl
    ((hf.of_le (by norm_num)).comp hc) fun t ↦ ?_
  simp [hγ]

section Prescribed

variable [SigmaCompactSpace M] [PathConnectedSpace M]

/-- **Closed one-forms with prescribed vector-valued periods.** On a path-connected σ-compact
manifold `M`, let `c` be a finite basis of a real vector space `V`. Every homomorphism
`g : H₁(M; ℤ) → V` is `z ↦ ∑ k, (∫_z b k) • c k` for some closed one-forms `b k` on `M`. -/
theorem exists_closedForms_sum_homologyPeriodHom_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℝ V)
    (g : ((singularChains ℤ).obj (.of M)).homology 1 →+ V) :
    ∃ b : ι → closedForms I M 1, ∀ z,
      g z = ∑ k, homologyPeriodHom ((b k).val : RoughForm I M ℝ 1) z • c k := by
  have hb (k : ι) : ∃ b : closedForms I M 1,
      homologyPeriodHom (b.val : RoughForm I M ℝ 1) = (c.coord k).toAddMonoidHom.comp g := by
    obtain ⟨a, ha⟩ := deRhamCohomology.homologyPeriod_surjective (I := I)
      ((c.coord k).toAddMonoidHom.comp g)
    obtain ⟨b, rfl⟩ := deRhamCohomology.mk_surjective I 1 a
    exact ⟨b, by rwa [deRhamCohomology.homologyPeriod_mk] at ha⟩
  choose b hb using hb
  refine ⟨b, fun z ↦ ?_⟩
  simp only [hb, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply]
  exact (c.sum_repr (g z)).symm

end Prescribed

end TauCeti

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {K : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold K ∞ N] {α : N → SmoothForm I M ℝ 1}

namespace IsSmoothFamily

/-- **Line integrals of a smooth family of one-forms along a smooth curve depend smoothly on the
parameter.** -/
theorem contMDiff_pathIntegral (hα : IsSmoothFamily K α) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (a b : ℝ) :
    ContMDiff K 𝓘(ℝ) ∞ fun t ↦ pathIntegral (α t : RoughForm I M ℝ 1) c a b := by
  -- The pullbacks `c^* α_t` have a jointly smooth family of primitives `f` on `ℝ`.
  obtain ⟨f, hf, hdf⟩ :=
    (isSmoothlyContractible_self ℝ).exists_contMDiff_mextDeriv_eq_of_forall_mem_closedForms
      (hα.mpullback c hc) fun _ ↦
        mem_closedForms_of_finrank_le (I := 𝓘(ℝ, ℝ)) (by simp) _
  have key (t : N) : pathIntegral (α t : RoughForm I M ℝ 1) c a b = f (t, b) - f (t, a) := by
    have hfc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x ↦ f (t, x) :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    rw [← Function.comp_id c, ← pathIntegral_mpullback _
      (fun s _ ↦ hc.mdifferentiableAt (by simp)) (fun s _ ↦ mdifferentiableAt_id),
      ← SmoothForm.coe_mpullback c hc, ← hdf t,
      pathIntegral_mextDeriv_ofFunction (hfc.of_le (by simp)) contMDiff_id]
    rfl
  simp_rw [key]
  exact (hf.comp (contMDiff_id.prodMk contMDiff_const)).sub
    (hf.comp (contMDiff_id.prodMk contMDiff_const))

/-- **Line integrals of a time integral of a smooth family of one-forms.** If the form `β` is,
pointwise, the integral `∫ₐᵇ α_{u t} dt` of a smooth family of one-forms along a continuous path
`u` of parameters, then the line integral of `β` along a smooth curve is the integral over
`t ∈ [a, b]` of the line integrals of the `α_{u t}`. -/
theorem pathIntegral_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {α : N → SmoothForm I M F 1} (hα : IsSmoothFamily K α) {u : ℝ → N}
    (hu : Continuous u) {a b : ℝ} {β : RoughForm I M F 1}
    (h : ∀ x, β x = intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] F)
      (fun t ↦ (α (u t) : RoughForm I M F 1) x) a b volume)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) (a' b' : ℝ) :
    pathIntegral β c a' b' = ∫ t in a..b, pathIntegral (α (u t) : RoughForm I M F 1) c a' b' := by
  wlog hab : a ≤ b generalizing a b β
  · -- Swapping `a` and `b` changes the signs of `β` and of the right side.
    rw [intervalIntegral.integral_symm, ← this (β := -β)
      (fun x ↦ (congrArg (fun v : E [⋀^Fin 1]→L[ℝ] F ↦ -v) (h x)).trans
        (intervalIntegral.integral_symm (E := E [⋀^Fin 1]→L[ℝ] F) a b).symm)
      (le_of_not_ge hab), pathIntegral_neg, neg_neg]
  -- The family `t ↦ α (u t)` is jointly continuous, as its slice section is.
  have hθ : ∀ x, ∀ s ∈ uIcc a b, ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M F y) q.2
          ((α (u q.1) : RoughForm I M F 1) q.2)) (s, x) := by
    have hs := (isSmoothFamily_iff_contMDiff.mp hα).continuous
    rw [sliceSection_def] at hs
    exact fun x s _ ↦ (contMDiff_zero_iff.mpr
      (hs.comp ((hu.comp continuous_fst).prodMk continuous_snd))).contMDiffAt
  -- On `[a, b]`, the form `β` is the parametric integral of the family over `[a, b]`.
  have e (x : M) : intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] F)
      (fun t ↦ @id (E [⋀^Fin 1]→L[ℝ] F) ((α (u t) : RoughForm I M F 1) x)) a b volume =
        ∫ t in uIcc a b, @id (E [⋀^Fin 1]→L[ℝ] F) ((α (u t) : RoughForm I M F 1) x) := by
    rw [intervalIntegral.integral_of_le hab, uIcc_of_le hab, integral_Icc_eq_integral_Ioc]
  have hβ : β = RoughForm.parametricIntegral (volume.restrict (uIcc a b))
      fun t ↦ (α (u t) : RoughForm I M F 1) :=
    funext fun x ↦ (h x).trans ((e x).trans (RoughForm.parametricIntegral_def _ _ x).symm)
  rw [hβ, RoughForm.pathIntegral_parametricIntegral isCompact_uIcc
    isCompact_uIcc.measure_lt_top.ne hθ (hc.of_le (by simp)), intervalIntegral.integral_of_le hab,
    uIcc_of_le hab, integral_Icc_eq_integral_Ioc]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- **Integrals of a smooth family of closed one-forms over a path class depend smoothly on the
parameter**, on a Hausdorff boundaryless manifold. -/
theorem contMDiff_pathClassIntegral (hα : IsSmoothFamily K α)
    (hcl : ∀ t, α t ∈ closedForms I M 1) {x y : M} (q : Path.Homotopic.Quotient x y) :
    ContMDiff K 𝓘(ℝ) ∞ fun t ↦ pathClassIntegral (α t : RoughForm I M ℝ 1) q := by
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  -- Replace `γ` by a homotopic path with a smooth extension to `ℝ`.
  obtain ⟨γ', hγγ', hγ'⟩ := γ.exists_homotopic_contMDiff_extend (J := I) ⊤
  have key (t : N) : pathClassIntegral (α t : RoughForm I M ℝ 1) (.mk γ) =
      pathIntegral (α t : RoughForm I M ℝ 1) γ'.extend 0 1 := by
    rw [Path.Homotopic.Quotient.eq.2 hγγ']
    exact pathClassIntegral_mk_eq_pathIntegral ((α t).isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp (hcl t)) (hγ'.of_le (by simp))
      fun s ↦ (γ'.extend_extends' s).symm
  simp_rw [key]
  exact hα.contMDiff_pathIntegral hγ' 0 1

/-- **Integrals over a path class of a time integral of closed one-forms.** If the closed `C¹`
form `β` is, pointwise, the integral `∫ₐᵇ α_{u t} dt` of a smooth family of closed one-forms along
a continuous path `u` of parameters, then the integral of `β` over a path class is the integral
over `t ∈ [a, b]` of the integrals of the `α_{u t}` over it, on a Hausdorff boundaryless manifold.
-/
theorem pathClassIntegral_eq_intervalIntegral (hα : IsSmoothFamily K α)
    (hcl : ∀ t, α t ∈ closedForms I M 1) {u : ℝ → N} (hu : Continuous u) {a b : ℝ}
    {β : RoughForm I M ℝ 1} (hβ : IsSmoothForm I 1 β) (hβc : mextDeriv β = 0)
    (h : ∀ x, β x = intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun t ↦ (α (u t) : RoughForm I M ℝ 1) x) a b volume)
    {x y : M} (q : Path.Homotopic.Quotient x y) :
    pathClassIntegral β q = ∫ t in a..b, pathClassIntegral (α (u t) : RoughForm I M ℝ 1) q := by
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  -- Replace `γ` by a homotopic path with a smooth extension to `ℝ`.
  obtain ⟨γ', hγγ', hγ'⟩ := γ.exists_homotopic_contMDiff_extend (J := I) ⊤
  have hext (s : unitInterval) : γ' s = γ'.extend s := (γ'.extend_extends' s).symm
  rw [Path.Homotopic.Quotient.eq.2 hγγ',
    pathClassIntegral_mk_eq_pathIntegral hβ hβc (hγ'.of_le (by simp)) hext,
    hα.pathIntegral_eq_intervalIntegral hu h hγ']
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (pathClassIntegral_mk_eq_pathIntegral ((α (u t)).isSmoothForm.of_le (by simp))
    ((mem_closedForms I _).mp (hcl (u t))) (hγ'.of_le (by simp)) hext).symm

/-- **The periods of a smooth family of closed one-forms on a class of `H₁(M; ℤ)` depend smoothly
on the parameter**, on a Hausdorff boundaryless manifold. -/
theorem contMDiff_homologyPeriodHom {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {α : N → SmoothForm I M ℝ 1}
    (hα : IsSmoothFamily K α)
    (hcl : ∀ t, α t ∈ closedForms I M 1) (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    ContMDiff K 𝓘(ℝ) ∞ fun t ↦ homologyPeriodHom (α t : RoughForm I M ℝ 1) c := by
  obtain ⟨z, rfl⟩ := (H₁AddEquivHomology ℤ (.of M)).surjective c
  obtain ⟨z, rfl⟩ := H₁.mk_surjective z
  simp_rw [homologyPeriodHom_H₁AddEquivHomology_mk]
  exact contMDiff_chainsDesc (fun s ↦ hα.contMDiff_pathClassIntegral hcl _) _

/-- **Periods of a time integral of closed one-forms.** If the closed `C¹` form `β` is, pointwise,
the integral `∫ₐᵇ α_{u t} dt` of a smooth family of closed one-forms along a continuous path `u`
of parameters, then the periods of `β` on `H₁(M; ℤ)` are the integrals over `t ∈ [a, b]` of the
periods of the `α_{u t}`, on a Hausdorff boundaryless manifold. -/
theorem homologyPeriodHom_eq_intervalIntegral {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {α : N → SmoothForm I M ℝ 1}
    (hα : IsSmoothFamily K α)
    (hcl : ∀ t, α t ∈ closedForms I M 1) {u : ℝ → N} (hu : Continuous u) {a b : ℝ}
    {β : RoughForm I M ℝ 1} (hβ : IsSmoothForm I 1 β) (hβc : mextDeriv β = 0)
    (h : ∀ x, β x = intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun t ↦ (α (u t) : RoughForm I M ℝ 1) x) a b volume)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriodHom β c = ∫ t in a..b, homologyPeriodHom (α (u t) : RoughForm I M ℝ 1) c := by
  obtain ⟨z, rfl⟩ := (H₁AddEquivHomology ℤ (.of M)).surjective c
  obtain ⟨z, rfl⟩ := H₁.mk_surjective z
  simp_rw [homologyPeriodHom_H₁AddEquivHomology_mk]
  -- The periods along the simplices, as continuous functions of the time.
  let g : (TopCat.toSSet.obj (.of M)) _⦋1⦌ → C(ℝ, ℝ) := fun s ↦
    ⟨fun t ↦ pathClassIntegral (α (u t) : RoughForm I M ℝ 1) (.mk (path₁ s)),
      (hα.contMDiff_pathClassIntegral hcl _).continuous.comp hu⟩
  -- The integral over `[a, b]` of continuous functions.
  let L : C(ℝ, ℝ) →+ ℝ :=
    { toFun f := ∫ t in a..b, f t
      map_zero' := by simp
      map_add' f₁ f₂ := intervalIntegral.integral_add (f₁.continuous.intervalIntegrable a b)
        (f₂.continuous.intervalIntegrable a b) }
  have hβg : (fun s ↦ pathClassIntegral β (.mk (path₁ s))) = fun s ↦ L (g s) :=
    funext fun s ↦ hα.pathClassIntegral_eq_intervalIntegral hcl hu hβ hβc h _
  rw [hβg, ← L.coe_toIntLinearMap, ← map_chainsDesc L.toIntLinearMap]
  exact intervalIntegral.integral_congr fun t _ ↦ map_chainsDesc
    ((Pi.evalAddMonoidHom (fun _ : ℝ ↦ ℝ) t).comp
      ContinuousMap.coeFnAddMonoidHom).toIntLinearMap g _

end IsSmoothFamily

end SymplecticGeometry

end

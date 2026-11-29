/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Symplectic trivializations over an open set of the base

Let `proj : M → B` carry a smooth atlas `A` with model fibre `F`, and let `σ` be a two-form on
`F`. A *symplectic trivialization over an open set* `U ⊆ B` is a trivialization
`Φ : Bundle.Trivialization F proj` with base set `U` that is smooth with a smooth inverse and
whose coordinate changes with the charts of `A`, at each point of `U` and of their base sets,
preserve `σ`. The library has no separate name for this: it is
`Φ.IsContMDiffCoordChangeMem IM IB A (TauCeti.SmoothForm.diffeomorphStabilizer σ)`
(`Bundle.Trivialization.IsContMDiffCoordChangeMem`), with `U = Φ.baseSet`.

Such a trivialization is always an assumption here: nothing in this file shows that one exists
over a given open set.

Restricting `Φ` to a smooth `1`-periodic loop `γ` inside `U` gives the map
`(t, v) ↦ Φ⁻¹ (γ t, v)`, a symplectic trivialization along `γ` in the sense of
`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong`. So the loops in `U` can all be
trivialized compatibly, through one trivialization of the fibration over `U`.

The transgression along these trivializations is additive under the loop concatenation
`SymplecticGeometry.loopConcat`. On `[0, 1/2]` the concatenation of `γ₁` and `γ₂` is `γ₁`
reparametrized by `β (6 t - 1)`, and on `[1/2, 1]` it is `γ₂` reparametrized by `β (6 t - 4)`,
where `β = Real.smoothTransition`; each reparametrization runs once from `0` to `1`. The
integrand of the transgression form at time `t` depends on `t` only through the trivialization
and its time derivative there, so it scales by the derivative of the reparametrization, and a
change of variables in each half of the time interval gives the transgression forms along `γ₁`
and along `γ₂`.

## Main results

* `TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization`: a smooth
  `1`-periodic loop in the base set of a symplectic trivialization `Φ` has the symplectic
  trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along it.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transgressionForm_loopConcat`: for a
  map `Θ : B × F → M` that restricts to symplectic trivializations `(t, v) ↦ Θ (γ t, v)` along
  `γ₁`, `γ₂` and `loopConcat γ₁ γ₂`, the transgression form along the concatenation is the sum
  of the two others. With `Θ (b, v) = Φ⁻¹ (b, v)` this is the additivity for loops in the base
  set of `Φ`, since their concatenation lies there (`SymplecticGeometry.range_loopConcat_subset`).
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.loopTransgression_loopConcat`: the
  same for the loop transgressions `H²(M) → H¹(F)`.

## Implementation notes

The proof of `isSymplecticTrivializationAlong_of_trivialization` adapts that of
`TauCeti.MapFiber.Atlas.HasStructureGroup.isSymplecticTrivializationAlong_trivAt`
(`Fibration/LoopTrivialization.lean`), for a chart of the atlas, with the coordinate changes of
`Φ` in place of those between two charts.

The change of variables in the proof of `transgressionForm_loopConcat` follows that of Tau Ceti's
`TauCeti.rectangleIntegral_comp_prodMap`, for the integrals of two-forms over rectangles: the
integrand along `Ψ ∘ Prod.map φ id` is the integrand along `Ψ` at `φ t` times `φ' t`, and
`intervalIntegral.integral_comp_mul_deriv` applies to it. The integrand along `Ψ` is continuous
in `t` by `TauCeti.IsSmoothForm.continuous_mpullback_prodMk_apply`, applied to the map
`((s, v), t) ↦ Ψ (s + t, v)`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open Set Function SymplecticGeometry
open scoped Manifold ContDiff Topology

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops in the base set of a symplectic trivialization.** Let `Φ` be a trivialization of
`proj`, smooth with a smooth inverse, whose coordinate changes with the charts of the atlas `A`
preserve `σ` (a symplectic trivialization over its base set). Then every smooth `1`-periodic loop
`γ` whose range lies in the base set of `Φ` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it. The trivialization `Φ` is a hypothesis: this does not say
that one exists. -/
theorem isSymplecticTrivializationAlong_of_trivialization
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
    (hγΦ : range γ ⊆ Φ.baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ Φ.toOpenPartialHomeomorph.symm (γ p.1, p.2) where
  contMDiff := Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm hγ hγΦ
  periodic t v := by rw [hγp t]
  proj_apply t v := Φ.proj_symm_apply' (hγΦ (mem_range_self t))
  mem_diffeomorphStabilizer t b hb := by
    obtain ⟨φ, hφ, hφe⟩ :=
      Bundle.Trivialization.coordChangeMem_iff.1 hΦ.coordChangeMem b (γ t)
        (hγΦ (mem_range_self t)) hb
    exact ⟨φ, hφ, fun v ↦ by rw [hφe, Bundle.Trivialization.coordChange]⟩

section Concat

variable [IsManifold IM ∞ M]

omit [IsManifold IF ∞ F] [IsManifold IM ∞ M] in
/-- The chain rule for `Ψ ∘ Prod.map φ id` on `ℝ × F`, with `φ` a real function with
derivative `φ'` at `s` and `φ s = t`. -/
private theorem mfderiv_comp_prodMap_id_apply {Ψ : ℝ × F → M} {φ : ℝ → ℝ} {φ' s t : ℝ} {v : F}
    (hφ : HasDerivAt φ φ' s) (ht : φ s = t)
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v)) (a : ℝ) (w : EF) :
    mfderiv (𝓘(ℝ, ℝ).prod IF) IM (Ψ ∘ Prod.map φ id) (s, v) (a, w) =
      mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) (φ' * a, w) := by
  subst ht
  have hφm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s := hφ.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp (s, v) hΨ (hφm.prodMap mdifferentiableAt_id),
    mfderiv_prodMap hφm mdifferentiableAt_id]
  simp only [mfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv]
  -- The tangent spaces of `ℝ` and `ℝ × F` are type synonyms of `ℝ` and `ℝ × EF`: the
  -- identifications `NormedSpace.fromTangentSpace`, `ContinuousLinearMap.prodMap` and
  -- `ContinuousLinearMap.toSpanSingleton` evaluate by definition, and their evaluation lemmas do
  -- not rewrite there.
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (φ s, v))
    (Prod.ext (mul_comm a φ') (by rw [mfderiv_id]; rfl))

/-- A two-form takes the same value at equal points on the same vectors. -/
private theorem apply_eq_of_eq (τ : SmoothForm IM M ℝ 2) {x y : M} (h : x = y) (c : Fin 2 → EM) :
    τ.val x c = τ.val y c := by
  subst h
  rfl

/-- For a smooth map `Ψ : ℝ × F → M` and a smooth two-form `τ` on `M`, the value of `τ` on the
derivatives of `Ψ` at `(s, v)` along `(1, 0)` and `(0, w)` is continuous in `s`. -/
private theorem continuous_apply_mfderiv_prod {Ψ : ℝ × F → M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod IF) IM ∞ Ψ) (τ : SmoothForm IM M ℝ 2) (v : F)
    (w : EF) :
    Continuous fun s : ℝ ↦ τ.val (Ψ (s, v))
      ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (s, v) (1, 0),
        mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (s, v) (0, w)] := by
  have hT : ContMDiff ((𝓘(ℝ, ℝ).prod IF).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod IF) 1
      fun p : (ℝ × F) × ℝ ↦ (p.1.1 + p.2, p.1.2) :=
    ((contMDiff_fst.comp contMDiff_fst).add contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  have h := (τ.isSmoothForm.of_le (m := 0) (by simp)).continuous_mpullback_prodMk_apply
    ((hΨ.of_le (by simp)).comp hT) ((0 : ℝ), v)
    (![(1, 0), (0, w)] : Fin 2 → TangentSpace (𝓘(ℝ, ℝ).prod IF) ((0 : ℝ), v))
  refine h.congr fun s ↦ ?_
  have hd := (hasDerivAt_id' (0 : ℝ)).add_const s
  have hs : (fun x : ℝ ↦ x + s) 0 = s := zero_add s
  have hΨs := (hΨ (s, v)).mdifferentiableAt (by simp)
  rw [show (fun x' : ℝ × F ↦ (Ψ ∘ fun p : (ℝ × F) × ℝ ↦ (p.1.1 + p.2, p.1.2)) (x', s)) =
      Ψ ∘ Prod.map (fun x : ℝ ↦ x + s) id from rfl]
  refine (mpullback_apply_pair _ _ ((0 : ℝ), v) ((1, 0) : ℝ × EF) ((0, w) : ℝ × EF)).trans ?_
  rw [mfderiv_comp_prodMap_id_apply hd hs hΨs, mfderiv_comp_prodMap_id_apply hd hs hΨs, mul_one,
    mul_zero]
  exact apply_eq_of_eq τ (by simp) _

/-- **One half of a loop concatenation.** Let `Ψ` and `Ψ'` be smooth maps `ℝ × F → M` such that
near every `(t, v)` with `t ∈ (a, b)`, `Ψ'` is the time reparametrization `Ψ ∘ Prod.map φ id` by a
`C¹` function `φ`. Then the time integral of `τ` on the derivatives of `Ψ'` along `(1, 0)` and
`(0, w)` over `[a, b]` is that of `Ψ` over `[φ a, φ b]`. -/
private theorem integral_apply_mfderiv_prod_eq {Ψ Ψ' : ℝ × F → M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod IF) IM ∞ Ψ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (τ : SmoothForm IM M ℝ 2) (v : F)
    (w : EF) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, Ψ' =ᶠ[𝓝 (t, v)] Ψ ∘ Prod.map φ id) :
    ∫ t in a..b, τ.val (Ψ' (t, v)) ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ' (t, v) (1, 0),
        mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ' (t, v) (0, w)] =
      ∫ t in φ a..φ b, τ.val (Ψ (t, v)) ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) (1, 0),
        mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) (0, w)] := by
  rw [← intervalIntegral.integral_comp_mul_deriv (fun t _ ↦ hφ t) hφ'.continuousOn
    (continuous_apply_mfderiv_prod hΨ τ v w)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.measure_singleton b)]
    with t (htb : t ≠ b) ht
  rw [uIoc_of_le hab] at ht
  have hev := h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hΨt : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Ψ (φ t, v) :=
    (hΨ _).mdifferentiableAt (by simp)
  have hd (c : ℝ × EF) : mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ' (t, v) c =
      mfderiv (𝓘(ℝ, ℝ).prod IF) IM (Ψ ∘ Prod.map φ id) (t, v) c := by
    rw [hev.mfderiv_eq]
    -- `tangentSpaceCast` is the identity of the model space, by definition; Mathlib states no
    -- evaluation lemma for it.
    rfl
  rw [hd, hd, mfderiv_comp_prodMap_id_apply (hφ t) rfl hΨt,
    mfderiv_comp_prodMap_id_apply (hφ t) rfl hΨt, mul_zero, mul_one, Function.comp_apply]
  refine (apply_eq_of_eq τ hev.eq_of_nhds _).trans ?_
  generalize mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (φ t, v) = L
  have hL : L (φ' t, 0) = φ' t • L (1, 0) := by
    refine (congrArg L ?_).trans (L.map_smul _ _)
    exact Prod.ext (mul_one _).symm (smul_zero _).symm
  have hsm := (τ.val (Ψ (φ t, v))).map_update_smul ![L (1, 0), L (0, w)] 0 (φ' t) (L (1, 0))
  rw [show Function.update ![L (1, 0), L (0, w)] 0 (φ' t • L (1, 0)) =
      ![φ' t • L (1, 0), L (0, w)] from Fin.update_cons_zero ..,
    show Function.update ![L (1, 0), L (0, w)] 0 (L (1, 0)) = ![L (1, 0), L (0, w)] from
      Fin.update_cons_zero ..] at hsm
  rw [hL]
  exact hsm.trans (mul_comm _ _)

/-- The transgression form along `Ψ`, at `v` on `w 0`, is the time integral of `τ` on the
derivatives of `Ψ` at `(t, v)` along `(1, 0)` and `(0, w 0)`. -/
private theorem transgressionForm_apply_eq_integral {γ : ℝ → B} {Ψ : ℝ × F → M}
    (hΨ : A.IsSymplecticTrivializationAlong IM σ γ Ψ) (τ : SmoothForm IM M ℝ 2) (v : F)
    (w : Fin 1 → TangentSpace IF v) :
    (hΨ.transgressionForm τ).val v w = ∫ t in (0 : ℝ)..1, τ.val (Ψ (t, v))
      ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) (1, 0),
        mfderiv (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) (0, w 0)] := by
  rw [hΨ.transgressionForm_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  funext i
  -- The entries of the `Matrix.vecCons` vectors reduce by definition; their evaluation lemmas do
  -- not rewrite, since the vectors live in tangent-space type synonyms.
  refine Fin.cases rfl (fun j ↦ ?_) i
  rw [Fin.fin_one_eq_zero j]
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Ψ (t, v) :=
    hΨ.contMDiff.mdifferentiableAt (by simp)
  exact (hm.mfderiv_uncurry_apply_zero_mk (f := Function.curry Ψ) (w 0)).symm

/-- **The transgression form is additive under loop concatenation.** Let `Θ : B × F → M` and
let `γ₁`, `γ₂` be loops of the base such that `(t, v) ↦ Θ (γ t, v)` is a symplectic
trivialization along `γ`, for `γ` each of `γ₁`, `γ₂` and their loop concatenation
`SymplecticGeometry.loopConcat γ₁ γ₂`. Then the transgression form along the concatenation is the
sum of those along `γ₁` and along `γ₂`. This applies to the trivializations
`(t, v) ↦ Φ⁻¹ (γ t, v)` that a symplectic trivialization `Φ` over an open set gives along the
loops in its base set (`isSymplecticTrivializationAlong_of_trivialization`), since the loop
concatenation of two of them lies in the base set (`SymplecticGeometry.range_loopConcat_subset`). -/
theorem IsSymplecticTrivializationAlong.transgressionForm_loopConcat {Θ : B × F → M}
    {γ₁ γ₂ : ℝ → B}
    (hc : A.IsSymplecticTrivializationAlong IM σ (loopConcat γ₁ γ₂)
      fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
    (h₁ : A.IsSymplecticTrivializationAlong IM σ γ₁ fun p ↦ Θ (γ₁ p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ γ₂ fun p ↦ Θ (γ₂ p.1, p.2))
    (τ : SmoothForm IM M ℝ 2) :
    hc.transgressionForm τ = h₁.transgressionForm τ + h₂.transgressionForm τ := by
  refine Subtype.ext (funext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  rw [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    transgressionForm_apply_eq_integral hc, transgressionForm_apply_eq_integral h₁,
    transgressionForm_apply_eq_integral h₂]
  -- On `[0, 1/2]` the concatenation runs through `γ₁` reparametrized by `β (6 t - 1)`, and on
  -- `[1/2, 1]` through `γ₂` reparametrized by `β (6 t - 4)`, where `β = Real.smoothTransition`.
  have hd (c t : ℝ) : HasDerivAt (fun t ↦ Real.smoothTransition (6 * t - c))
      (deriv Real.smoothTransition (6 * t - c) * 6) t := by
    refine ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (6 * t - c)).hasDerivAt).comp t (((hasDerivAt_id t).const_mul 6).sub_const c)).congr_deriv ?_
    ring
  have hd' (c : ℝ) : Continuous fun t ↦ deriv Real.smoothTransition (6 * t - c) * 6 :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop)).mul
      continuous_const
  have hcc := (continuous_apply_mfderiv_prod hc.contMDiff τ v (w 0)).intervalIntegrable
    (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hcc _ _) (hcc _ _),
    integral_apply_mfderiv_prod_eq (Ψ' := fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
      h₁.contMDiff (hd 1) (hd' 1) τ v (w 0) (by norm_num)
      fun t ht ↦ ?_,
    integral_apply_mfderiv_prod_eq (Ψ' := fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
      h₂.contMDiff (hd 4) (hd' 4) τ v (w 0) (by norm_num)
      fun t ht ↦ ?_]
  · norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ v))]
      with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [loopConcat_def, loopwiseTrans_of_lt _ _ hp.1.1 hp.1.2]
    rfl
  · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ v))]
      with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [loopConcat_def, loopwiseTrans_of_le _ _ hp.1.1.le hp.1.2.le]
    rfl

/-- **The loop transgression is additive under loop concatenation.** With the trivializations of
`IsSymplecticTrivializationAlong.transgressionForm_loopConcat`, the loop transgression
`H²(M) → H¹(F)` along the loop concatenation `SymplecticGeometry.loopConcat γ₁ γ₂` is the sum of
those along `γ₁` and along `γ₂`. -/
theorem IsSymplecticTrivializationAlong.loopTransgression_loopConcat {Θ : B × F → M}
    {γ₁ γ₂ : ℝ → B}
    (hc : A.IsSymplecticTrivializationAlong IM σ (loopConcat γ₁ γ₂)
      fun p ↦ Θ (loopConcat γ₁ γ₂ p.1, p.2))
    (h₁ : A.IsSymplecticTrivializationAlong IM σ γ₁ fun p ↦ Θ (γ₁ p.1, p.2))
    (h₂ : A.IsSymplecticTrivializationAlong IM σ γ₂ fun p ↦ Θ (γ₂ p.1, p.2)) :
    hc.loopTransgression = h₁.loopTransgression + h₂.loopTransgression := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM (M := M) 2 x
  rw [LinearMap.add_apply, loopTransgression_mk, loopTransgression_mk, loopTransgression_mk,
    ← map_add]
  exact congrArg _ (Subtype.ext (hc.transgressionForm_loopConcat h₁ h₂ τ))

end Concat

end TauCeti.MapFiber.Atlas

end

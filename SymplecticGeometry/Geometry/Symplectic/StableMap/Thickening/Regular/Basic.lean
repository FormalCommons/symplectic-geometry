/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIso

/-!
# The regular locus of the thickened spaces: the frozen term and the pullback along an unfolding

This file begins the regular locus of the thickened spaces of stable maps ([Pardon2016],
Definition 9.2.5). It studies the pullback along an unfolding of a chart: how it changes under a
homeomorphism of fibres, which the moving term (`Thickening/Regular/MovingPullback/Basic.lean`)
uses, and its derivative in the marks, which serves the mark term
(`Thickening/Regular/MarkTerm/Basic.lean`) and the derivative of the moving term
(`Thickening/Regular/MovingPullback/Deriv.lean`). It ends with the frozen perturbation term of a
thickened map.

* `SymplecticGeometry.StableMap.Datum.pullbackPerturbation J α φ`: for a thickening datum `α`
  and an isomorphism `φ` from a marked curve to a fibre of its chart, the perturbation term with
  parameters in the obstruction space `α.E` whose value at a map `u`, a point `z` and a vector
  `e` is the antilinear part, for the complex structure of the curve and for `J` at `u z`, of
  `α.chart.pullback (α.perturbation e).val φ u z` (`SymplecticGeometry.CurveChart.pullback`). The
  pullback is only known to be differentiable in the point of the curve, so the term is built from
  `SymplecticGeometry.StableMap.Perturbation.ofPointwise`, which asks smoothness in `u z` alone
  (`SymplecticGeometry.StableMap.Datum.isPointwiseTerm_complexAntilinearPart_pullback`); since
  these terms are linear in `e`, it is
  `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear` of them.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation x`: for a thickened map `x`, the
  sum over the data `α` of the terms of `α` along the fixed isomorphisms `x.φ α`, each read on
  the `α`-th factor of the parameters `(α : A) → α.val.E`, for the structure `Jfam x.p`. It is
  linear in the parameters, as every perturbation term is, and by the thickened equation
  `∂bar_{J_p} x.u` plus its value at `(x.u, x.e)` vanishes
  (`SymplecticGeometry.StableMap.ThickenedMap.delbar_add_frozenPerturbation_eq_zero`). At a
  point `z` it depends on the map `u` only through `u z`
  (`SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_toFun_eq_const`).


The smoothness and the vanishing of the pullback itself along an unfolding are proved for any
relative form of a chart in `Thickening/PullbackIso.lean`
(`SymplecticGeometry.CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`,
`SymplecticGeometry.CurveChart.eventually_pullback_iso_eq_zero_of_eventually` and their
variants); this file applies them to the perturbation `(α.perturbation e).val`, which is a smooth
relative form (`SymplecticGeometry.CurveChart.perturbationForms_le_smoothRelativeForms`) that
vanishes near the nodes and the marks.

The mark term needs the derivative of this pullback in the marks:

* `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv α e w z q`: the differential, at the
  present position of the auxiliary marks, of the map sending a position `y ∈ w.U` to the
  pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value
  `q`. The pullback is smooth in `y` for every `z`
  (`SymplecticGeometry.CurveChart.contMDiff_pullback_iso`), so the derivative is linear in
  `e`: it is the real linear map `Datum.pullbackIsoDerivₗ w z q` of `e`, so it is additive and
  homogeneous in `e` and commutes with finite sums (`Datum.pullbackIsoDeriv_add`,
  `Datum.pullbackIsoDeriv_smul`, `Datum.pullbackIsoDeriv_sum`). Read on the source in the
  trivialization at a fixed point `z₀` and on the target in a trivialization of `TM`, it is
  smooth jointly in `z` and `q`
  (`Datum.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp`), by Tau Ceti's
  `TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`, the derivative at a fixed
  point of a jointly smooth family, applied to the joint smoothness above with `(z, q)` as the
  parameter (`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`); near a flag
  point it vanishes
  (`Datum.eventually_pullbackIsoDeriv_eq_zero_of_mem`). Its antilinear part in each direction of
  the marks is smooth jointly in `z` and `q` too
  (`Datum.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv_comp`),
  since the source change commutes with taking that part. At a fixed point `z` it is smooth in
  `q`, and so is its antilinear part
  (`Datum.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv`,
  `Datum.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv`). It
  vanishes where the perturbation vanishes near the image of `z`
  (`Datum.pullbackIsoDeriv_eq_zero`), since
  then the pullback itself vanishes for every nearby position of the marks
  (`CurveChart.eventually_pullback_iso_eq_zero_of_eventually`);
  hence it vanishes near the nodes and the marks (`Datum.eventually_pullbackIsoDeriv_eq_zero`).


## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.1, 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {d : FlagPairData ι Flag X}
  (J : SmoothAlmostComplexStructure I M) (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

/-- At each point `z` and target point `y`, the antilinear part, for the complex structure of the
component of `z` and for `J y`, of the pullback of the perturbation of `e` along `φ` for the
constant map with value `y` is a pointwise term. -/
theorem isPointwiseTerm_complexAntilinearPart_pullback (e : α.E) :
    Perturbation.IsPointwiseTerm J fun (z : Σ i, X i) (y : M) ↦
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap
        (α.chart.pullback (α.perturbation e).val φ (fun _ ↦ y) z) :
          ℂ →ₗ[ℝ] TangentSpace I y) where
  isComplexAntilinear z y :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    (α.chart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback J
      (α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property) φ z
        y₀).of_le (by simp)

/-- **The perturbation term of a datum along an isomorphism** `φ` from a marked curve to a fibre
of its chart, with parameters in the obstruction space `α.E`: its value at a map `u`, a point `z`
and a vector `e` is the antilinear part, for the complex structure of the component of `z` and for
`J` at `u z`, of the pullback of the perturbation of `e` along `φ`
(`Datum.pullbackPerturbation_toFun_apply`). It is the perturbation term of the pointwise terms of
`Datum.isPointwiseTerm_complexAntilinearPart_pullback`, which are linear in `e`
(`Perturbation.ofPointwiseLinear`), as the composite of the perturbation, `CurveChart.pullbackₗ` at
the constant map and the antilinear part. -/
def pullbackPerturbation : Perturbation X α.E J :=
  Perturbation.ofPointwiseLinear (T := fun z y ↦
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap ∘ₗ α.chart.pullbackₗ φ (fun _ ↦ y) z ∘ₗ
          (α.chart.perturbationForms I M).subtype ∘ₗ α.perturbation)
    fun e ↦ by
      simpa only [LinearMap.comp_apply, CurveChart.pullbackₗ_apply, Submodule.subtype_apply,
        LinearEquiv.coe_toLinearMap] using
        α.isPointwiseTerm_complexAntilinearPart_pullback J φ e

/-- The value of the perturbation term of a datum along `φ`: the antilinear part, for the complex
structure of the component of `z` and for `J (u z)`, of the pullback of the perturbation of `e`
along `φ`. -/
@[simp]
theorem pullbackPerturbation_toFun_apply (u : (Σ i, X i) → M) (z : Σ i, X i) (e : α.E) :
    (α.pullbackPerturbation J φ).toFun u z e = LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u z)).toLinearMap
        (α.chart.pullback (α.perturbation e).val φ u z)) := by
  rw [pullbackPerturbation, Perturbation.ofPointwiseLinear_toFun_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, CurveChart.pullbackₗ_apply,
    LinearEquiv.coe_toLinearMap]
  rw [← α.chart.pullback_eq_pullback_const (α.perturbation e).val φ u z]

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] in
/-- **The pullback along an arrow followed by an identity of the total space.** If `ψ` acts as
`φ`, and `f` is an arrow from the curve over `b`, with any marking, to the curve over `b'` that
sends each point to itself in the total space of the chart, then the pullback along `ψ` followed
by `f` is the pullback along `φ`: such an arrow lies over `b' = b` and acts as the identity. -/
theorem pullback_trans_eq_of_fibreHomeomorph (e : α.E) {m m' : Marking d (Fin n ⊕ Fin α.r)}
    {b b' : α.chart.B} {m₁ : Marking (α.chart.fibre b).data (Fin n ⊕ Fin α.r)}
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m m₁) (f : AuxiliaryIso 𝓘(ℂ) ∞ m₁ (α.chart.fibre b').marking)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking) (hψ : ∀ z, ψ z = φ z)
    (hf : ∀ z, (α.chart.fibreHomeomorph b' (Quotient.mk _ (f z)) : α.chart.X) =
      α.chart.fibreHomeomorph b (Quotient.mk _ z))
    (u : (Σ i, X i) → M) :
    α.chart.pullback (α.perturbation e).val (ψ.trans f) u =
      α.chart.pullback (α.perturbation e).val φ u := by
  obtain rfl : b' = b := α.chart.eq_of_fibreHomeomorph _ hf
  have hf' := α.chart.toIso_eq_refl_of_fibreHomeomorph f hf
  refine α.chart.pullback_congr (α.perturbation e).val (funext fun z ↦ ?_) u
  rw [AuxiliaryIso.trans_apply, ← AuxiliaryIso.coe_toIso f, hf', Iso.refl_apply, hψ]

end Datum

namespace Datum

section Unfolding

variable (α : Datum I M g n) (e : α.E) {b : α.chart.B} (w : α.chart.Unfolding b)
  {z : Σ i, (α.chart.fibre b).X i}

/-! ### The derivative of the pullback along an unfolding in the marks -/

/-- **The derivative of the pullback along an unfolding in the marks.** For a point `z` of the
normalization of the curve over `b` and `q : M`, the differential, at the present position of the
auxiliary marks, of the map that sends a position `y ∈ w.U` of the marks to the pullback of the
perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`. Its value on a
vector `v` of the space of tuples is a real linear map from the tangent space at `z` to
`T_q M`. -/
def pullbackIsoDeriv (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F :=
  mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
    𝓘(ℝ, ℂ →L[ℝ] F)
    (fun y : w.U ↦ LinearMap.toContinuousLinearMap
      (α.chart.pullback (α.perturbation e).val (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q))
    ⟨_, w.center_mem⟩

theorem pullbackIsoDeriv_def (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv e w z q =
      mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ →L[ℝ] F)
        (fun y : w.U ↦ LinearMap.toContinuousLinearMap
          (α.chart.pullback (α.perturbation e).val (w.iso y) (fun _ ↦ q) z :
            ℂ →ₗ[ℝ] TangentSpace I q))
        ⟨_, w.center_mem⟩ :=
  (rfl)

/-- The derivative of the pullback along an unfolding vanishes when the pullback vanishes for the
positions of the marks near their present position. -/
theorem pullbackIsoDeriv_eq_zero_of_eventually {z : Σ i, (α.chart.fibre b).X i} {q : M}
    (h : ∀ᶠ y in 𝓝 (⟨_, w.center_mem⟩ : w.U),
      α.chart.pullback (α.perturbation e).val (w.iso y) (fun _ ↦ q) z = 0) :
    α.pullbackIsoDeriv e w z q = 0 := by
  have h' : (fun y : w.U ↦ (LinearMap.toContinuousLinearMap
      (α.chart.pullback (α.perturbation e).val (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q) :
        ℂ →L[ℝ] F))
        =ᶠ[𝓝 (⟨_, w.center_mem⟩ : w.U)] fun _ ↦ 0 := by
    filter_upwards [h] with y hy
    ext v
    exact LinearMap.congr_fun hy v
  rw [pullbackIsoDeriv_def, h'.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  rfl

/-- The derivative of the pullback along an unfolding vanishes at the flag points, where the
pullback vanishes for every position of the marks. -/
theorem pullbackIsoDeriv_eq_zero_of_mem {z : Σ i, (α.chart.fibre b).X i}
    (hz : z ∈ flagPointSet (α.chart.fibre b).data) (q : M) : α.pullbackIsoDeriv e w z q = 0 :=
  α.pullbackIsoDeriv_eq_zero_of_eventually e w <| .of_forall fun y ↦
    α.chart.pullback_eq_zero_of_mem (α.perturbation e).val (w.iso y) _
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)

/-- The derivative of the pullback along an unfolding vanishes near a flag point: for every `z`
near a flag point `z₀`, and every `q`, it is zero. -/
theorem eventually_pullbackIsoDeriv_eq_zero_of_mem {z₀ : Σ i, (α.chart.fibre b).X i}
    (hz₀ : z₀ ∈ flagPointSet (α.chart.fibre b).data) :
    ∀ᶠ z in 𝓝 z₀, ∀ q : M, α.pullbackIsoDeriv e w z q = 0 := by
  have h := CurveChart.eventually_pullback_iso_eq_zero_of_mem_flagPointSet (w := w)
    (NodalCurveFamily.relativeFormsVanishingNear_anti _ _ _ Set.subset_union_left
      (α.chart.perturbationForms_le_relativeFormsVanishingNear (α.perturbation e).property))
    ⟨_, w.center_mem⟩ hz₀
  rw [nhds_prod_eq] at h
  obtain ⟨P, hc, Q, hV, hcV⟩ := Filter.eventually_prod_iff.mp h
  filter_upwards [hV] with z hz q
  exact α.pullbackIsoDeriv_eq_zero_of_eventually e w (hc.mono fun y hy ↦ hcV hy hz _)

variable {α e w} in
/-- **The derivative of the pullback along an unfolding vanishes where the perturbation vanishes
near the point.** If the perturbation of `e` vanishes at every point of the smooth locus whose
image in the total space is near the image of `z`, then the derivative at `z` is zero, for every
`q`. -/
theorem pullbackIsoDeriv_eq_zero {z : Σ i, (α.chart.fibre b).X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph b (Quotient.mk _ z) : α.chart.X), ∀ p : α.chart.Y × M,
      α.chart.family.incl p.1 = x → (α.perturbation e : α.chart.family.RelativeForms I M) p = 0)
    (q : M) : α.pullbackIsoDeriv e w z q = 0 := by
  refine α.pullbackIsoDeriv_eq_zero_of_eventually e w ?_
  rw [← w.fibreHomeomorph_iso_center z] at h
  exact ((Continuous.prodMk_left z).continuousAt.eventually
    (CurveChart.eventually_pullback_iso_eq_zero_of_eventually h)).mono fun _ hy ↦ hy q

variable {α e w} in
/-- **The derivative of the pullback along an unfolding vanishes near the nodes and the marks**:
on a neighbourhood of the nodes and the marks of the fibres in the total space of the chart, the
derivative vanishes at every point `z` of the normalization of the curve over `b` whose image lies
there, for every `q`. -/
theorem eventually_pullbackIsoDeriv_eq_zero :
    ∀ᶠ x in 𝓝ˢ (α.chart.family.nodes ∪ α.chart.markSet), ∀ z : Σ i, (α.chart.fibre b).X i,
      (α.chart.fibreHomeomorph b (Quotient.mk _ z) : α.chart.X) = x →
        ∀ q, α.pullbackIsoDeriv e w z q = 0 := by
  filter_upwards [(NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
    (α.chart.perturbationForms_le_relativeFormsVanishingNear
      (α.perturbation e).property)).eventually_nhdsSet] with x hx z hz
  exact pullbackIsoDeriv_eq_zero (hz ▸ hx)

/-- The derivative in the marks of the pullback along an unfolding, at `z` and for the constant
map with value `q`, as a real linear map of the vector of the obstruction space:
`e ↦ α.pullbackIsoDeriv e w z q`. -/
def pullbackIsoDerivₗ (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.E →ₗ[ℝ] (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F where
  toFun e := α.pullbackIsoDeriv e w z q
  map_add' e e' := by
    have hs := fun e : α.E ↦
      α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property
    refine ((((α.chart.contMDiff_pullback_iso (hs e) w z q).mdifferentiableAt
      (by simp)).hasMFDerivAt.add
      ((α.chart.contMDiff_pullback_iso (hs e') w z q).mdifferentiableAt (by simp)).hasMFDerivAt)
        |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    rw [map_add, Submodule.coe_add]
    exact LinearMap.congr_fun (α.chart.pullback_add _ _ (w.iso y) (fun _ ↦ q) z) v
  map_smul' t e := by
    have hs := α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property
    refine ((((α.chart.contMDiff_pullback_iso hs w z q).mdifferentiableAt
      (by simp)).hasMFDerivAt.const_smul t).congr_of_eventuallyEq
        (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    rw [map_smul, Submodule.coe_smul]
    exact LinearMap.congr_fun (α.chart.pullback_smul t _ (w.iso y) (fun _ ↦ q) z) v

/-- The bundled derivative at `e` is the derivative of the pullback of the perturbation of
`e`. -/
@[simp]
theorem pullbackIsoDerivₗ_apply (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDerivₗ w z q e = α.pullbackIsoDeriv e w z q :=
  (rfl)

/-- The derivative of the pullback of the zero vector along an unfolding is zero. -/
@[simp]
theorem pullbackIsoDeriv_zero (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv 0 w z q = 0 :=
  map_zero (α.pullbackIsoDerivₗ w z q)

/-- The derivative of the pullback along an unfolding is additive in the vector of the
obstruction space. -/
theorem pullbackIsoDeriv_add (e' : α.E) (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (e + e') w z q =
      α.pullbackIsoDeriv e w z q + α.pullbackIsoDeriv e' w z q :=
  map_add (α.pullbackIsoDerivₗ w z q) e e'

/-- The derivative of the pullback along an unfolding of a finite sum of vectors of the
obstruction space is the sum of the derivatives. -/
theorem pullbackIsoDeriv_sum {κ : Type*} (s : Finset κ) (e : κ → α.E)
    (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (∑ k ∈ s, e k) w z q = ∑ k ∈ s, α.pullbackIsoDeriv (e k) w z q :=
  map_sum (α.pullbackIsoDerivₗ w z q) e s

/-- The derivative of the pullback along an unfolding is homogeneous in the vector of the
obstruction space. -/
theorem pullbackIsoDeriv_smul (t : ℝ) (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (t • e) w z q = t • α.pullbackIsoDeriv e w z q :=
  map_smul (α.pullbackIsoDerivₗ w z q) t e

/-- **The derivative of the pullback along an unfolding is smooth in the point and the target
point.** For points `z₀` of the normalization of the curve over `b` and `q₀` of `M`, the derivative
in the marks of the pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant
map with value `q`, read on the source in the trivialization of the tangent bundle of the
normalization at `z₀` and on the target in the trivialization of the tangent bundle of `M` at
`q₀`, is smooth in `(z, q)` at `(z₀, q₁)` for every `q₁` in the chart source at `q₀`.

Off the flag points this follows from the joint smoothness in the marks, the point and the target
point, `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`, by Tau Ceti's
`TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry` with `(z, q)` as the parameter;
near a flag point the derivative vanishes (`Datum.eventually_pullbackIsoDeriv_eq_zero_of_mem`).
-/
theorem contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp
    (z₀ : Σ i, (α.chart.fibre b).X i) {q₀ q₁ : M} (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun p : (Σ i, (α.chart.fibre b).X i) × M ↦
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
            ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.1) ∘L
          ContinuousLinearMap.compL ℝ ℂ F F
            ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2)) ∘L
          α.pullbackIsoDeriv e w p.1 p.2)
      (z₀, q₁) := by
  set c : w.U := ⟨_, w.center_mem⟩
  have hs := α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property
  by_cases hz₀ : z₀ ∈ flagPointSet (α.chart.fibre b).data
  · refine contMDiffAt_const (c := 0).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (α.eventually_pullbackIsoDeriv_eq_zero_of_mem e w hz₀)] with p hp
    rw [hp, ContinuousLinearMap.comp_zero]
  set T := trivializationAt F (TangentSpace I) q₀
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- The pullback along `w.iso y`, read through `Tz` and `T`, as a function of `(z, q)` and `y`.
  set G : (Σ i, (α.chart.fibre b).X i) × M → w.U → ℂ →L[ℝ] F := fun p y ↦
    T.continuousLinearMapAt ℝ p.2 ∘L
      LinearMap.toContinuousLinearMap
        (α.chart.pullback (α.perturbation e).val (w.iso y) (fun _ ↦ p.2) p.1 :
          ℂ →ₗ[ℝ] TangentSpace I p.2) ∘L
      Tz.symmL ℝ p.1
  have hG : ContMDiffAt ((𝓘(ℝ, ℂ).prod I).prod (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞ (Function.uncurry G) ((z₀, q₁), c) :=
    (α.chart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hs w hz₀ c hq₁).comp
      ((z₀, q₁), c)
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine (TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry hG
    (by simp)).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  -- `G p` is the pullback followed by a fixed continuous linear map of `ℂ →L[ℝ] F`.
  -- The `mfderiv` in `pullbackIsoDeriv` unfolds here to `mvfderiv`, its value in `ℂ →L[ℝ] F`.
  exact (((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (Tz.symmL ℝ p.1) ∘L
    ContinuousLinearMap.compL ℝ ℂ F F (T.continuousLinearMapAt ℝ p.2)).mvfderiv_comp
      ((α.chart.contMDiff_pullback_iso hs w p.1 p.2).mdifferentiableAt (by simp))).symm

/-- **The derivative of the pullback along an unfolding is smooth in the target point.** For a
point `z` of the normalization of the curve over `b`, the derivative in the marks of the pullback
of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`, read in
the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `q` on the chart source at
`q₀`.

This is `Datum.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp` at the point `z`,
where the source change is the identity (`TauCeti.Manifold.symmL_trivializationAt_self`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv
    (z : Σ i, (α.chart.fibre b).X i) (q₀ : M) :
    ContMDiffOn I 𝓘(ℝ, (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun q ↦ ContinuousLinearMap.compL ℝ ℂ F F
        ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q) ∘L
          α.pullbackIsoDeriv e w z q)
      (chartAt H q₀).source := by
  intro q₁ hq₁
  -- The joint statement at the point `z`, along `q ↦ (z, q)`; its source change at `z` is the
  -- identity.
  refine (((α.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp e w z hq₁).comp q₁
      (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
      (.of_forall fun q ↦ ?_)).contMDiffWithinAt
  ext v u
  exact congrArg _ (Manifold.symmL_trivializationAt_self (I := 𝓘(ℝ, ℂ)) z u).symm

/-- **The antilinear part of the derivative of the pullback along an unfolding is smooth in the
target point.** For a point `z` of the normalization of the curve over `b` and a direction `v` of
the space of tuples, the complex-antilinear part, for the complex structure of the component of
`z` and for `J` at `q`, of the derivative in the marks at `v` of the pullback of the perturbation
of `e` at `z`, for the constant map with value `q`, read in the trivialization of the tangent
bundle of `M` at `q₀`, is smooth in `q` on the chart source at `q₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv
    (J : SmoothAlmostComplexStructure I M) (z : Σ i, (α.chart.fibre b).X i) (v : Fin α.r → ℂ)
    (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun q ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            ((α.chart.fibre b).X z.1)).almostComplexStructureAt z.2).toLinearMap
          (J.almostComplexStructureAt q).toLinearMap
          ((α.pullbackIsoDeriv e w z q v : ℂ →ₗ[ℝ] F) : ℂ →ₗ[ℝ] TangentSpace I q)))
      (chartAt H q₀).source :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart _ _
    (fun _ hq ↦ by simpa using hq)
    ((α.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv e w z q₀).clm_apply
      contMDiffOn_const)

/-- **The antilinear part of the derivative of the pullback along an unfolding is smooth in the
point and the target point.** For points `z₀` of the normalization of the curve over `b` and `q₀`
of `M`, and a direction `v` of the space of tuples, the complex-antilinear part, for the complex
structure of the component of `z` and for `J` at `q`, of the derivative in the marks at `v` of the
pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`,
read on the source in the trivialization of the tangent bundle of the normalization at `z₀` and
on the target in the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `(z, q)` at
`(z₀, q₁)` for every `q₁` in the chart source at `q₀`.

This follows from `Datum.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp` by
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`, as
`CurveChart.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso_comp` does:
the change of source coordinates near `z₀` is complex linear, so it commutes with taking the
antilinear part. -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv_comp
    (J : SmoothAlmostComplexStructure I M) (z₀ : Σ i, (α.chart.fibre b).X i) (v : Fin α.r → ℂ)
    {q₀ q₁ : M} (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := ℂ →L[ℝ] F) (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : (Σ i, (α.chart.fibre b).X i) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
          LinearMap.toContinuousLinearMap (complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              ((α.chart.fibre b).X p.1.1)).almostComplexStructureAt p.1.2).toLinearMap
            (J.almostComplexStructureAt p.2).toLinearMap
            ((α.pullbackIsoDeriv e w p.1 p.2 v : ℂ →ₗ[ℝ] F) : ℂ →ₗ[ℝ] TangentSpace I p.2)) ∘L
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.1)
      (z₀, q₁) := by
  refine (J.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    (Z := Σ i, (α.chart.fibre b).X i) (continuousAt_fst (p := (z₀, q₁))) contMDiffAt_snd hq₁
    ((α.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp e w z₀ hq₁).clm_apply
      (contMDiffAt_const (c := v)))).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  -- The complex structures of the curve at `p.1` and of its component at `p.1.2` are both
  -- multiplication by `i`.
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
  -- The two sides now differ only in implicit types, the tangent spaces at `p.1.2` and at `p.1`,
  -- which are both `ℂ` by definition.
  rfl

end Unfolding

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- **The frozen perturbation term** of a thickened map `x`, for the structure `Jfam x.p` on the
normalization of its curve, with parameters `(α : A) → α.val.E`: the sum over the data `α` of the
perturbation terms of `α` along the fixed isomorphisms `x.φ α`, each read on the `α`-th
parameter. Its value at a map `u`, a point `z` and parameters `e` is the sum over `α` of the
antilinear parts, for `Jfam x.p` at `u z`, of the pullbacks of the perturbations of `e α` along
`x.φ α` (`ThickenedMap.frozenPerturbation_toFun_apply`), so it depends on `u` only through
`u z`. -/
def frozenPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (α.val.pullbackPerturbation (Jfam x.p) (x.φ α)).comp (ContinuousLinearMap.proj α)

/-- The value of the frozen perturbation term of a thickened map `x`: the sum over the data `α`
of the antilinear parts, for the complex structure of the curve and for `Jfam x.p` at `u z`, of
the pullbacks of the perturbations of `e α` along `x.φ α`. -/
@[simp]
theorem frozenPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun u z e = ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e α)).val (x.φ α) u z)) := by
  simp [frozenPerturbation, sum_apply]

/-- The value of the frozen perturbation term of a thickened map `x` at the vector of parameters
that is `e` at the datum `α` and zero at the other data: the antilinear part, for the complex
structure of the curve and for `Jfam x.p` at `u z`, of the pullback of the perturbation of `e`
along `x.φ α`. -/
theorem frozenPerturbation_toFun_single [DecidableEq A] (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) (α : A) (e : α.val.E) :
    x.frozenPerturbation.toFun u z (Pi.single (M := fun a : A ↦ a.val.E) α e) =
      LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
          (α.val.chart.pullback (α.val.perturbation e).val (x.φ α) u z)) := by
  rw [frozenPerturbation_toFun_apply, Finset.sum_eq_single α]
  · rw [Pi.single_eq_same (M := fun a : A ↦ a.val.E)]
  · intro a _ ha
    rw [Pi.single_eq_of_ne (M := fun a : A ↦ a.val.E) ha, map_zero, ZeroMemClass.coe_zero,
      CurveChart.pullback_zero, map_zero, map_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The frozen perturbation term at `z` depends on the map `u` only through its value `u z`: it is
the term at the constant map with that value. -/
theorem frozenPerturbation_toFun_eq_const (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.frozenPerturbation.toFun u z = x.frozenPerturbation.toFun (fun _ ↦ u z) z := by
  ext e : 1
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [α.val.chart.pullback_eq_pullback_const (α.val.perturbation (e α)).val (x.φ α) u z]

/-- **The thickened equation through the frozen term**: at the map and the vectors of a thickened
map `x`, `∂bar_{J_p} x.u` plus the frozen perturbation term vanishes at every point. -/
theorem delbar_add_frozenPerturbation_eq_zero (z : Σ i, x.curve.X i) :
    delbar (Jfam x.p) x.u z + x.frozenPerturbation.toFun x.u z x.e = 0 := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [frozenPerturbation_toFun_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_zero]
  simpa using x.delbar_add_sum_eq_zero z

end ThickenedMap

end StableMap

end SymplecticGeometry

end

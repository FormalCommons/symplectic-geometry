/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# The derivative in the marks of the pullback along an unfolding

Let `c` be a chart of stable curves, `η` a relative form of its family and `w` an unfolding of
`c` at `b`. This file studies the differential, at the present position of the auxiliary marks,
of the map sending a position `y ∈ w.U` of the marks to the pullback
`c.pullback η (w.iso y) (fun _ ↦ q) z` (`SymplecticGeometry.CurveChart.pullback`), for a point
`z` of the normalization of the curve over `b` and the constant map with value `q : M`. The mark
term of the regular locus of the thickened spaces of stable maps ([Pardon2016], Definition 9.2.5)
applies it to the perturbation of a thickening datum.

* `SymplecticGeometry.CurveChart.pullbackIsoDeriv c η w z q`: that differential, an `mfderiv`,
  so it is defined for every relative form.
* Vanishing. It vanishes when the pullback vanishes for the positions of the marks near the
  present one (`CurveChart.pullbackIsoDeriv_eq_zero_of_eventually`), hence at the flag points
  (`CurveChart.pullbackIsoDeriv_eq_zero_of_mem`), near a flag point when `η` vanishes near the
  nodes (`CurveChart.eventually_pullbackIsoDeriv_eq_zero_of_mem`), where `η` vanishes near the
  image of `z` (`CurveChart.pullbackIsoDeriv_eq_zero`), and near a set where `η` vanishes nearby
  (`CurveChart.eventually_pullbackIsoDeriv_eq_zero`). These follow from the vanishing of the
  pullback itself, jointly in the marks and the point
  (`CurveChart.eventually_pullback_iso_eq_zero_of_eventually`).
* Linearity. For a smooth relative form the pullback is smooth in the marks
  (`CurveChart.contMDiff_pullback_iso`), so it has the derivative `pullbackIsoDeriv`
  (`CurveChart.hasMFDerivAt_pullback_iso`), which is linear on the smooth relative forms:
  `CurveChart.pullbackIsoDerivₗ`, with `CurveChart.pullbackIsoDeriv_add`, `_smul` and `_sum` for
  smooth forms, and `CurveChart.pullbackIsoDeriv_zero`.
* Smoothness, for a smooth relative form. Read on the source in the trivialization at a fixed
  point `z₀` and on the target in a trivialization of `TM`, the derivative is smooth jointly in
  `z` and `q` at a point `z₀` that is not a flag point
  (`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem`), by Tau
  Ceti's `TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`, the derivative at a fixed
  point of a jointly smooth family, applied to the joint smoothness of the pullback with `(z, q)`
  as the parameter (`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`). When
  the form also vanishes near the nodes, the derivative vanishes near a flag point, so it is smooth
  jointly at every `z₀` (`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp`).
  At a fixed point, where the derivative is zero if the point is a flag point, it is smooth in `q`
  with no condition near the nodes
  (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv`), and the same holds for
  its complex-antilinear part in each direction of the marks
  (`CurveChart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv`;
  jointly, for a form that vanishes near the nodes,
  `CurveChart.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv_comp`),
  since the change of source coordinates commutes with taking that part.
* Transport and the group of the chart. Along an unfolding transported by an equality of base
  points the derivative is the one at the image of the point under `eqToHom`
  (`CurveChart.pullbackIsoDeriv_eqRec`). For `γ` in the group of the chart and
  `ε = c.fibreIso γ b`, the pullback of `γ • η` at `ε z` along the unfolding `w.smul γ` is that of
  `η` at `z` along `w` at the moved position of the marks, composed with the differential of
  `ε⁻¹` (`CurveChart.pullback_smul_iso_fibreIso`, from `CurveChart.pullback_trans_fibreIso`).
  For a smooth `η` the chain rule then gives the derivative of the first in terms of that of the
  second and the differential of `AuxiliaryIso.mapPosition` for `ε⁻¹`
  (`CurveChart.pullbackIsoDeriv_smul_unfolding_apply`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.1, 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n r : ℕ}

namespace CurveChart

variable (c : CurveChart g n r) (η : c.family.RelativeForms I M) {b : c.B} (w : c.Unfolding b)

/-! ### The derivative and its vanishing -/

/-- **The derivative of the pullback along an unfolding in the marks.** For a point `z` of the
normalization of the curve over `b` and `q : M`, the differential, at the present position of the
auxiliary marks, of the map that sends a position `y ∈ w.U` of the marks to the pullback of `η`
at `z` along `w.iso y`, for the constant map with value `q`. Its value on a vector `v` of the
space of tuples is a real linear map from the tangent space at `z` to `T_q M`. -/
def pullbackIsoDeriv (z : Σ i, (c.fibre b).X i) (q : M) : (Fin r → ℂ) →L[ℝ] ℂ →L[ℝ] F :=
  mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] F)
    (fun y : w.U ↦ LinearMap.toContinuousLinearMap
      (c.pullback η (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q))
    ⟨_, w.center_mem⟩

omit [IsManifold I ∞ M] in
theorem pullbackIsoDeriv_def (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv η w z q =
      mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ →L[ℝ] F)
        (fun y : w.U ↦ LinearMap.toContinuousLinearMap
          (c.pullback η (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q))
        ⟨_, w.center_mem⟩ :=
  (rfl)

variable {c η w}

omit [IsManifold I ∞ M] in
/-- The derivative of the pullback along an unfolding vanishes when the pullback vanishes for the
positions of the marks near their present position. -/
theorem pullbackIsoDeriv_eq_zero_of_eventually {z : Σ i, (c.fibre b).X i} {q : M}
    (h : ∀ᶠ y in 𝓝 (⟨_, w.center_mem⟩ : w.U),
      c.pullback η (w.iso y) (fun _ ↦ q) z = 0) :
    c.pullbackIsoDeriv η w z q = 0 := by
  have h' : (fun y : w.U ↦ (LinearMap.toContinuousLinearMap
      (c.pullback η (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q) : ℂ →L[ℝ] F))
        =ᶠ[𝓝 (⟨_, w.center_mem⟩ : w.U)] fun _ ↦ 0 := by
    filter_upwards [h] with y hy
    ext v
    exact LinearMap.congr_fun hy v
  rw [pullbackIsoDeriv_def, h'.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  -- `mfderiv_const` gives the zero map into the tangent space of `ℂ →L[ℝ] F` at `0`.
  rfl

variable (η w) in
omit [IsManifold I ∞ M] in
/-- The derivative of the pullback along an unfolding vanishes at the flag points, where the
pullback vanishes for every position of the marks. -/
theorem pullbackIsoDeriv_eq_zero_of_mem {z : Σ i, (c.fibre b).X i}
    (hz : z ∈ flagPointSet (c.fibre b).data) (q : M) : c.pullbackIsoDeriv η w z q = 0 :=
  pullbackIsoDeriv_eq_zero_of_eventually <| .of_forall fun y ↦
    c.pullback_eq_zero_of_mem η (w.iso y) _ ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)

variable (w) in
omit [IsManifold I ∞ M] in
/-- **The derivative of the pullback along an unfolding vanishes near a flag point** when the
form vanishes near the nodes: for every `z` near a flag point `z₀`, and every `q`, it is zero. -/
theorem eventually_pullbackIsoDeriv_eq_zero_of_mem
    (hη : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∈ flagPointSet (c.fibre b).data) :
    ∀ᶠ z in 𝓝 z₀, ∀ q : M, c.pullbackIsoDeriv η w z q = 0 := by
  have h := eventually_pullback_iso_eq_zero_of_mem_flagPointSet (w := w) hη ⟨_, w.center_mem⟩ hz₀
  rw [nhds_prod_eq] at h
  obtain ⟨P, hc, Q, hV, hcV⟩ := Filter.eventually_prod_iff.mp h
  filter_upwards [hV] with z hz q
  exact pullbackIsoDeriv_eq_zero_of_eventually (hc.mono fun y hy ↦ hcV hy hz _)

omit [IsManifold I ∞ M] in
/-- **The derivative of the pullback along an unfolding vanishes where the form vanishes near the
point.** If `η` vanishes at every point of the smooth locus whose image in the total space is near
the image of `z`, then the derivative at `z` is zero, for every `q`. -/
theorem pullbackIsoDeriv_eq_zero {z : Σ i, (c.fibre b).X i}
    (h : ∀ᶠ x in 𝓝 (c.fibreHomeomorph b (Quotient.mk _ z) : c.X), ∀ p : c.Y × M,
      c.family.incl p.1 = x → η p = 0)
    (q : M) : c.pullbackIsoDeriv η w z q = 0 := by
  refine pullbackIsoDeriv_eq_zero_of_eventually ?_
  rw [← w.fibreMap_center z] at h
  exact ((Continuous.prodMk_left z).continuousAt.eventually
    (eventually_pullback_iso_eq_zero_of_eventually h)).mono fun _ hy ↦ hy q

omit [IsManifold I ∞ M] in
/-- **The derivative of the pullback along an unfolding vanishes near a set where the form
vanishes nearby**: if `η` vanishes near a set `S` of the total space of the chart, then on a
neighbourhood of `S` the derivative vanishes at every point `z` of the normalization of the curve
over `b` whose image lies there, for every `q`. For a perturbation form, `S` is the set of nodes
and marks (`CurveChart.perturbationForms_le_relativeFormsVanishingNear`). -/
theorem eventually_pullbackIsoDeriv_eq_zero {S : Set c.X}
    (hη : η ∈ c.family.relativeFormsVanishingNear I M S) :
    ∀ᶠ x in 𝓝ˢ S, ∀ z : Σ i, (c.fibre b).X i,
      (c.fibreHomeomorph b (Quotient.mk _ z) : c.X) = x →
        ∀ q, c.pullbackIsoDeriv η w z q = 0 := by
  filter_upwards [(NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp hη).eventually_nhdsSet]
    with x hx z hz
  exact pullbackIsoDeriv_eq_zero (hz ▸ hx)

/-! ### Linearity on the smooth relative forms -/

/-- **The derivative in the marks is a derivative.** For a smooth relative form `η`, the map that
sends a position `y ∈ w.U` of the marks to the pullback of `η` at `z` along `w.iso y`, for the
constant map with value `q`, has the derivative `c.pullbackIsoDeriv η w z q` at the present
position of the marks. The map is smooth (`CurveChart.contMDiff_pullback_iso`). -/
theorem hasMFDerivAt_pullback_iso (hη : η ∈ c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (q : M) :
    HasMFDerivAt (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] F)
      (fun y : w.U ↦ LinearMap.toContinuousLinearMap
        (c.pullback η (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q))
      ⟨_, w.center_mem⟩ (c.pullbackIsoDeriv η w z q) :=
  ((c.contMDiff_pullback_iso hη w z q).mdifferentiableAt (by simp)).hasMFDerivAt

variable (c I w) in
/-- The derivative in the marks of the pullback along an unfolding, at `z` and for the constant
map with value `q`, as a real linear map on the smooth relative forms:
`η ↦ c.pullbackIsoDeriv η w z q`. -/
def pullbackIsoDerivₗ (z : Σ i, (c.fibre b).X i) (q : M) :
    c.family.smoothRelativeForms I M →ₗ[ℝ] (Fin r → ℂ) →L[ℝ] ℂ →L[ℝ] F where
  toFun η := c.pullbackIsoDeriv η.val w z q
  map_add' η η' := by
    refine ((hasMFDerivAt_pullback_iso η.property z q).add
      (hasMFDerivAt_pullback_iso η'.property z q)
        |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    rw [Submodule.coe_add]
    exact LinearMap.congr_fun (c.pullback_add _ _ (w.iso y) (fun _ ↦ q) z) v
  map_smul' t η := by
    refine (((hasMFDerivAt_pullback_iso η.property z q).const_smul t).congr_of_eventuallyEq
        (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    rw [Submodule.coe_smul]
    exact LinearMap.congr_fun (c.pullback_smul t _ (w.iso y) (fun _ ↦ q) z) v

/-- The bundled derivative at a smooth relative form `η` is the derivative of the pullback of
`η`. -/
@[simp]
theorem pullbackIsoDerivₗ_apply (η : c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDerivₗ I w z q η = c.pullbackIsoDeriv η.val w z q :=
  (rfl)

variable (c w) in
/-- The derivative of the pullback of the zero form along an unfolding is zero. -/
@[simp]
theorem pullbackIsoDeriv_zero (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv (0 : c.family.RelativeForms I M) w z q = 0 :=
  map_zero (c.pullbackIsoDerivₗ I w z q)

/-- The derivative of the pullback along an unfolding is additive on the smooth relative
forms. -/
theorem pullbackIsoDeriv_add (hη : η ∈ c.family.smoothRelativeForms I M)
    {η' : c.family.RelativeForms I M} (hη' : η' ∈ c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv (η + η') w z q = c.pullbackIsoDeriv η w z q + c.pullbackIsoDeriv η' w z q :=
  map_add (c.pullbackIsoDerivₗ I w z q) ⟨η, hη⟩ ⟨η', hη'⟩

/-- The derivative of the pullback along an unfolding of a finite sum of smooth relative forms is
the sum of the derivatives. -/
theorem pullbackIsoDeriv_sum {κ : Type*} (s : Finset κ) {η : κ → c.family.RelativeForms I M}
    (hη : ∀ k ∈ s, η k ∈ c.family.smoothRelativeForms I M) (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv (∑ k ∈ s, η k) w z q = ∑ k ∈ s, c.pullbackIsoDeriv (η k) w z q := by
  have h := map_sum (c.pullbackIsoDerivₗ I w z q)
    (fun k : s ↦ (⟨η k, hη k k.property⟩ : c.family.smoothRelativeForms I M)) Finset.univ
  simp only [pullbackIsoDerivₗ_apply, Submodule.coe_sum] at h
  rw [← Finset.sum_coe_sort s, h, ← Finset.sum_coe_sort s]

/-- The derivative of the pullback along an unfolding is homogeneous on the smooth relative
forms. -/
theorem pullbackIsoDeriv_smul (t : ℝ) (hη : η ∈ c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv (t • η) w z q = t • c.pullbackIsoDeriv η w z q :=
  map_smul (c.pullbackIsoDerivₗ I w z q) t ⟨η, hη⟩

/-! ### Smoothness in the point and the target point -/

variable (c w) in
/-- **Off the flag points, the derivative of the pullback along an unfolding is smooth in the
point and the target point.** Let `η` be a smooth relative form, and let `z₀` be a point of the
normalization of the curve over `b` that is not a flag point. For a point `q₀` of `M`, the
derivative in the marks of the pullback of `η` at `z` along `w.iso y`, for the constant map with
value `q`, read on the source in the trivialization of the tangent bundle of the normalization at
`z₀` and on the target in the trivialization of the tangent bundle of `M` at `q₀`, is smooth in
`(z, q)` at `(z₀, q₁)` for every `q₁` in the chart source at `q₀`.

This follows from the joint smoothness in the marks, the point and the target point,
`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`, by Tau Ceti's
`TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry` with `(z, q)` as the parameter. -/
theorem contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem
    (hη : η ∈ c.family.smoothRelativeForms I M)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∉ flagPointSet (c.fibre b).data) {q₀ q₁ : M}
    (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, (Fin r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun p : (Σ i, (c.fibre b).X i) × M ↦
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
            ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.1) ∘L
          ContinuousLinearMap.compL ℝ ℂ F F
            ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2)) ∘L
          c.pullbackIsoDeriv η w p.1 p.2)
      (z₀, q₁) := by
  set y₀ : w.U := ⟨_, w.center_mem⟩
  set T := trivializationAt F (TangentSpace I) q₀
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- The pullback along `w.iso y`, read through `Tz` and `T`, as a function of `(z, q)` and `y`.
  set G : (Σ i, (c.fibre b).X i) × M → w.U → ℂ →L[ℝ] F := fun p y ↦
    T.continuousLinearMapAt ℝ p.2 ∘L
      LinearMap.toContinuousLinearMap
        (c.pullback η (w.iso y) (fun _ ↦ p.2) p.1 : ℂ →ₗ[ℝ] TangentSpace I p.2) ∘L
      Tz.symmL ℝ p.1
  have hG : ContMDiffAt ((𝓘(ℝ, ℂ).prod I).prod (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞ (Function.uncurry G) ((z₀, q₁), y₀) :=
    (c.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp hη w hz₀ y₀ hq₁).comp
      ((z₀, q₁), y₀) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine (TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry hG
    (by simp)).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  -- `G p` is the pullback followed by a fixed continuous linear map of `ℂ →L[ℝ] F`.
  -- The `mfderiv` in `pullbackIsoDeriv` unfolds here to `mvfderiv`, its value in `ℂ →L[ℝ] F`.
  exact (((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (Tz.symmL ℝ p.1) ∘L
    ContinuousLinearMap.compL ℝ ℂ F F (T.continuousLinearMapAt ℝ p.2)).mvfderiv_comp
      ((c.contMDiff_pullback_iso hη w p.1 p.2).mdifferentiableAt (by simp))).symm

variable (c w) in
/-- **The derivative of the pullback along an unfolding is smooth in the point and the target
point.** Let `η` be a smooth relative form that vanishes near the nodes. For points `z₀` of the
normalization of the curve over `b` and `q₀` of `M`, the derivative in the marks of the pullback
of `η` at `z` along `w.iso y`, for the constant map with value `q`, read on the source in the
trivialization of the tangent bundle of the normalization at `z₀` and on the target in the
trivialization of the tangent bundle of `M` at `q₀`, is smooth in `(z, q)` at `(z₀, q₁)` for every
`q₁` in the chart source at `q₀`.

Off the flag points this is
`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem`; near a flag
point the derivative vanishes (`CurveChart.eventually_pullbackIsoDeriv_eq_zero_of_mem`).
-/
theorem contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp
    (hη : η ∈ c.family.smoothRelativeForms I M)
    (hη' : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes)
    (z₀ : Σ i, (c.fibre b).X i) {q₀ q₁ : M} (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, (Fin r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun p : (Σ i, (c.fibre b).X i) × M ↦
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
            ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.1) ∘L
          ContinuousLinearMap.compL ℝ ℂ F F
            ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2)) ∘L
          c.pullbackIsoDeriv η w p.1 p.2)
      (z₀, q₁) := by
  by_cases hz₀ : z₀ ∈ flagPointSet (c.fibre b).data
  · refine contMDiffAt_const (c := 0).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (eventually_pullbackIsoDeriv_eq_zero_of_mem w hη' hz₀)] with p hp
    rw [hp, ContinuousLinearMap.comp_zero]
  exact c.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem w hη hz₀ hq₁

variable (c w) in
/-- **The derivative of the pullback along an unfolding is smooth in the target point.** Let `η`
be a smooth relative form. For a point `z` of the normalization of the curve over `b`, the
derivative in the marks of the pullback of `η` at `z` along `w.iso y`, for the constant map with
value `q`, read in the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `q` on the
chart source at `q₀`.

At a flag point the derivative is zero for every `q`
(`CurveChart.pullbackIsoDeriv_eq_zero_of_mem`). Elsewhere this is
`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem` at the point
`z`, where the source change is the identity (`TauCeti.Manifold.symmL_trivializationAt_self`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv
    (hη : η ∈ c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (q₀ : M) :
    ContMDiffOn I 𝓘(ℝ, (Fin r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun q ↦ ContinuousLinearMap.compL ℝ ℂ F F
        ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q) ∘L
          c.pullbackIsoDeriv η w z q)
      (chartAt H q₀).source := by
  by_cases hz : z ∈ flagPointSet (c.fibre b).data
  · refine contMDiffOn_const (c := 0).congr fun q _ ↦ ?_
    rw [pullbackIsoDeriv_eq_zero_of_mem η w hz, ContinuousLinearMap.comp_zero]
  intro q₁ hq₁
  -- The statement off the flag points at `z`, along `q ↦ (z, q)`; its source change at `z` is
  -- the identity.
  refine (((c.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp_of_notMem w hη hz
      hq₁).comp q₁
      (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
      (.of_forall fun q ↦ ?_)).contMDiffWithinAt
  ext v u
  exact congrArg _ (Manifold.symmL_trivializationAt_self (I := 𝓘(ℝ, ℂ)) z u).symm

variable (c w) in
/-- **The antilinear part of the derivative of the pullback along an unfolding is smooth in the
target point.** Let `η` be a smooth relative form. For a point `z` of the normalization of the
curve over `b` and a direction `v` of the space of tuples, the complex-antilinear part, for the
complex structure of the component of `z` and for `J` at `q`, of the derivative in the marks at
`v` of the pullback of `η` at `z`, for the constant map with value `q`, read in the
trivialization of the tangent bundle of `M` at `q₀`, is smooth in `q` on the chart source at
`q₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv
    (J : SmoothAlmostComplexStructure I M) (hη : η ∈ c.family.smoothRelativeForms I M)
    (z : Σ i, (c.fibre b).X i) (v : Fin r → ℂ) (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun q ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            ((c.fibre b).X z.1)).almostComplexStructureAt z.2).toLinearMap
          (J.almostComplexStructureAt q).toLinearMap
          ((c.pullbackIsoDeriv η w z q v : ℂ →ₗ[ℝ] F) : ℂ →ₗ[ℝ] TangentSpace I q)))
      (chartAt H q₀).source :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart _ _
    (fun _ hq ↦ by simpa using hq)
    ((c.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv w hη z q₀).clm_apply
      contMDiffOn_const)

variable (c w) in
/-- **The antilinear part of the derivative of the pullback along an unfolding is smooth in the
point and the target point.** Let `η` be a smooth relative form that vanishes near the nodes. For
points `z₀` of the normalization of the curve over `b` and `q₀` of `M`, and a direction `v` of the
space of tuples, the complex-antilinear part, for the complex structure of the component of `z`
and for `J` at `q`, of the derivative in the marks at `v` of the pullback of `η` at `z` along
`w.iso y`, for the constant map with value `q`, read on the source in the trivialization of the
tangent bundle of the normalization at `z₀` and on the target in the trivialization of the
tangent bundle of `M` at `q₀`, is smooth in `(z, q)` at `(z₀, q₁)` for every `q₁` in the chart
source at `q₀`.

This follows from `CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp` by
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`, as
`CurveChart.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso_comp` does:
the change of source coordinates near `z₀` is complex linear, so it commutes with taking the
antilinear part. -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv_comp
    (J : SmoothAlmostComplexStructure I M) (hη : η ∈ c.family.smoothRelativeForms I M)
    (hη' : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes)
    (z₀ : Σ i, (c.fibre b).X i) (v : Fin r → ℂ) {q₀ q₁ : M} (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := ℂ →L[ℝ] F) (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : (Σ i, (c.fibre b).X i) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
          LinearMap.toContinuousLinearMap (complexAntilinearPart
            ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
              ((c.fibre b).X p.1.1)).almostComplexStructureAt p.1.2).toLinearMap
            (J.almostComplexStructureAt p.2).toLinearMap
            ((c.pullbackIsoDeriv η w p.1 p.2 v : ℂ →ₗ[ℝ] F) : ℂ →ₗ[ℝ] TangentSpace I p.2)) ∘L
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.1)
      (z₀, q₁) := by
  simp_rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_ofComplexManifold_sigma]
  exact J.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    (continuousAt_fst (p := (z₀, q₁))) contMDiffAt_snd hq₁
    ((c.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp w hη hη' z₀ hq₁).clm_apply
      (contMDiffAt_const (c := v)))

/-! ### Transport of the unfolding and the action of the group of the chart -/

variable (η) in
omit [IsManifold I ∞ M] in
/-- **The derivative in the marks along a transported unfolding.** For an equality `h : b = b'`
of base points of `c` and an unfolding `w` at `b'`, the derivative in the marks of the pullback
of `η` for the unfolding `h.symm ▸ w` at `b`, at a point `z` of the curve over `b`, is the one for
`w` at the image of `z` under the arrow `eqToHom` from the curve over `b` to the curve over
`b'`. After `subst h`, both the transport and `eqToHom` are identities. -/
theorem pullbackIsoDeriv_eqRec {b b' : c.B} (h : b = b') (w : c.Unfolding b')
    (z : Σ i, (c.fibre b).X i) (q : M) :
    c.pullbackIsoDeriv η (h.symm ▸ w) z q =
      c.pullbackIsoDeriv η w
        (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ (c.fibre b).marking (c.fibre b').marking)
          (eqToHom (congrArg c.fibre h)) z) q := by
  subst h
  rw [eqToHom_refl, AuxiliaryMarkedCurve.id_def, AuxiliaryIso.refl_apply]

variable (η w) in
omit [IsManifold I ∞ M] in
/-- **The pullback along an unfolding moved by the group of the chart.** Let
`ε = c.fibreIso γ b`. At a position `y` of the marks over `γ • b`, the pullback of `γ • η` at
`ε z` along the arrow of `w.smul γ` at `y`, for the constant map with value `q`, is the pullback
of `η` at `z` along the arrow of `w` at the position that `ε⁻¹` carries `y` to, composed with the
real differential of `ε⁻¹` at `ε z`. The arrow of `w.smul γ` is `ε⁻¹`, then `w.iso x`, then
`c.fibreIso γ`, so this is the pullback along a composite (`CurveChart.pullback_trans_apply`) and
the invariance of the pullback under the action (`CurveChart.pullback_trans_fibreIso`). -/
theorem pullback_smul_iso_fibreIso (γ : c.Γ) (y : (w.smul γ).U) (z : Σ i, (c.fibre b).X i)
    (q : M) :
    (c.pullback (γ • η) ((w.smul γ).iso y) (fun _ ↦ q) ((c.fibreIso γ b).toIso z) :
        ℂ →ₗ[ℝ] TangentSpace I q) =
      (c.pullback η (w.iso ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩) (fun _ ↦ q) z :
        ℂ →ₗ[ℝ] TangentSpace I q) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv (c.fibreIso γ b)).toIso
          ((c.fibreIso γ b).toIso z) : ℂ →L[ℝ] ℂ).toLinearMap := by
  set ε := c.fibreIso γ b
  set x : w.U := ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩
  have hz : (Groupoid.inv ε).toIso (ε.toIso z) = z := by
    rw [AuxiliaryMarkedCurve.toIso_groupoid_inv, Iso.symm_apply_apply]
  -- The point of the fibre over `b` is fixed by the dependent types: generalize it.
  have key : ∀ z₁, z₁ = z → ∀ v₁ : ℂ,
      c.pullback η (w.iso x) (fun _ ↦ q) z₁ v₁ = c.pullback η (w.iso x) (fun _ ↦ q) z v₁ := by
    rintro _ rfl _
    rfl
  set A := (Groupoid.inv ε).withAuxiliary y.val ((w.smul γ).subset_auxiliaryPositions y.property)
  have hA : ⇑A = ⇑(Groupoid.inv ε).toIso := by
    rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq, AuxiliaryIso.coe_toIso]
  ext v
  have h := c.pullback_trans_apply (γ • η) A ((w.iso x).trans (c.fibreIso γ (w.base x)))
    (fun _ ↦ q) (ε.toIso z) v
  have h2 := c.pullback_trans_fibreIso γ η (w.iso x) (fun _ ↦ q) (A (ε.toIso z))
  rw [CurveChart.Unfolding.smul_iso, AuxiliaryMarkedCurve.comp_def]
  refine h.trans ((LinearMap.congr_fun h2 _).trans ((key _ (hA ▸ hz) _).trans ?_))
  have hD : ∀ v₁ : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A (ε.toIso z) v₁ : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv ε).toIso (ε.toIso z) v₁ := fun v₁ ↦ by rw [hA]
  exact (congrArg _ (hD v)).trans (LinearMap.comp_apply _ _ _).symm

variable (w) in
/-- **The derivative of the pullback along an unfolding moved by the group of the chart.** Let
`ε = c.fibreIso γ b` and let `η` be smooth. The derivative in the marks of the pullback of
`γ • η` at `ε z` along `w.smul γ`, for the constant map with value `q`, on a tuple `v` of tangent
vectors at the present position of the marks over `γ • b`, is the derivative of the pullback of
`η` at `z` along `w`, on the image of `v` under the differential of `AuxiliaryIso.mapPosition`
for `ε⁻¹` at that position, composed with the real differential of `ε⁻¹` at `ε z`. The
differential of `mapPosition` moves each entry of `v` by the differential of `ε⁻¹` and permutes
the entries (`AuxiliaryIso.mfderiv_mapPosition_apply`). -/
theorem pullbackIsoDeriv_smul_unfolding_apply (hη : η ∈ c.family.smoothRelativeForms I M)
    (γ : c.Γ) (z : Σ i, (c.fibre b).X i) (q : M) (v : Fin r → ℂ) :
    c.pullbackIsoDeriv (γ • η) (w.smul γ) ((c.fibreIso γ b).toIso z) q v =
      (c.pullbackIsoDeriv η w z q
        (mfderiv (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
          (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
          (Groupoid.inv (c.fibreIso γ b)).mapPosition
          ((c.fibre (γ • b)).marking.point ∘ Sum.inr) v)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv (c.fibreIso γ b)).toIso
          ((c.fibreIso γ b).toIso z) : ℂ →L[ℝ] ℂ) := by
  set ε := c.fibreIso γ b
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv ε).toIso (ε.toIso z)
  -- The positions over `b` that `ε⁻¹` carries the positions of `(w.smul γ).U` to.
  let m : (w.smul γ).U → w.U :=
    fun y ↦ ⟨(Groupoid.inv ε).mapPosition y, (w.mem_smul_U_iff γ).mp y.property⟩
  have hm : ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) ∞ m :=
    ContMDiff.restrictPreimage (Groupoid.inv ε).contMDiff_mapPosition w.U
  set G : w.U → ℂ →L[ℝ] F := fun x ↦ LinearMap.toContinuousLinearMap
    (c.pullback η (w.iso x) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q)
  have hfun : (fun y : (w.smul γ).U ↦ (LinearMap.toContinuousLinearMap
      (c.pullback (γ • η) ((w.smul γ).iso y) (fun _ ↦ q) (ε.toIso z) :
        ℂ →ₗ[ℝ] TangentSpace I q) : ℂ →L[ℝ] F)) = fun y ↦ (G (m y)).comp D :=
    funext fun y ↦ ContinuousLinearMap.ext fun v₁ ↦
      LinearMap.congr_fun (c.pullback_smul_iso_fibreIso η w γ y z q) v₁
  set y₀ : (w.smul γ).U := ⟨_, (w.smul γ).center_mem⟩
  have hc : m y₀ = ⟨_, w.center_mem⟩ :=
    Subtype.ext (AuxiliaryIso.mapPosition_point_comp_inr (Groupoid.inv ε))
  have hG : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] F) G
      (m y₀) (c.pullbackIsoDeriv η w z q) := by
    rw [hc]
    exact hasMFDerivAt_pullback_iso hη z q
  have hmd : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) m y₀
      (mfderiv (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) (Groupoid.inv ε).mapPosition
        ((c.fibre (γ • b)).marking.point ∘ Sum.inr)) :=
    ((hm.mdifferentiable (by simp) y₀).hasMFDerivAt).congr_mfderiv
      (TauCeti.Manifold.mfderiv_restrictPreimage (AuxiliaryIso.continuous_mapPosition _) w.U)
  have hP := ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip D).hasMFDerivAt (x := G (m y₀))
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] F)
      (fun y ↦ (G (m y)).comp D) y₀ _ := hP.comp y₀ (hG.comp y₀ hmd)
  rw [pullbackIsoDeriv_def, hfun, h.mfderiv]
  -- `rfl`: the two sides agree by `ContinuousLinearMap.comp_apply`, `flip_apply` and
  -- `compL_apply`, but the composites are typed through tangent spaces that are the model spaces
  -- only after unfolding `TangentSpace`, so `rw` with these lemmas fails on the motive.
  rfl

end CurveChart

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.Geometry.Manifold.Complex.PseudoholomorphicAtlas
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The complex manifold of an integrable almost complex structure

Integrability of a smooth almost complex structure `J` is local. Its restriction to an open set
`U` is integrable exactly when every point of `U` lies in the source of a smooth chart of `M`,
inside `U`, in which `J` is constant
(`TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_iff`). So integrability on the
sets of a family of open sets gives integrability on their union
(`TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_iSup`, and
`isIntegrable_restrictOpen_sup` for two sets).

Let `E` be a finite-dimensional complex normed space and `J` an integrable smooth almost complex
structure on a real manifold `M` modelled on `𝓘(ℝ, E)`. Around every point there is a chart
`ψ` of `M` in which `J` is a constant complex structure `J₀` of `E`, and a real-linear
automorphism `T` of `E` carries `J₀` to multiplication by `i`
(`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_comp_I_smul`), so that `T ∘ ψ` is a
chart of the smooth maximal atlas of `M` whose derivative carries `J` to multiplication by `i`
(`TauCeti.SmoothAlmostComplexStructure.IsIntegrable.exists_mem_maximalAtlas_isPseudoholomorphicAt`).
Such charts have holomorphic transitions, by Tau Ceti's
`Homeomorph.isManifold_of_isPseudoholomorphicAt`, so they are the atlas of a complex manifold
`J.IntegrableModel hJ`, a copy of `M`. The identity is a smooth diffeomorphism of real manifolds
between it and `M`, which carries the complex structure of `J.IntegrableModel hJ` to `J`, and
`J` back to it.

The construction of `IntegrableModel` and the proofs of its smoothness and of
`isPseudoholomorphic_homeomorph` and `isPseudoholomorphic_homeomorph_symm` adapt those of Tau
Ceti's `TauCeti.IsothermalSurface`, its `instIsManifold`, `contMDiff_homeomorph`,
`contMDiff_homeomorph_symm`, `isPseudoholomorphic_homeomorph` and
`isPseudoholomorphic_homeomorph_symm`, in `TauCeti/Geometry/Manifold/Complex/Isothermal.lean`, from
isothermal charts of a surface to the charts of an integrable structure in any dimension. The
restriction of a chart of `M` to an open set, in
`isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph`, follows the library's
`TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_source`, for charts whose source
need not be the open set.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_iff`: integrability on an open
  set, through charts of `M`.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_sup`: integrability on two open
  sets gives integrability on their union.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel`: the complex manifold of an integrable
  structure, with `ChartedSpace E` and `IsManifold 𝓘(ℂ, E) ω`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.diffeomorph`: the identity, a smooth
  diffeomorphism of real manifolds to `M`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.isPseudoholomorphic_homeomorph` and
  `isPseudoholomorphic_homeomorph_symm`: the identity carries multiplication by `i` to `J`, and
  its inverse carries `J` to multiplication by `i`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 4.2.
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti.SmoothAlmostComplexStructure

/-! ### Integrability on open sets -/

section Opens

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- The restriction of `J` to an open set `U` is integrable when every point of `U` lies in the
source of a partial diffeomorphism `φ` from `M` onto an open subset of a normed space `G` whose
derivative carries `J` to a fixed linear complex structure of `G` at every point of its source.
Here `G` need not be the model of `M`, and the source of `φ` need not lie in `U`. -/
theorem isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Opens M}
    (h : ∀ x ∈ U, ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (J₀ : AlmostComplexStructure G),
      x ∈ φ.source ∧ ∀ y ∈ φ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, G) φ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) φ y v)) :
    (J.restrictOpen U).IsIntegrable := by
  refine (J.restrictOpen U).isIntegrable_of_forall_exists_partialDiffeomorph (G := G) fun x ↦ ?_
  obtain ⟨φ, J₀, hx, hφ⟩ := h x x.property
  -- The restriction of `φ` to `U` is a chart of `U` into `G` in which `J` is `J₀`.
  let ψ := φ.subtypeRestr U ⟨x⟩
  have hψ : (ψ : U → G) = φ ∘ Subtype.val := funext (φ.subtypeRestr_apply U ⟨x⟩)
  have hd (y : U) (v : TangentSpace I y) : mfderiv I 𝓘(ℝ, G) ψ y v =
      mfderiv I 𝓘(ℝ, G) φ y (Manifold.tangentSpaceOpenEquiv (I := I) y v) := by
    rw [hψ, Manifold.tangentSpaceOpenEquiv_apply]
    exact Manifold.mfderiv_comp_subtype_val_apply (J := I) (I := 𝓘(ℝ, G)) (U := U)
      (f := (φ : M → G)) (x := y) v
  refine ⟨ψ, J₀, by simpa [ψ, PartialDiffeomorph.subtypeRestr_source] using hx,
    fun y hy v ↦ ?_⟩
  rw [PartialDiffeomorph.subtypeRestr_source] at hy
  rw [hd, hd, restrictOpen_apply, ContinuousLinearEquiv.apply_symm_apply, hφ y hy]

variable {J} in
/-- If the restriction of `J` to an open set `U` is integrable, then every point of `U` lies in
the source of a smooth chart `ψ : M → E` whose source lies in `U` and whose derivative carries
`J` to a fixed linear complex structure of `E` at every point of its source. -/
theorem IsIntegrable.exists_partialDiffeomorph_of_restrictOpen {U : Opens M}
    (hU : (J.restrictOpen U).IsIntegrable) {x : M} (hx : x ∈ U) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
      x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, E) ψ y v) := by
  obtain ⟨Φ, J₀, hxΦ, hΦ⟩ := (J.restrictOpen U).isIntegrable_iff_mfderiv.1 hU ⟨x, hx⟩
  obtain ⟨ψ, hxψ, hψU, -, hψt, hψs⟩ := Φ.exists_ambient_of_opens hxΦ
  refine ⟨ψ, J₀, hxψ, hψU, fun y hy v ↦ ?_⟩
  -- On the preimage of the source of `ψ` in `U`, `ψ` read on `U` is `Φ`.
  have hΦψ (z : U) (hz : (z : M) ∈ ψ.source) : z ∈ Φ.source ∧ Φ z = ψ z := by
    have hzt := ψ.map_source hz
    have hz' : (Φ.symm (ψ z) : M) = z := (hψs _ hzt).symm.trans (ψ.left_inv hz)
    have hz'' : Φ.symm (ψ z) = z := Subtype.ext hz'
    refine ⟨hz'' ▸ Φ.map_target (hψt hzt), ?_⟩
    calc Φ z = Φ (Φ.symm (ψ z)) := by rw [hz'']
      _ = ψ z := Φ.right_inv (hψt hzt)
  set z : U := ⟨y, hψU hy⟩
  have hd (w : TangentSpace I y) : mfderiv I 𝓘(ℝ, E) ψ y w = mfderiv I 𝓘(ℝ, E) Φ z w := by
    have hev : mfderiv I 𝓘(ℝ, E) (Φ : U → E) z =
        mfderiv I 𝓘(ℝ, E) ((ψ : M → E) ∘ Subtype.val) z :=
      Filter.EventuallyEq.mfderiv_eq <| Filter.eventually_of_mem
        ((ψ.open_source.preimage continuous_subtypeVal).mem_nhds hy) fun z hz ↦ (hΦψ z hz).2
    rw [hev]
    exact (Manifold.mfderiv_comp_subtype_val_apply (J := I) (I := 𝓘(ℝ, E)) (U := U)
      (f := (ψ : M → E)) (x := z) w).symm
  have hJz : J.restrictOpen U z v = J y v := by
    refine (J.restrictOpen_apply U z v).trans ?_
    rw [Manifold.tangentSpaceOpenEquiv_symm_apply]
    exact congrArg (J y) (Manifold.tangentSpaceOpenEquiv_apply (I := I) z v)
  rw [hd, hd, ← hJz]
  exact hΦ z (hΦψ z hy).1 v

/-- **Integrability on an open set, through charts of `M`.** The restriction of `J` to an open
set `U` is integrable exactly when every point of `U` lies in the source of a smooth chart
`ψ : M → E`, with source inside `U`, whose derivative carries `J` to a fixed linear complex
structure of `E` at every point of its source. -/
theorem isIntegrable_restrictOpen_iff {U : Opens M} :
    (J.restrictOpen U).IsIntegrable ↔
      ∀ x ∈ U, ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
        x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
          mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, E) ψ y v) :=
  ⟨fun hU _ hx ↦ hU.exists_partialDiffeomorph_of_restrictOpen hx, fun h ↦
    J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun x hx ↦
      let ⟨ψ, J₀, hxψ, _, hψ⟩ := h x hx
      ⟨ψ, J₀, hxψ, hψ⟩⟩

/-- **Integrability on a union of open sets.** If the restriction of `J` to each of a family of
open sets is integrable, then so is its restriction to their union. -/
theorem isIntegrable_restrictOpen_iSup {ι : Sort*} {U : ι → Opens M}
    (hU : ∀ i, (J.restrictOpen (U i)).IsIntegrable) :
    (J.restrictOpen (⨆ i, U i)).IsIntegrable := by
  refine J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  obtain ⟨ψ, J₀, hxψ, -, hψ⟩ := (hU i).exists_partialDiffeomorph_of_restrictOpen hi
  exact ⟨ψ, J₀, hxψ, hψ⟩

/-- **Integrability on a union of two open sets.** If the restrictions of `J` to two open sets
are integrable, then so is its restriction to their union. -/
theorem isIntegrable_restrictOpen_sup {U V : Opens M} (hU : (J.restrictOpen U).IsIntegrable)
    (hV : (J.restrictOpen V).IsIntegrable) : (J.restrictOpen (U ⊔ V)).IsIntegrable := by
  rw [sup_eq_iSup]
  exact J.isIntegrable_restrictOpen_iSup fun b ↦ by cases b <;> assumption

end Opens

/-! ### Holomorphic charts of an integrable structure -/

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}

variable [FiniteDimensional ℂ E] in
/-- **Holomorphic charts of an integrable structure.** If `J` is integrable, every point `x` of `M`
lies in the source of a chart `e` of the smooth maximal atlas whose derivative carries `J` to
multiplication by `i` at every point of its source. -/
theorem IsIntegrable.exists_mem_maximalAtlas_isPseudoholomorphicAt (hJ : J.IsIntegrable)
    (x : M) :
    ∃ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ x ∈ e.source ∧
      ∀ y ∈ e.source, IsPseudoholomorphicAt J (ofComplexManifold E E) e y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨ψ, J₀, hx, hψ⟩ := J.isIntegrable_iff_mfderiv.1 hJ x
  -- A real-linear automorphism `T` of `E` carries `J₀` to multiplication by `i`.
  let A : E →L[ℝ] E := LinearMap.toContinuousLinearMap J₀.toLinearMap
  obtain ⟨Φ₁, hΦ₁⟩ := A.exists_continuousLinearEquiv_comp_eq_comp_I_smul
    (ContinuousLinearMap.ext fun v ↦ by simp [A])
  let T : E ≃L[ℝ] E := Φ₁.symm
  have hT (w : E) : T (J₀ w) = Complex.I • T w := Φ₁.symm_apply_eq_I_smul_symm_of_comp_eq hΦ₁ w
  let φ := ψ.trans T.toDiffeomorph.toPartialDiffeomorph
  have hφ := J.mfderiv_trans_apply_eq_of_fderiv_apply_eq (J₁ := (Complex.I • ·)) hψ
    (Θ := T.toDiffeomorph.toPartialDiffeomorph) fun _ _ w ↦ by
      simpa [ContinuousLinearEquiv.fderiv] using hT w
  refine ⟨φ.toOpenPartialHomeomorph, ?_, by simpa [φ] using hx, fun y hy ↦ ?_⟩
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨φ.contMDiffOn_toFun, φ.contMDiffOn_invFun⟩
  · rw [PartialDiffeomorph.toOpenPartialHomeomorph_source] at hy
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
    refine isPseudoholomorphicAt_of_hasMFDerivAt (φ.mdifferentiableAt hn hy).hasMFDerivAt
      fun w ↦ ?_
    rw [hφ y hy w]
    exact (ofComplexManifold_apply (E := E) (M := E) _ _).symm

variable (J) in
/-- The manifold `M` with the complex charts of an integrable smooth almost complex structure
`J`: the charts of the smooth maximal atlas of `M` whose derivatives carry `J` to multiplication
by `i`. It is a copy of `M` through `IntegrableModel.homeomorph`, and a complex manifold
modelled on `𝓘(ℂ, E)`. -/
structure IntegrableModel (hJ : J.IsIntegrable) where
  /-- The point of `J.IntegrableModel hJ` corresponding to a point of `M`. -/
  ofModel ::
  /-- The point of `M` corresponding to a point of `J.IntegrableModel hJ`. -/
  toModel : M

namespace IntegrableModel

variable (hJ : J.IsIntegrable)

instance instTopologicalSpace : TopologicalSpace (J.IntegrableModel hJ) :=
  TopologicalSpace.induced toModel ‹_›

/-- The complex manifold of `J` is homeomorphic to `M`, through the identity. -/
def homeomorph : J.IntegrableModel hJ ≃ₜ M where
  toFun := toModel
  invFun := ofModel
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem homeomorph_apply (p : J.IntegrableModel hJ) : homeomorph hJ p = p.toModel :=
  (rfl)

@[simp]
theorem homeomorph_symm_apply (x : M) : (homeomorph hJ).symm x = ofModel x :=
  (rfl)

variable [FiniteDimensional ℂ E]

/-- The complex manifold of `J` is charted by the charts of the smooth maximal atlas of `M`
whose derivatives carry `J` to multiplication by `i`, read through `homeomorph`. -/
instance instChartedSpace : ChartedSpace E (J.IntegrableModel hJ) where
  atlas := (homeomorph hJ).transOpenPartialHomeomorph ''
    {e | e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      ∀ y ∈ e.source, IsPseudoholomorphicAt J (ofComplexManifold E E) e y}
  chartAt p := (homeomorph hJ).transOpenPartialHomeomorph
    (hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel).choose
  mem_chart_source p := by
    simpa using (hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel).choose_spec.2.1
  chart_mem_atlas p :=
    ⟨_, ⟨(hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel).choose_spec.1,
      (hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel).choose_spec.2.2⟩, rfl⟩

variable {hJ} in
/-- The charts of the complex manifold of `J` are exactly the charts of the smooth maximal atlas
of `M` whose derivatives carry `J` to multiplication by `i`, read through `homeomorph`. -/
theorem mem_atlas_iff {c : OpenPartialHomeomorph (J.IntegrableModel hJ) E} :
    c ∈ atlas E (J.IntegrableModel hJ) ↔
      ∃ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
        (∀ y ∈ e.source, IsPseudoholomorphicAt J (ofComplexManifold E E) e y) ∧
          c = (homeomorph hJ).transOpenPartialHomeomorph e :=
  ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he.1, he.2, h.symm⟩, fun ⟨e, he, he', h⟩ ↦ ⟨e, ⟨he, he'⟩, h.symm⟩⟩

/-- **The complex manifold of an integrable structure.** The charts in which `J` is
multiplication by `i` form a complex analytic atlas. -/
instance instIsManifold : IsManifold 𝓘(ℂ, E) ω (J.IntegrableModel hJ) := by
  refine (homeomorph hJ).isManifold_of_isPseudoholomorphicAt (J := J) fun c hc ↦ ?_
  obtain ⟨e, he, heJ, rfl⟩ := mem_atlas_iff.1 hc
  exact ⟨e, rfl, (mdifferentiable_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) he)).2, heJ⟩

/-- The complex manifold of `J` is a smooth real manifold, with the same charts. -/
instance instIsManifoldReal : IsManifold 𝓘(ℝ, E) ∞ (J.IntegrableModel hJ) :=
  IsManifold.restrictScalars_of_ne_zero (m := ω) ∞ (by simp) inferInstance

/-- A chart of `M` in which `J` is multiplication by `i`, read through `homeomorph`, belongs to
the smooth maximal atlas of the complex manifold of `J`, as a real manifold. -/
theorem transOpenPartialHomeomorph_mem_maximalAtlas {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (heJ : ∀ y ∈ e.source, IsPseudoholomorphicAt J (ofComplexManifold E E) e y) :
    (homeomorph hJ).transOpenPartialHomeomorph e ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (J.IntegrableModel hJ) :=
  StructureGroupoid.subset_maximalAtlas _ (mem_atlas_iff.2 ⟨e, he, heJ, rfl⟩)

/-- The identity from the complex manifold of `J` to `M` is a smooth real map. -/
theorem contMDiff_homeomorph : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (homeomorph hJ) := by
  intro p
  obtain ⟨e, he, hx, heJ⟩ := hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel
  have hc := transOpenPartialHomeomorph_mem_maximalAtlas hJ he heJ
  -- Near `p`, the identity is the inverse of `e` after the chart of `p`.
  exact ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).comp p
    (contMDiffAt_of_mem_maximalAtlas hc (by simpa using hx)))
    |>.congr_of_eventuallyEq ((homeomorph hJ).eventuallyEq_symm_comp_transOpenPartialHomeomorph hx)

/-- The identity from `M` to the complex manifold of `J` is a smooth real map. -/
theorem contMDiff_homeomorph_symm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (homeomorph hJ).symm := by
  intro x
  obtain ⟨e, he, hx, heJ⟩ := hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt x
  have hc := transOpenPartialHomeomorph_mem_maximalAtlas hJ he heJ
  -- Near `x`, the identity is the inverse of the chart after `e`.
  exact ((contMDiffAt_symm_of_mem_maximalAtlas hc (by simpa using e.map_source hx)).comp x
    (contMDiffAt_of_mem_maximalAtlas he hx))
    |>.congr_of_eventuallyEq
      ((homeomorph hJ).symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp hx)

/-- The identity from the complex manifold of `J` to `M`, as a smooth diffeomorphism of real
manifolds. -/
def diffeomorph : J.IntegrableModel hJ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toEquiv := (homeomorph hJ).toEquiv
  contMDiff_toFun := contMDiff_homeomorph hJ
  contMDiff_invFun := contMDiff_homeomorph_symm hJ

@[simp]
theorem coe_diffeomorph : ⇑(diffeomorph hJ) = homeomorph hJ :=
  (rfl)

@[simp]
theorem coe_diffeomorph_symm : ⇑(diffeomorph hJ).symm = (homeomorph hJ).symm :=
  (rfl)

/-- **The complex manifold of `J` carries `J`.** The identity from the complex manifold of `J`
to `M` is pseudoholomorphic from its complex structure to `J`: its differential carries
multiplication by `i` to `J`. -/
theorem isPseudoholomorphic_homeomorph :
    IsPseudoholomorphic (ofComplexManifold E (J.IntegrableModel hJ)) J (homeomorph hJ) := by
  rw [isPseudoholomorphic_iff]
  intro p
  obtain ⟨e, he, hx, heJ⟩ := hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt p.toModel
  set c := (homeomorph hJ).transOpenPartialHomeomorph e
  have hc : c ∈ atlas E (J.IntegrableModel hJ) := mem_atlas_iff.2 ⟨e, he, heJ, rfl⟩
  have hcp : IsPseudoholomorphicAt (ofComplexManifold E (J.IntegrableModel hJ))
      (ofComplexManifold E E) c p :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_atlas hc (by simpa [c] using hx))
  have hcx : c p = e p.toModel := by simp [c]
  have he' := mdifferentiable_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
    (by simp) he)
  have hsymm : IsPseudoholomorphicAt (ofComplexManifold E E) J e.symm (c p) := by
    rw [hcx]
    exact he'.isPseudoholomorphicAt_symm (e.map_source hx) (by rw [e.left_inv hx]; exact heJ _ hx)
  exact (IsPseudoholomorphicAt.comp (u := c) (x := p) hsymm hcp).congr_of_eventuallyEq
    ((homeomorph hJ).eventuallyEq_symm_comp_transOpenPartialHomeomorph hx)

/-- **`J` is the complex structure of its complex manifold.** The identity from `M` to the
complex manifold of `J` is pseudoholomorphic from `J` to its complex structure: its differential
carries `J` to multiplication by `i`. -/
theorem isPseudoholomorphic_homeomorph_symm :
    IsPseudoholomorphic J (ofComplexManifold E (J.IntegrableModel hJ)) (homeomorph hJ).symm := by
  rw [isPseudoholomorphic_iff]
  intro x
  obtain ⟨e, he, hx, heJ⟩ := hJ.exists_mem_maximalAtlas_isPseudoholomorphicAt x
  set c := (homeomorph hJ).transOpenPartialHomeomorph e
  have hc : c ∈ atlas E (J.IntegrableModel hJ) := mem_atlas_iff.2 ⟨e, he, heJ, rfl⟩
  have hcz : IsPseudoholomorphicAt (ofComplexManifold E E)
      (ofComplexManifold E (J.IntegrableModel hJ)) c.symm (e x) :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 (mdifferentiableAt_atlas_symm hc
      (by simpa [c] using e.map_source hx))
  exact (IsPseudoholomorphicAt.comp (v := c.symm) hcz (heJ x hx))
    |>.congr_of_eventuallyEq
      ((homeomorph hJ).symm_eventuallyEq_symm_transOpenPartialHomeomorph_comp hx)

/-- The differential of the identity from the complex manifold of `J` to `M` carries
multiplication by `i` to `J`. -/
theorem mfderiv_homeomorph_I_smul (p : J.IntegrableModel hJ) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (homeomorph hJ) p (Complex.I • v) =
      J p.toModel (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (homeomorph hJ) p v) := by
  have h := (isPseudoholomorphic_iff.1 (isPseudoholomorphic_homeomorph hJ) p).mfderiv_apply_commute
    v
  rwa [ofComplexManifold_apply] at h

end IntegrableModel

end TauCeti.SmoothAlmostComplexStructure

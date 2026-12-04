/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.Geometry.Manifold.Complex.PseudoholomorphicAtlas
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Topology.OpenPartialHomeomorph.Composition
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold

/-!
# The complex manifold of an integrable almost complex structure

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
isothermal charts of a surface to the charts of an integrable structure in any dimension.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel`: the complex manifold of an integrable
  structure, with `ChartedSpace E` and `IsManifold 𝓘(ℂ, E) ω`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.diffeomorph`: the identity, a smooth
  diffeomorphism of real manifolds to `M`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.isPseudoholomorphic_homeomorph` and
  `isPseudoholomorphic_homeomorph_symm`: the identity carries multiplication by `i` to `J`, and
  its inverse carries `J` to multiplication by `i`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.val` and
  `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.compVal`: for an integrable structure on
  an open set `O` of `M`, the map `e : N → M` from its complex manifold `N`, and `f ∘ e` as a
  smooth function on `N` for `f` smooth on `O`; `IntegrableModel.isLocalDiffeomorph_val`: `e` is a
  local diffeomorphism.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.map`: the map that a local diffeomorphism
  `q : M' → M` induces from the complex manifold of `q^* J` on the preimage of `O` to that of `J`
  on `O`. It is a local diffeomorphism (`isLocalDiffeomorph_map`) and holomorphic
  (`mdifferentiable_map`), with bijective complex derivative (`bijective_mfderiv_map`).
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.inclusion`: for open sets `O' ≤ O` on
  which `J` is integrable, the map from the complex manifold of `J` on `O'` to that on `O`, with
  `val_inclusion` (it commutes with the maps to `M`), `isPseudoholomorphic_inclusion` (it is
  holomorphic, by `isPseudoholomorphic_homeomorph`, `isPseudoholomorphic_homeomorph_symm` and
  `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_restrictOpen_inclusion`)
  and `bijective_mfderiv_inclusion`.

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

/-! ### The complex manifold of a structure on an open set, as a map to `M` -/

namespace IntegrableModel

variable {O : Opens M} {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) O}

/-- For an integrable structure `K` on an open set `O` of `M`, the map `e : N → M` from the complex
manifold `N = K.IntegrableModel hK` of `K`: its identification with `O`, followed by the
inclusion of `O` in `M`. -/
def val (hK : K.IsIntegrable) : K.IntegrableModel hK → M :=
  Subtype.val ∘ homeomorph hK

theorem val_def (hK : K.IsIntegrable) : val hK = Subtype.val ∘ homeomorph hK :=
  (rfl)

/-- The map `e : N → M` takes its values in `O`. -/
theorem val_mem (hK : K.IsIntegrable) (p : K.IntegrableModel hK) : val hK p ∈ O := by
  rw [val_def, Function.comp_apply]
  exact (homeomorph hK p).property

/-- Every point of `O` is the image under `e` of the corresponding point of `N`. -/
@[simp]
theorem val_ofModel (hK : K.IsIntegrable) (x : O) : val hK (ofModel x) = x := by
  rw [val_def, Function.comp_apply, ← homeomorph_symm_apply, Homeomorph.apply_symm_apply]

variable [FiniteDimensional ℂ E]

/-- The map `e : N → M` is smooth, for the real manifold structure of `N`. -/
theorem contMDiff_val (hK : K.IsIntegrable) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (val hK) := by
  rw [val_def]
  exact contMDiff_subtypeVal.comp (contMDiff_homeomorph hK)

/-- The map `e : N → M` is a smooth local diffeomorphism, for the real manifold structure of
`N`. -/
theorem isLocalDiffeomorph_val (hK : K.IsIntegrable) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (val hK) := by
  rw [val_def, ← coe_diffeomorph]
  exact (diffeomorph hK).isLocalDiffeomorph_subtypeVal_comp

/-- The real derivative of `e : N → M` is bijective at every point. -/
theorem bijective_mfderiv_val (hK : K.IsIntegrable) (p : K.IntegrableModel hK) :
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) p) :=
  (isLocalDiffeomorph_val hK p |>.isInvertible_mfderiv (by simp)).bijective

/-- The map `e : N → M` is pseudoholomorphic from the complex structure of `N` to `J`. -/
theorem isPseudoholomorphic_val {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) :
    IsPseudoholomorphic (ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)) J
      (val hJ) := by
  rw [val_def]
  exact (isPseudoholomorphic_subtype_val J O).comp (isPseudoholomorphic_homeomorph hJ)

/-- For a function `f` smooth on `O`, the composite `f ∘ e` of `f` with `e : N → M`, as a smooth
function on the complex manifold `N` of an integrable structure on `O`. -/
def compVal (hK : K.IsIntegrable) {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) :
    C^∞⟮𝓘(ℝ, E), K.IntegrableModel hK; ℝ⟯ :=
  ⟨f ∘ val hK, hf.comp_contMDiff (contMDiff_val hK) (val_mem hK)⟩

theorem coe_compVal (hK : K.IsIntegrable) {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) :
    ⇑(compVal hK hf) = f ∘ val hK :=
  (rfl)

@[simp]
theorem compVal_apply (hK : K.IsIntegrable) {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O)
    (p : K.IntegrableModel hK) : compVal hK hf p = f (val hK p) := by
  rw [coe_compVal, Function.comp_apply]

/-- Functions equal on `O` have the same composite with `e : N → M`. -/
theorem compVal_congr (hK : K.IsIntegrable) {f f' : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O)
    (h : Set.EqOn f' f O) : compVal hK hf' = compVal hK hf :=
  ContMDiffMap.ext fun p ↦ by
    rw [compVal_apply, compVal_apply]
    exact h (val_mem hK p)

section Map

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : (J.restrictOpen O).IsIntegrable)
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {q : M' → M}
  (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q)

/-- **The map of complex manifolds induced by a local diffeomorphism.** Let `J` be integrable on
`O`, and `q : M' → M` a smooth local diffeomorphism, so that `q^* J` is integrable on the preimage
`O'` of `O` (`IsIntegrable.localPullback_restrictOpen`). This is the map `g` that `q` induces
from the complex manifold of `q^* J` on `O'` to that of `J` on `O`: it satisfies `e ∘ g = q ∘ e'`
for their maps `e'` to `M'` and `e` to `M` (`val_comp_map`). -/
def map : ((localPullback hq J).restrictOpen (O.comap ⟨q, hq.contMDiff.continuous⟩)).IntegrableModel
    (hJ.localPullback_restrictOpen hq) → (J.restrictOpen O).IntegrableModel hJ :=
  fun p ↦ ofModel ⟨q (val (hJ.localPullback_restrictOpen hq) p),
    val_mem (hJ.localPullback_restrictOpen hq) p⟩

theorem map_def : map hJ hq = fun p ↦ ofModel ⟨q (val (hJ.localPullback_restrictOpen hq) p),
    val_mem (hJ.localPullback_restrictOpen hq) p⟩ :=
  (rfl)

/-- The map `g` that `q` induces lies over `q`: `e (g p) = q (e' p)`. -/
@[simp]
theorem val_map (p) : val hJ (map hJ hq p) = q (val (hJ.localPullback_restrictOpen hq) p) := by
  rw [map_def, val_ofModel]

/-- The map `g` that `q` induces lies over `q`: `e ∘ g = q ∘ e'`. -/
theorem val_comp_map : val hJ ∘ map hJ hq = q ∘ val (hJ.localPullback_restrictOpen hq) :=
  funext (val_map hJ hq)

/-- The map `g` that `q` induces is the restriction `O' → O` of `q`, read through the
identifications of the two complex manifolds with `O'` and `O`. -/
theorem map_eq_comp : map hJ hq = (diffeomorph hJ).symm ∘
    (Set.MapsTo.restrict q (O.comap ⟨q, hq.contMDiff.continuous⟩) O fun _ hy ↦ hy) ∘
      diffeomorph (hJ.localPullback_restrictOpen hq) := by
  funext p
  rw [map_def, Function.comp_apply, Function.comp_apply, coe_diffeomorph_symm,
    homeomorph_symm_apply, coe_diffeomorph]
  -- Both sides are `ofModel` of `q` applied to the point of `O'` under `p`; `rfl` is needed
  -- because `MapsTo.restrict` lands in the subtype of `(O : Set M)`, which `rw` does not match
  -- with that of `O`.
  rfl

/-- The map `g` that `q` induces is a smooth local diffeomorphism of the underlying real
manifolds. -/
theorem isLocalDiffeomorph_map : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (map hJ hq) := by
  have hr := (hq.isLocalDiffeomorphOn (O.comap ⟨q, hq.contMDiff.continuous⟩)).mapsToRestrict
    (V := O) fun _ hy ↦ hy
  rw [map_eq_comp]
  exact fun p ↦ (((diffeomorph _).isLocalDiffeomorph p).comp (hg := hr _)).comp
    (hg := (diffeomorph hJ).symm.isLocalDiffeomorph _)

/-- The map `g` that `q` induces is smooth for the real manifold structures. -/
theorem contMDiff_map : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (map hJ hq) :=
  (isLocalDiffeomorph_map hJ hq).contMDiff

/-- The map `g` that `q` induces is holomorphic. -/
theorem mdifferentiable_map : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (map hJ hq) := by
  -- `g` is pseudoholomorphic, since `e ∘ g = q ∘ e'` is and `de` is injective.
  have hqe' : IsPseudoholomorphic (ofComplexManifold E
      (((localPullback hq J).restrictOpen (O.comap ⟨q, hq.contMDiff.continuous⟩)).IntegrableModel
        (hJ.localPullback_restrictOpen hq))) J (val hJ ∘ map hJ hq) :=
    val_comp_map hJ hq ▸ (isPseudoholomorphic_localPullback hq J).comp (isPseudoholomorphic_val _)
  exact isPseudoholomorphic_ofComplexManifold_iff.1 <| isPseudoholomorphic_iff.2 fun p ↦
    (hqe'.isPseudoholomorphicAt p).of_comp
      ((isPseudoholomorphic_val hJ).isPseudoholomorphicAt (map hJ hq p))
      (bijective_mfderiv_val hJ (map hJ hq p)).1
      ((contMDiff_map hJ hq).mdifferentiableAt (by simp))

/-- The complex derivative of the map `g` that `q` induces is bijective at every point. -/
theorem bijective_mfderiv_map (p) :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (map hJ hq) p) := by
  -- The complex derivative of `g` is its real derivative, which is invertible.
  have heq : ⇑(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (map hJ hq) p) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (map hJ hq) p :=
    funext fun v ↦
      ((mdifferentiable_map hJ hq p).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
  rw [heq]
  exact ((isLocalDiffeomorph_map hJ hq p).isInvertible_mfderiv (by simp)).bijective

end Map

end IntegrableModel

/-! ### Complex manifolds of a structure on nested open sets -/

namespace IntegrableModel

section Inclusion

variable {O O' : Opens M} (hJ' : (J.restrictOpen O').IsIntegrable)
  (hJ : (J.restrictOpen O).IsIntegrable) (hO : O' ≤ O)

/-- For open sets `O' ≤ O` on which `J` is integrable, the map from the complex manifold of `J`
on `O'` to that of `J` on `O` that the inclusion of `O'` in `O` induces. -/
def inclusion : (J.restrictOpen O').IntegrableModel hJ' → (J.restrictOpen O).IntegrableModel hJ :=
  (homeomorph hJ).symm ∘ Opens.inclusion hO ∘ homeomorph hJ'

theorem inclusion_def :
    inclusion hJ' hJ hO = (homeomorph hJ).symm ∘ Opens.inclusion hO ∘ homeomorph hJ' :=
  (rfl)

/-- The map between the complex manifolds of `J` on `O' ≤ O` commutes with their maps to `M`. -/
@[simp]
theorem val_inclusion (p : (J.restrictOpen O').IntegrableModel hJ') :
    val hJ (inclusion hJ' hJ hO p) = val hJ' p := by
  simp [inclusion_def, val_def]

theorem val_comp_inclusion : val hJ ∘ inclusion hJ' hJ hO = val hJ' :=
  funext (val_inclusion hJ' hJ hO)

variable [FiniteDimensional ℂ E]

/-- The map between the complex manifolds of `J` on `O' ≤ O` is pseudoholomorphic for their
complex structures. -/
theorem isPseudoholomorphic_inclusion :
    IsPseudoholomorphic (ofComplexManifold E ((J.restrictOpen O').IntegrableModel hJ'))
      (ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)) (inclusion hJ' hJ hO) :=
  (isPseudoholomorphic_homeomorph_symm hJ).comp
    ((J.isPseudoholomorphic_restrictOpen_inclusion hO).comp (isPseudoholomorphic_homeomorph hJ'))

/-- The map between the complex manifolds of `J` on `O' ≤ O` is holomorphic. -/
theorem mdifferentiable_inclusion :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (inclusion hJ' hJ hO) :=
  isPseudoholomorphic_ofComplexManifold_iff.1 (isPseudoholomorphic_inclusion hJ' hJ hO)

/-- The map between the complex manifolds of `J` on `O' ≤ O` is smooth, for their real manifold
structures. -/
theorem contMDiff_inclusion : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inclusion hJ' hJ hO) := by
  simpa using ((mdifferentiable_inclusion hJ' hJ hO).contMDiff (n := ∞)).restrictScalars ℝ

/-- The complex derivative of the map between the complex manifolds of `J` on `O' ≤ O` is
bijective at every point. -/
theorem bijective_mfderiv_inclusion (p : (J.restrictOpen O').IntegrableModel hJ') :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (inclusion hJ' hJ hO) p) := by
  have hhol : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (inclusion hJ' hJ hO) p :=
    mdifferentiable_inclusion hJ' hJ hO p
  -- The complex derivative is the real one, and `de ∘ dι = de'` for the maps `e`, `e'` to `M`,
  -- whose real derivatives are bijective.
  have heq : ⇑(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (inclusion hJ' hJ hO) p) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (inclusion hJ' hJ hO) p :=
    funext fun v ↦ (hhol.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
  have hcomp : ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) (inclusion hJ' hJ hO p)) ∘
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (inclusion hJ' hJ hO) p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ') p := by
    rw [← val_comp_inclusion hJ' hJ hO, mfderiv_comp p
      ((contMDiff_val hJ).mdifferentiableAt (by simp))
      ((contMDiff_inclusion hJ' hJ hO).mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  rw [heq]
  exact ((bijective_mfderiv_val hJ _).of_comp_iff' _).1 (hcomp ▸ bijective_mfderiv_val hJ' p)

end Inclusion

end IntegrableModel

end TauCeti.SmoothAlmostComplexStructure

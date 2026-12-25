/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import SymplecticGeometry.Topology.Homeomorph.Subtype.Basic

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
  structure, with `ChartedSpace E` and `IsManifold 𝓘(ℂ, E) ω`, and `T2Space` and
  `SecondCountableTopology` when `M` has them (`IntegrableModel.instT2Space`,
  `IntegrableModel.instSecondCountableTopology`).
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.diffeomorph`: the identity, a smooth
  diffeomorphism of real manifolds to `M`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.isPseudoholomorphic_homeomorph` and
  `isPseudoholomorphic_homeomorph_symm`: the identity carries multiplication by `i` to `J`, and
  its inverse carries `J` to multiplication by `i`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.val` and
  `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.compVal`: for an integrable structure on
  an open set `O` of `M`, the map `e : N → M` from its complex manifold `N`, and `f ∘ e` as a
  smooth function on `N` for `f` smooth on `O`; `IntegrableModel.isLocalDiffeomorph_val`: `e` is a
  local diffeomorphism, and an open embedding (`IntegrableModel.isOpenEmbedding_val`), injective
  (`IntegrableModel.val_injective`) with image `O` (`IntegrableModel.range_val`), so a
  diffeomorphism when `O = ⊤` (`IntegrableModel.valDiffeomorph`, through which
  `IntegrableModel.coe_compVal_eq_comp_valDiffeomorph` reads `f ∘ e`).
  `IntegrableModel.mfderivValEquiv`: the derivative of `e` at a point, as a linear equivalence,
  which carries the complex structure of `N` to `J`
  (`IntegrableModel.toEndomorphism_comp_mfderivValEquiv`, and on a vector
  `IntegrableModel.mfderiv_val_toEndomorphism`).
  `IntegrableModel.isMaximalTotallyReal_range_mfderiv_val_comp_iff` and
  `IntegrableModel.isTotallyReal_range_mfderiv_val_comp_iff`: for a map `f` into `N`, the
  tangent image of `e ∘ f` is (maximal) totally real for `J` exactly when that of `f` is for the
  complex structure of `N`.
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.lift` and
  `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.extend`: the lift to `N` of a map into
  `M` with values in `O` (`val_comp_lift`), as smooth or differentiable as the map
  (`contMDiff_lift_iff`, `mdifferentiableAt_lift_iff`), with the chain rule
  `mfderiv_val_mfderiv_lift` and its forms `mvfderiv_comp_val_mfderiv_lift` for differentials
  of functions and `mvfderiv_comp_val_toEndomorphism_mfderiv_lift` for differentials along the
  complex structure (at a point of `N`: `mvfderiv_comp_val_toEndomorphism`), and a smooth
  embedding if the map is one
  (`isSmoothEmbedding_lift`); and the extension to `M` of a function on `N`, through `e` on `O`
  and by a given function off `O`, which is smooth on `O` if the function on `N` is smooth
  (`contMDiffOn_extend`), with `compVal` the function on `N` again (`compVal_extend`); it agrees
  near `e p` with a function `f` on `M` when the function on `N` agrees with `f ∘ e` near `p`
  (`extend_eventuallyEq_of_eventuallyEq_comp`), and on `O` its preimages are the images under `e`
  of those of the function on `N` (`inter_preimage_extend`).
* `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.map`: for integrable structures `K'` on
  an open set `O'` of `M'` and `K` on an open set `O` of `M`, and `q : M' → M` sending `O'` into
  `O`, the map from the complex manifold of `K'` to that of `K` that `q` induces, with `val_map`
  (it lies over `q`) and `compVal_comp_map` (`(f ∘ e) ∘ g = (f ∘ q) ∘ e'`). It is smooth
  (`contMDiff_map`) if `q` is smooth on `O'`, a local diffeomorphism (`isLocalDiffeomorph_map`)
  if `q` is one on `O'`, and holomorphic
  (`isPseudoholomorphic_map`, `mdifferentiable_map`, by `isPseudoholomorphic_homeomorph` and
  `isPseudoholomorphic_homeomorph_symm`) if the restriction `O' → O` of `q` is pseudoholomorphic,
  with bijective complex derivative (`bijective_mfderiv_map`) if `q` is moreover a local
  diffeomorphism on `O'`. Every point over `q '' O'` is in its image (`exists_map_eq`).
  Along the identity it is the map between the complex manifolds of `J` on open sets `O' ≤ O`;
  along a local diffeomorphism `q` it is the map from the complex manifold of `q^* J` on the
  preimage of `O` to that of `J` on `O`.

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

/-- The complex manifold of `J` is Hausdorff if `M` is. -/
instance instT2Space [T2Space M] : T2Space (J.IntegrableModel hJ) :=
  (homeomorph hJ).symm.t2Space

/-- The complex manifold of `J` is second countable if `M` is. -/
instance instSecondCountableTopology [SecondCountableTopology M] :
    SecondCountableTopology (J.IntegrableModel hJ) :=
  (homeomorph hJ).secondCountableTopology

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

/-- The map `e : N → M` is injective. -/
theorem val_injective (hK : K.IsIntegrable) : Function.Injective (val hK) := by
  rw [val_def]
  exact Subtype.val_injective.comp (homeomorph hK).injective

/-- The image of the map `e : N → M` is the open set `O`. -/
@[simp]
theorem range_val (hK : K.IsIntegrable) : Set.range (val hK) = O :=
  Set.Subset.antisymm (Set.range_subset_iff.2 (val_mem hK)) fun x hx ↦
    ⟨ofModel ⟨x, hx⟩, val_ofModel hK ⟨x, hx⟩⟩

/-- The map `e : N → M` is an open embedding. -/
theorem isOpenEmbedding_val (hK : K.IsIntegrable) : Topology.IsOpenEmbedding (val hK) := by
  rw [val_def]
  exact (homeomorph hK).isOpenEmbedding_coe_subtype O.isOpen

/-- The lift to the complex manifold `N` of a map `g` into `M` with values in `O`: the map into
`N` whose composite with `e : N → M` is `g` (`val_comp_lift`). -/
def lift (hK : K.IsIntegrable) {X : Type*} (g : X → M) (hg : ∀ x, g x ∈ O) :
    X → K.IntegrableModel hK :=
  fun x ↦ ofModel ⟨g x, hg x⟩

theorem lift_def (hK : K.IsIntegrable) {X : Type*} (g : X → M) (hg : ∀ x, g x ∈ O) :
    lift hK g hg = fun x ↦ ofModel ⟨g x, hg x⟩ :=
  (rfl)

@[simp]
theorem val_lift (hK : K.IsIntegrable) {X : Type*} (g : X → M) (hg : ∀ x, g x ∈ O) (x : X) :
    val hK (lift hK g hg x) = g x := by
  rw [lift_def, val_ofModel]

theorem val_comp_lift (hK : K.IsIntegrable) {X : Type*} (g : X → M) (hg : ∀ x, g x ∈ O) :
    val hK ∘ lift hK g hg = g :=
  funext (val_lift hK g hg)

/-- The extension to `M` of a function `φ` on the complex manifold `N`: the function that is `φ`
on `O`, read through the injective map `e : N → M`, and `g` off `O`. -/
def extend (hK : K.IsIntegrable) (φ : K.IntegrableModel hK → ℝ) (g : M → ℝ) : M → ℝ :=
  Function.extend (val hK) φ g

theorem extend_def (hK : K.IsIntegrable) (φ : K.IntegrableModel hK → ℝ) (g : M → ℝ) :
    extend hK φ g = Function.extend (val hK) φ g :=
  (rfl)

@[simp]
theorem extend_val (hK : K.IsIntegrable) (φ : K.IntegrableModel hK → ℝ) (g : M → ℝ)
    (p : K.IntegrableModel hK) : extend hK φ g (val hK p) = φ p := by
  rw [extend_def]
  exact (val_injective hK).extend_apply φ g p

theorem extend_of_notMem (hK : K.IsIntegrable) (φ : K.IntegrableModel hK → ℝ) (g : M → ℝ)
    {x : M} (hx : x ∉ O) : extend hK φ g x = g x := by
  rw [extend_def, Function.extend_apply']
  rintro ⟨p, rfl⟩
  exact hx (val_mem hK p)

/-- If `φ` agrees with `f ∘ e` near a point `p` of `N`, then the extension of `φ` agrees with `f`
near `e p`, since `e : N → M` is an open embedding. -/
theorem extend_eventuallyEq_of_eventuallyEq_comp (hK : K.IsIntegrable)
    {φ : K.IntegrableModel hK → ℝ} (g : M → ℝ) {f : M → ℝ} {p : K.IntegrableModel hK}
    (hp : φ =ᶠ[𝓝 p] f ∘ val hK) : extend hK φ g =ᶠ[𝓝 (val hK p)] f := by
  rw [← (isOpenEmbedding_val hK).map_nhds_eq p, Filter.EventuallyEq, Filter.eventually_map]
  filter_upwards [hp] with q hq
  rw [extend_val, hq, Function.comp_apply]

/-- On `O`, the preimage of a set `s` under the extension of `φ` is the image under
`e : N → M` of the preimage of `s` under `φ`. -/
theorem inter_preimage_extend (hK : K.IsIntegrable) (φ : K.IntegrableModel hK → ℝ)
    (g : M → ℝ) (s : Set ℝ) : (O : Set M) ∩ extend hK φ g ⁻¹' s = val hK '' (φ ⁻¹' s) := by
  ext x
  refine ⟨fun ⟨hx, hxs⟩ ↦ ?_, ?_⟩
  · refine ⟨ofModel ⟨x, hx⟩, ?_, val_ofModel hK ⟨x, hx⟩⟩
    rwa [Set.mem_preimage, ← extend_val hK φ g, val_ofModel]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨val_mem hK p, by rwa [Set.mem_preimage, extend_val]⟩

section Smooth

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

/-- For an integrable structure `K` on all of `M`, the map `e : N → M` from its complex manifold
`N`, as a smooth diffeomorphism of real manifolds: it is a bijective local diffeomorphism. -/
def valDiffeomorph {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) (⊤ : Opens M)}
    (hK : K.IsIntegrable) : K.IntegrableModel hK ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  (isLocalDiffeomorph_val hK).diffeomorphOfBijective
    ⟨val_injective hK, Set.range_eq_univ.1 ((range_val hK).trans Opens.coe_top)⟩

@[simp]
theorem coe_valDiffeomorph {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) (⊤ : Opens M)}
    (hK : K.IsIntegrable) : ⇑(valDiffeomorph hK) = val hK :=
  (isLocalDiffeomorph_val hK).coe_diffeomorphOfBijective _

/-- The map `e : N → M` is pseudoholomorphic from the complex structure of `N` to `J`. -/
theorem isPseudoholomorphic_val {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) :
    IsPseudoholomorphic (ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)) J
      (val hJ) := by
  rw [val_def]
  exact (isPseudoholomorphic_subtype_val J O).comp (isPseudoholomorphic_homeomorph hJ)

/-- The lift to `N` of a map into `M` with values in `O` is the restriction of its codomain to
`O`, followed by the inverse of the diffeomorphism `N ≃ O`. -/
theorem lift_eq_diffeomorph_symm_comp (hK : K.IsIntegrable) {X : Type*} (g : X → M)
    (hg : ∀ x, g x ∈ O) : lift hK g hg = (diffeomorph hK).symm ∘ fun x ↦ (⟨g x, hg x⟩ : O) := by
  simp only [lift_def, coe_diffeomorph_symm, Function.comp_def, homeomorph_symm_apply]

section Lift

variable {F H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I : ModelWithCorners ℝ F H'} [TopologicalSpace X] [ChartedSpace H' X]

/-- For `n ≤ ∞`, the lift to `N` of a map `g` into `M` with values in `O` is `C^n` at a point if
and only if `g` is. -/
theorem contMDiffAt_lift_iff (hK : K.IsIntegrable) {n : WithTop ℕ∞} (hn : n ≤ ∞) {g : X → M}
    (hg : ∀ x, g x ∈ O) {x : X} :
    ContMDiffAt I 𝓘(ℝ, E) n (lift hK g hg) x ↔ ContMDiffAt I 𝓘(ℝ, E) n g x := by
  rw [lift_eq_diffeomorph_symm_comp, (diffeomorph hK).symm.contMDiffAt_diffeomorph_comp_iff hn,
    ← TauCeti.ContMDiffAt.subtypeVal_comp_iff]
  rfl

/-- For `n ≤ ∞`, the lift to `N` of a map `g` into `M` with values in `O` is `C^n` if and only
if `g` is. -/
theorem contMDiff_lift_iff (hK : K.IsIntegrable) {n : WithTop ℕ∞} (hn : n ≤ ∞) {g : X → M}
    (hg : ∀ x, g x ∈ O) :
    ContMDiff I 𝓘(ℝ, E) n (lift hK g hg) ↔ ContMDiff I 𝓘(ℝ, E) n g :=
  forall_congr' fun _ ↦ contMDiffAt_lift_iff hK hn hg

/-- The lift to `N` of a map `g` into `M` with values in `O` is differentiable at a point if and
only if `g` is. -/
theorem mdifferentiableAt_lift_iff (hK : K.IsIntegrable) {g : X → M} (hg : ∀ x, g x ∈ O)
    {x : X} : MDifferentiableAt I 𝓘(ℝ, E) (lift hK g hg) x ↔ MDifferentiableAt I 𝓘(ℝ, E) g x := by
  rw [lift_eq_diffeomorph_symm_comp,
    (diffeomorph hK).symm.mdifferentiableAt_diffeomorph_comp_iff (by simp),
    ← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
  rfl

/-- The chain rule for `e : N → M`: the derivative of `e ∘ f` is the derivative of `e` composed
with that of `f`, at every point. -/
theorem mfderiv_val_comp (hK : K.IsIntegrable) (f : X → K.IntegrableModel hK) (x : X) :
    mfderiv I 𝓘(ℝ, E) (val hK ∘ f) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) (f x)).comp (mfderiv I 𝓘(ℝ, E) f x) := by
  ext v
  have h1 : mfderiv I 𝓘(ℝ, E) (val hK ∘ f) x v =
      mfderiv I 𝓘(ℝ, E) (diffeomorph hK ∘ f) x v := by
    rw [val_def, ← coe_diffeomorph, Function.comp_assoc,
      Manifold.mfderiv_subtype_val_comp_apply]
  have h2 (w) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) (f x) w =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (diffeomorph hK) (f x) w := by
    rw [val_def, ← coe_diffeomorph, Manifold.mfderiv_subtype_val_comp_apply]
  rw [ContinuousLinearMap.comp_apply, h1, h2,
    (diffeomorph hK).mfderiv_diffeomorph_comp (by simp), ContinuousLinearMap.comp_apply]

/-- The chain rule for the lift to `N` of a map `g` into `M` with values in `O`: the derivative of
`e : N → M` maps that of the lift to that of `g`. -/
theorem mfderiv_val_mfderiv_lift (hK : K.IsIntegrable) {g : X → M} (hg : ∀ x, g x ∈ O) {x : X}
    (u : TangentSpace I x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) (lift hK g hg x)
        (mfderiv I 𝓘(ℝ, E) (lift hK g hg) x u) = mfderiv I 𝓘(ℝ, E) g x u := by
  rw [← ContinuousLinearMap.comp_apply, ← mfderiv_val_comp, val_comp_lift]
  -- the two sides are vectors of the tangent spaces at `val hK (lift hK g hg x)` and at `g x`,
  -- both `E`, but the two points are only propositionally equal
  rfl

end Lift

/-- The real derivative of `e : N → M` at a point `p` of `N`, as a continuous linear
equivalence of tangent spaces. -/
def mfderivValEquiv (hK : K.IsIntegrable) (p : K.IntegrableModel hK) :
    TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (val hK p) :=
  (isLocalDiffeomorph_val hK).mfderivToContinuousLinearEquiv (by simp) p

theorem mfderivValEquiv_def (hK : K.IsIntegrable) (p : K.IntegrableModel hK) :
    mfderivValEquiv hK p = (isLocalDiffeomorph_val hK).mfderivToContinuousLinearEquiv (by simp) p :=
  (rfl)

@[simp]
theorem coe_mfderivValEquiv (hK : K.IsIntegrable) (p : K.IntegrableModel hK) :
    (mfderivValEquiv hK p : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) (val hK p)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) p := by
  rw [mfderivValEquiv_def, IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe]

@[simp]
theorem mfderivValEquiv_apply (hK : K.IsIntegrable) (p : K.IntegrableModel hK)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    mfderivValEquiv hK p v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) p v := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_mfderivValEquiv]

theorem toLinearMap_mfderivValEquiv (hK : K.IsIntegrable) (p : K.IntegrableModel hK) :
    (mfderivValEquiv hK p).toLinearEquiv.toLinearMap =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) p).toLinearMap :=
  LinearMap.ext fun v ↦ by
    rw [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      mfderivValEquiv_apply, ContinuousLinearMap.coe_coe]

/-- The derivative of `e : N → M` at `p`, applied to the complex structure of `N` applied to `w`,
is `J` applied to the image of `w` under the derivative of `e`. -/
theorem mfderiv_val_toEndomorphism {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) (p : (J.restrictOpen O).IntegrableModel hJ)
    (w : TangentSpace 𝓘(ℝ, E) p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism p w) =
      J.toEndomorphism (val hJ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p w) :=
  (isPseudoholomorphic_iff.1 (isPseudoholomorphic_val hJ) p).mfderiv_apply_commute w

/-- The derivative of `e : N → M` at `p` carries the complex structure of `N` to `J`. -/
theorem toEndomorphism_comp_mfderivValEquiv {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) (p : (J.restrictOpen O).IntegrableModel hJ) :
    (J.toEndomorphism (val hJ p)).toLinearMap ∘ₗ (mfderivValEquiv hJ p).toLinearEquiv.toLinearMap =
      (mfderivValEquiv hJ p).toLinearEquiv.toLinearMap ∘ₗ
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism
          p).toLinearMap := by
  rw [toLinearMap_mfderivValEquiv]
  ext w
  exact (mfderiv_val_toEndomorphism hJ p w).symm

/-- For a function `φ` on `M` differentiable at `e p`, with `e : N → M`, the differential of
`φ ∘ e` at a point `p` of `N`, applied to the complex structure of `N` applied to `w`, is the
differential of `φ` at `e p` applied to `J` of the image of `w` under the derivative of `e`. -/
theorem mvfderiv_comp_val_toEndomorphism {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) {φ : M → ℝ} {p : (J.restrictOpen O).IntegrableModel hJ}
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (val hJ p)) (w : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (φ ∘ val hJ) p
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism p w) =
      mvfderiv 𝓘(ℝ, E) φ (val hJ p)
        (J.toEndomorphism (val hJ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p w)) := by
  rw [mvfderiv_comp_apply _ hφ ((contMDiff_val hJ).mdifferentiableAt (by simp)),
    mfderiv_val_toEndomorphism]

/-- For a function `φ` on `M` differentiable at `g x`, and the lift to `N` of a map `g` into `M`
with values in `O`, the differential of `φ ∘ e` at the lift of `x`, with `e : N → M`, applied to
a tangent vector of the lift, is the differential of `φ` at `g x` applied to the corresponding
tangent vector of `g`. -/
theorem mvfderiv_comp_val_mfderiv_lift (hK : K.IsIntegrable)
    {F H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ F H'} [TopologicalSpace X] [ChartedSpace H' X] {g : X → M}
    (hg : ∀ x, g x ∈ O) {φ : M → ℝ} {x : X} (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (g x))
    (v : TangentSpace I x) :
    mvfderiv 𝓘(ℝ, E) (φ ∘ val hK) (lift hK g hg x) (mfderiv I 𝓘(ℝ, E) (lift hK g hg) x v) =
      mvfderiv 𝓘(ℝ, E) φ (g x) (mfderiv I 𝓘(ℝ, E) g x v) := by
  have hφ' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (val hK (lift hK g hg x)) := by
    rwa [val_lift]
  rw [mvfderiv_comp_apply _ hφ' ((contMDiff_val hK).mdifferentiableAt (by simp)),
    mfderiv_val_mfderiv_lift, val_lift]

/-- For a function `φ` on `M` differentiable at `g x`, and the lift to `N` of a map `g` into `M`
with values in `O`, the differential of `φ ∘ e` at the lift of `x` takes the complex structure
of `N` applied to a tangent vector of the lift to the differential of `φ` at `g x` applied to `J`
of the corresponding tangent vector of `g`. -/
theorem mvfderiv_comp_val_toEndomorphism_mfderiv_lift
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : (J.restrictOpen O).IsIntegrable)
    {F H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ F H'} [TopologicalSpace X] [ChartedSpace H' X] {g : X → M}
    (hg : ∀ x, g x ∈ O) {φ : M → ℝ} {x : X} (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (g x))
    (v : TangentSpace I x) :
    mvfderiv 𝓘(ℝ, E) (φ ∘ val hJ) (lift hJ g hg x)
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism
          (lift hJ g hg x) (mfderiv I 𝓘(ℝ, E) (lift hJ g hg) x v)) =
      mvfderiv 𝓘(ℝ, E) φ (g x) (J.toEndomorphism (g x) (mfderiv I 𝓘(ℝ, E) g x v)) := by
  rw [mvfderiv_comp_val_toEndomorphism hJ (by rwa [val_lift]), mfderiv_val_mfderiv_lift,
    val_lift]

/-- For a map `f` from a manifold into the complex manifold `N` of an integrable structure
`J|O`, the tangent image of `e ∘ f` at `x`, with `e : N → M`, is the image
under the derivative of `e` at `f x` of the tangent image of `f` at `x`. -/
theorem range_mfderiv_val_comp {F H' M' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] (hK : K.IsIntegrable)
    {f : M' → K.IntegrableModel hK} {x : M'} :
    LinearMap.range (mfderiv I' 𝓘(ℝ, E) (val hK ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv I' 𝓘(ℝ, E) f x).toLinearMap).map
        (mfderivValEquiv hK (f x)).toLinearEquiv.toLinearMap := by
  rw [mfderiv_val_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    toLinearMap_mfderivValEquiv]

/-- For a map `f` from a manifold into the complex manifold `N` of an integrable structure
`J|O`, the tangent image of `e ∘ f` at `x`, with `e : N → M`, is maximal
totally real for `J` if and only if the tangent image of `f` at `x` is maximal totally real for
the complex structure of `N`. -/
theorem isMaximalTotallyReal_range_mfderiv_val_comp_iff {F H' M' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) {f : M' → (J.restrictOpen O).IntegrableModel hJ}
    {x : M'} :
    IsMaximalTotallyReal (J.toEndomorphism (val hJ (f x))).toLinearMap
        (LinearMap.range (mfderiv I' 𝓘(ℝ, E) (val hJ ∘ f) x).toLinearMap) ↔
      IsMaximalTotallyReal
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).almostComplexStructureAt
          (f x)).toLinearMap
        (LinearMap.range (mfderiv I' 𝓘(ℝ, E) f x).toLinearMap) := by
  rw [almostComplexStructureAt_toLinearMap, range_mfderiv_val_comp hJ]
  exact (mfderivValEquiv hJ (f x)).toLinearEquiv.isMaximalTotallyReal_map_iff
    (toEndomorphism_comp_mfderivValEquiv hJ (f x))

/-- For a map `f` from a manifold into the complex manifold `N` of an integrable structure
`J|O`, the tangent image of `e ∘ f` at `x`, with `e : N → M`, is totally
real for `J` if and only if the tangent image of `f` at `x` is totally real for the complex
structure of `N`. -/
theorem isTotallyReal_range_mfderiv_val_comp_iff {F H' M' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : (J.restrictOpen O).IsIntegrable) {f : M' → (J.restrictOpen O).IntegrableModel hJ}
    {x : M'} :
    IsTotallyReal (J.toEndomorphism (val hJ (f x))).toLinearMap
        (LinearMap.range (mfderiv I' 𝓘(ℝ, E) (val hJ ∘ f) x).toLinearMap) ↔
      IsTotallyReal
        ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism
          (f x)).toLinearMap
        (LinearMap.range (mfderiv I' 𝓘(ℝ, E) f x).toLinearMap) := by
  rw [range_mfderiv_val_comp hJ]
  exact (mfderivValEquiv hJ (f x)).toLinearEquiv.isTotallyReal_map_iff
    (toEndomorphism_comp_mfderivValEquiv hJ (f x))

/-- The lift to `N` of a smooth embedding into `M` with values in `O` is a smooth embedding. -/
theorem isSmoothEmbedding_lift (hK : K.IsIntegrable) {F H' X : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {I : ModelWithCorners ℝ F H'} [TopologicalSpace X]
    [ChartedSpace H' X] {g : X → M} (hg : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) ∞ g)
    (hgO : ∀ x, g x ∈ O) : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) ∞ (lift hK g hgO) := by
  rw [lift_eq_diffeomorph_symm_comp]
  exact TauCeti.isSmoothEmbedding_diffeomorph_comp
    (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.1 hg) (diffeomorph hK).symm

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

/-- For an integrable structure on all of `M`, the composite `f ∘ e` is `f` composed with the
diffeomorphism `e : N ≃ M`. -/
theorem coe_compVal_eq_comp_valDiffeomorph
    {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) (⊤ : Opens M)} (hK : K.IsIntegrable) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f (⊤ : Opens M)) :
    ⇑(compVal hK hf) = f ∘ valDiffeomorph hK := by
  rw [coe_compVal, coe_valDiffeomorph]

/-- Functions equal on `O` have the same composite with `e : N → M`. -/
theorem compVal_congr (hK : K.IsIntegrable) {f f' : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O)
    (h : Set.EqOn f' f O) : compVal hK hf' = compVal hK hf :=
  ContMDiffMap.ext fun p ↦ by
    rw [compVal_apply, compVal_apply]
    exact h (val_mem hK p)

/-- The extension to `M` of a smooth function on `N` is smooth on `O`. -/
theorem contMDiffOn_extend (hK : K.IsIntegrable) (φ : C^∞⟮𝓘(ℝ, E), K.IntegrableModel hK; ℝ⟯)
    (g : M → ℝ) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (extend hK φ g) O := by
  refine contMDiff_subtype_iff.1 ((φ.contMDiff.comp (diffeomorph hK).symm.contMDiff).congr
    fun y ↦ ?_)
  rw [Function.comp_apply, ← extend_val hK φ g, coe_diffeomorph_symm, val_def,
    Function.comp_apply, Homeomorph.apply_symm_apply]

/-- A smooth function on `N` is the composite with `e : N → M` of its extension to `M`. -/
@[simp]
theorem compVal_extend (hK : K.IsIntegrable) (φ : C^∞⟮𝓘(ℝ, E), K.IntegrableModel hK; ℝ⟯)
    (g : M → ℝ) : compVal hK (contMDiffOn_extend hK φ g) = φ :=
  ContMDiffMap.ext fun p ↦ by rw [compVal_apply, extend_val]

end Smooth

section Map

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  {O' : Opens M'} {K' : SmoothAlmostComplexStructure 𝓘(ℝ, E) O'} (hK' : K'.IsIntegrable)
  (hK : K.IsIntegrable) {q : M' → M} (hqO : Set.MapsTo q O' O)

/-- **The map of complex manifolds induced by a map of open sets.** Let `K'` and `K` be integrable
structures on open sets `O'` of `M'` and `O` of `M`, and `q : M' → M` a map that sends `O'` into
`O`. This is the map `g` from the complex manifold of `K'` to that of `K` that the restriction
`O' → O` of `q` induces: it satisfies `e ∘ g = q ∘ e'` for their maps `e'` to `M'` and `e` to `M`
(`val_comp_map`). -/
def map : K'.IntegrableModel hK' → K.IntegrableModel hK :=
  (homeomorph hK).symm ∘ hqO.restrict q O' O ∘ homeomorph hK'

theorem map_def : map hK' hK hqO = (homeomorph hK).symm ∘ hqO.restrict q O' O ∘ homeomorph hK' :=
  (rfl)

/-- The map `g` that `q` induces lies over `q`: `e (g p) = q (e' p)`. -/
@[simp]
theorem val_map (p : K'.IntegrableModel hK') : val hK (map hK' hK hqO p) = q (val hK' p) := by
  simp [map_def, val_def]

/-- The map `g` that `q` induces lies over `q`: `e ∘ g = q ∘ e'`. -/
theorem val_comp_map : val hK ∘ map hK' hK hqO = q ∘ val hK' :=
  funext (val_map hK' hK hqO)

/-- Every point `p` of the complex manifold of `K` with `e p` in the image `q '' O'` is the image
of a point of the complex manifold of `K'` under the map that `q` induces. -/
theorem exists_map_eq {p : K.IntegrableModel hK} (hp : val hK p ∈ q '' O') :
    ∃ p', map hK' hK hqO p' = p := by
  obtain ⟨y, hy, hyp⟩ := hp
  exact ⟨ofModel ⟨y, hy⟩, val_injective hK (by rw [val_map, val_ofModel, hyp])⟩

variable [FiniteDimensional ℂ E]

/-- The composite of `f` with `e : N → M`, followed by the map `g` that `q` induces, is the
composite of `f' = f ∘ q` with `e' : N' → M'`: `(f ∘ e) ∘ g = f' ∘ e'`. -/
theorem compVal_comp_map {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) {f' : M' → ℝ}
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O') (hff' : f ∘ q = f') :
    compVal hK hf ∘ map hK' hK hqO = compVal hK' hf' := by
  rw [coe_compVal, coe_compVal, Function.comp_assoc, val_comp_map, ← Function.comp_assoc, hff']

/-- If `q` is a smooth local diffeomorphism on `O'`, the map `g` that it induces is a smooth local
diffeomorphism of the underlying real manifolds. -/
theorem isLocalDiffeomorph_map (hq : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O') :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (map hK' hK hqO) := by
  rw [map_def, ← coe_diffeomorph, ← coe_diffeomorph_symm]
  exact fun p ↦ (((diffeomorph _).isLocalDiffeomorph p).comp
    (hg := hq.mapsToRestrict hqO _)).comp (hg := (diffeomorph hK).symm.isLocalDiffeomorph _)

/-- If `q` is smooth on `O'`, the map `g` that it induces is smooth for the real manifold
structures. -/
theorem contMDiff_map (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O') :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (map hK' hK hqO) := by
  rw [map_def]
  -- `M' := O'` reads the domain of the restriction as the open submanifold `O'` and not as
  -- the subtype of the set `O'`, for which no charted space instance is found.
  refine (contMDiff_homeomorph_symm hK).comp
    (ContMDiff.comp (M' := O') ?_ (contMDiff_homeomorph hK'))
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff O _).1 (contMDiff_subtype_iff.2 hq)

/-- If the restriction `O' → O` of `q` is pseudoholomorphic from `K'` to `K`, the map `g` that `q`
induces is pseudoholomorphic for the complex structures of the two complex manifolds. -/
theorem isPseudoholomorphic_map (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) :
    IsPseudoholomorphic (ofComplexManifold E (K'.IntegrableModel hK'))
      (ofComplexManifold E (K.IntegrableModel hK)) (map hK' hK hqO) := by
  rw [map_def]
  exact (isPseudoholomorphic_homeomorph_symm hK).comp
    (hqK.comp (isPseudoholomorphic_homeomorph hK'))

/-- If the restriction `O' → O` of `q` is pseudoholomorphic from `K'` to `K`, the map `g` that `q`
induces is holomorphic. -/
theorem mdifferentiable_map (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (map hK' hK hqO) :=
  isPseudoholomorphic_ofComplexManifold_iff.1 (isPseudoholomorphic_map hK' hK hqO hqK)

/-- If `q` is a smooth local diffeomorphism on `O'` whose restriction `O' → O` is
pseudoholomorphic from `K'` to `K`, the complex derivative of the map `g` that `q` induces is
bijective at every point. -/
theorem bijective_mfderiv_map (hq : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O')
    (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) (p : K'.IntegrableModel hK') :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (map hK' hK hqO) p) := by
  -- The complex derivative of `g` is its real derivative, which is invertible.
  have heq : ⇑(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (map hK' hK hqO) p) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (map hK' hK hqO) p :=
    funext fun v ↦ ((mdifferentiable_map hK' hK hqO hqK p)
      |>.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
  rw [heq]
  exact ((isLocalDiffeomorph_map hK' hK hqO hq p).isInvertible_mfderiv (by simp)).bijective

end Map

end IntegrableModel

end TauCeti.SmoothAlmostComplexStructure

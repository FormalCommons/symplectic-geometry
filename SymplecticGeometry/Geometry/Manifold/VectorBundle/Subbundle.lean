/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complementary.Subbundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Images, sums, reindexing and restriction of smooth subbundles

Let `V` be a family of subspaces of the fibres of a vector bundle `E` with `C^n` local frames
(Tau Ceti's `TauCeti.HasLocalContMDiffSubbundleFrames`). This file shows that four operations
keep such frames:

* reindexing the frames along an equivalence of index types
  (`TauCeti.HasLocalContMDiffSubbundleFrames.of_equiv`, whose proof is that of Tau Ceti's
  continuous counterpart `TauCeti.HasLocalSubbundleFrames.of_equiv`);
* taking the image of `V` under a family of fibrewise linear maps `P x : E x → E₂ x` that is a
  `C^n` map of total spaces and injective on each `V x`
  (`TauCeti.HasLocalContMDiffSubbundleFrames.map`): the images of a frame of `V` are a frame of
  the image;
* the sum `V ⊔ W` of two such families that meet only in `0` in every fibre
  (`TauCeti.HasLocalContMDiffSubbundleFrames.sup` and, with frames indexed by `Fin (r + s)`,
  `TauCeti.HasLocalContMDiffSubbundleFrames.sup_fin`): a frame of `V` followed by one of `W` is a
  frame of the sum;
* reading `V` inside a family `W ≥ V` with `C^n` local frames, as a family of subspaces of the
  fibres of the bundle `W` (`TauCeti.HasLocalContMDiffSubbundleFrames.comap_subtype`): a frame of
  `V` is a frame of it. Its proof adapts that of Tau Ceti's
  `TauCeti.hasLocalContMDiffSubbundleFrames_comap_range`, where `V` is the bundle of tangent
  images of an isotropic immersion and `W` that of their Levi orthogonals.

It also shows that, at a zero `x` of a section `σ` of `V` along a map `b`, the linearization of
`σ` read as a section of `E` (Tau Ceti's `TauCeti.sectionLinearization`) is the linearization of
`σ` followed by the inclusion `V (b x) → E (b x)`
(`TauCeti.HasLocalContMDiffSubbundleFrames.sectionLinearization_coe_of_eq_zero`). In the
preferred trivializations, the inclusion is the local frame of `V` read in the trivialization of
`E` (Tau Ceti's `TauCeti.IsSubbundleFrameOn.trivOperator`), a family of linear maps that is
continuous at `b x`, and Tau Ceti's `TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`
differentiates such a product at a zero of its second factor. So the linearization of `σ` is
surjective exactly when the ambient one has range `V (b x)`
(`TauCeti.HasLocalContMDiffSubbundleFrames.surjective_sectionLinearization_iff_range_eq`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013), Lemma
  10.32, the local frame criterion for subbundles.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.HasLocalContMDiffSubbundleFrames

section Operations

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  {ι ι' : Type*} {V W : Π x, Submodule 𝕜' (E x)}

/-- `C^n` local frames indexed by `ι` give `C^n` local frames indexed by any type equivalent
to `ι`. -/
theorem of_equiv (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (e : ι ≃ ι') : HasLocalContMDiffSubbundleFrames IB n F ι' V :=
    hasLocalContMDiffSubbundleFrames_iff.mpr fun x ↦ by
  obtain ⟨U, hU, hx, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hV x
  exact ⟨U, hU, hx, X ∘ e.symm, hX.comp_equiv e.symm, fun i ↦ hXs _⟩

/-- **The sum of two smooth subbundles meeting in `0`.** If the families of subspaces `V` and
`W` of the fibres of `E` have `C^n` local frames indexed by `ι` and `ι'`, and `V x` and `W x`
meet only in `0` for every `x`, then `V ⊔ W` has `C^n` local frames indexed by `ι ⊕ ι'`: a frame
of `V` followed by a frame of `W`. -/
theorem sup (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (hW : HasLocalContMDiffSubbundleFrames IB n F ι' W) (hVW : ∀ x, Disjoint (V x) (W x)) :
    HasLocalContMDiffSubbundleFrames IB n F (ι ⊕ ι') fun x ↦ V x ⊔ W x :=
    hasLocalContMDiffSubbundleFrames_iff.mpr fun x ↦ by
  obtain ⟨U, hU, hx, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hV x
  obtain ⟨U', hU', hx', Y, hY, hYs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hW x
  refine ⟨U ∩ U', hU.inter hU', ⟨hx, hx'⟩, Sum.elim X Y,
    ⟨fun i ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩, fun i ↦ ?_⟩
  · cases i with
    | inl i => exact (hX.continuousOn i).mono inter_subset_left
    | inr i => exact (hY.continuousOn i).mono inter_subset_right
  · -- `LinearIndependent.sum_type` needs an additive group; over a field it comes for free.
    let := Module.addCommMonoidToAddCommGroup 𝕜' (M := E y)
    have h := (hX.linearIndependent hy.1).sum_type (hY.linearIndependent hy.2)
      (by rw [hX.span_eq hy.1, hY.span_eq hy.2]; exact hVW y)
    convert h using 1
    ext (i | i) <;> rfl
  · have h : (range fun i ↦ Sum.elim X Y i y) = range (X · y) ∪ range (Y · y) := by
      rw [← Sum.elim_range]
      congr 1
      ext (i | i) <;> rfl
    rw [h, Submodule.span_union, hX.span_eq hy.1, hY.span_eq hy.2]
  · cases i with
    | inl i => exact (hXs i).mono inter_subset_left
    | inr i => exact (hYs i).mono inter_subset_right

/-- **The sum of two smooth subbundles meeting in `0`, with frames indexed by `Fin`.** If `V`
and `W` have `C^n` local frames of sizes `r` and `s`, and `V x` and `W x` meet only in `0` for
every `x`, then `V ⊔ W` has `C^n` local frames of size `r + s`. -/
theorem sup_fin {r s : ℕ} (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hW : HasLocalContMDiffSubbundleFrames IB n F (Fin s) W) (hVW : ∀ x, Disjoint (V x) (W x)) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin (r + s)) fun x ↦ V x ⊔ W x :=
  (hV.sup hW hVW).of_equiv finSumFinEquiv

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₂ : B → Type*}
  [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜' (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]

/-- **The image of a smooth subbundle under a smooth bundle map.** Let `P x : E x → E₂ x` be
linear maps such that `p ↦ ⟨p.proj, P p.proj p.snd⟩` is a `C^n` map of total spaces, and `V` a
family of subspaces of the fibres of `E` with `C^n` local frames indexed by `ι`, on which every
`P x` is injective. Then the images `(V x).map (P x)` have `C^n` local frames indexed by `ι`: the
images of the frames of `V`. -/
theorem map {P : Π x, E x →ₗ[𝕜'] E₂ x}
    (hP : ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F E ↦ (⟨p.proj, P p.proj p.snd⟩ : TotalSpace F₂ E₂)))
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (hPV : ∀ x, Disjoint (V x) (LinearMap.ker (P x))) :
    HasLocalContMDiffSubbundleFrames IB n F₂ ι fun x ↦ (V x).map (P x) :=
    hasLocalContMDiffSubbundleFrames_iff.mpr fun x ↦ by
  obtain ⟨U, hU, hx, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hV x
  have hY (i : ι) : CMDiff[U] n (T% (fun y ↦ P y (X i y))) := hP.comp_contMDiffOn (hXs i)
  refine ⟨U, hU, hx, fun i y ↦ P y (X i y),
    ⟨fun i ↦ (hY i).continuousOn, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩, hY⟩
  · -- `LinearIndependent.map` needs additive groups; over a field they come for free.
    let := Module.addCommMonoidToAddCommGroup 𝕜' (M := E y)
    let := Module.addCommMonoidToAddCommGroup 𝕜' (M := E₂ y)
    exact (hX.linearIndependent hy).map (by rw [hX.span_eq hy]; exact hPV y)
  · rw [← hX.span_eq hy, Submodule.map_span, ← range_comp]
    rfl

end Operations

section IsCompl

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB]
  {ι ι' : Type*} [Finite ι] [Finite ι'] {V W : Π x, Submodule 𝕜 (E x)}

/-- **Projecting onto a smooth subbundle along a complementary one is smooth, in `E`.** If `V`
and `W` have `C^n` local frames and are complementary in every fibre of a `C^n` vector bundle
`E`, the projection of `E` onto `V` along `W` is a `C^n` map from the total space of `E` to
itself. This is Tau Ceti's
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_of_isCompl`
followed by the inclusion of `V` into `E`. -/
theorem contMDiff_totalSpace_projection_of_isCompl
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (hW : HasLocalContMDiffSubbundleFrames IB n F ι' W) (hVW : ∀ x, IsCompl (V x) (W x)) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun w : TotalSpace F E ↦
        (⟨w.proj, (V w.proj).projection (W w.proj) (hVW w.proj) w.snd⟩ : TotalSpace F E)) := by
  have := Fintype.ofFinite ι
  let := subbundleTopology F (F' := ι → 𝕜) V
  let := hV.fiberBundle
  exact hV.contMDiff_totalSpace_inclusion.comp
    (hV.contMDiff_totalSpace_projectionOnto_of_isCompl hW hVW)

end IsCompl

section ComapSubtype

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [IsRCLikeNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, Module 𝕜' (E x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [VectorBundle 𝕜' F E] [ContMDiffVectorBundle n F E IB]
  {ι ι' : Type*} [Fintype ι] {V W : Π x, Submodule 𝕜' (E x)}

open Classical in
/-- **A smooth subbundle read inside a larger smooth subbundle.** Let `W` and `V` be families of
`𝕜'`-subspaces of the fibres of a `C^n` vector bundle `E` with `C^n` local frames, indexed by `ι`
(finite) and `ι'`, with `V x ≤ W x` for every `x`. Then the subspaces `V x`, read in `W x`, have
`C^n` local frames indexed by `ι'` in the bundle `W`, with its structures `hW.fiberBundle`: a
local frame of `V` is a local frame of them. -/
theorem comap_subtype (hW : HasLocalContMDiffSubbundleFrames IB n F ι W)
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι' V) (hVW : ∀ x, V x ≤ W x) :
    letI := subbundleTopology F (F' := ι → 𝕜') W
    letI := hW.fiberBundle
    HasLocalContMDiffSubbundleFrames IB n (ι → 𝕜') ι' (E := fun x ↦ W x)
      fun x ↦ (V x).comap (W x).subtype := by
  let := subbundleTopology F (F' := ι → 𝕜') W
  let := hW.fiberBundle
  refine hasLocalContMDiffSubbundleFrames_iff.2 fun x ↦ ?_
  obtain ⟨U, hU, hx, Y, hY, hYs⟩ := hasLocalContMDiffSubbundleFrames_iff.1 hV x
  -- The frame of `V`, read in `W`; it is zero where it leaves `V`.
  let Z (i) (y : B) : W y := if hy : Y i y ∈ V y then ⟨Y i y, hVW y hy⟩ else 0
  have hZ {y : B} (hy : y ∈ U) (i) : (Z i y : E y) = Y i y :=
    congrArg Subtype.val (dite_eq_left (hY.apply_mem i hy))
  have hsmooth (i) : ContMDiffOn IB (IB.prod 𝓘(𝕜, ι → 𝕜')) n
      (fun y ↦ TotalSpace.mk' (ι → 𝕜') (E := fun x ↦ W x) y (Z i y)) U :=
    hW.contMDiffOn_totalSpace_mk (b := id) (w := fun y ↦ (Z i y : E y)) le_rfl
      ((hYs i).congr fun y hy ↦ by simp only [hZ hy i, id]) fun y ↦ (Z i y).property
  have hbasis {y : B} (hy : y ∈ U) : LinearIndependent 𝕜' (Z · y) ∧
      Submodule.span 𝕜' (range (Z · y)) = (V y).comap (W y).subtype := by
    -- Both sides are compared through the injective inclusion of `W y` into `E y`.
    let := Module.addCommMonoidToAddCommGroup 𝕜' (M := E y)
    have hLz : (W y).subtype ∘ (Z · y) = (Y · y) := funext (hZ hy)
    refine ⟨LinearIndependent.of_comp (W y).subtype (hLz ▸ hY.linearIndependent hy),
      Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_⟩
    rw [Submodule.map_span, ← range_comp, hLz, hY.span_eq hy, Submodule.map_comap_subtype,
      inf_eq_right.2 (hVW y)]
  exact ⟨U, hU, hx, Z, ⟨fun i ↦ (hsmooth i).continuousOn, fun hy ↦ (hbasis hy).1,
    fun hy ↦ (hbasis hy).2⟩, hsmooth⟩

end ComapSubtype

section Linearization

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [IsRCLikeNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜' F E] [VectorBundle 𝕜 F E]
  {ι : Type*} [Fintype ι] {V : Π x, Submodule 𝕜' (E x)}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {b : M → B}

/-- **The linearization of a section of a smooth subbundle, read in the ambient bundle.** Let `V`
be a family of `𝕜'`-subspaces of the fibres of `E` with `C^n` local frames, with the structures
`hV.fiberBundle` and `hV.vectorBundle`. Let `σ` be a section of `V` along a map `b` continuous at
`x`, vanishing at `x`, whose fibre coordinate in the preferred trivialization of `V` at `b x` is
differentiable at `x`. Then the linearization at `x` of `σ`, read as a section of `E`, is the
linearization of `σ` followed by the inclusion of `V (b x)` into `E (b x)`. -/
theorem sectionLinearization_coe_of_eq_zero (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    {σ : ∀ y, V (b y)} {x : M} (hb : ContinuousAt b x) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    MDifferentiableAt IM 𝓘(𝕜, ι → 𝕜')
        (fun y ↦ (trivializationAt (ι → 𝕜') (fun z ↦ V z) (b x) ⟨b y, σ y⟩).2) x →
      σ x = 0 →
      sectionLinearization (F := F) IM b (fun y ↦ (σ y : E (b y))) x =
        ((V (b x)).subtypeL.restrictScalars 𝕜).comp
          (sectionLinearization (F := ι → 𝕜') (E := fun z ↦ V z) IM b σ x) := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  intro hσ hσx
  set eV := trivializationAt (ι → 𝕜') (fun z ↦ V z) (b x)
  set eE := trivializationAt F E (b x)
  have hxV : b x ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b x)
  have hxE : b x ∈ eE.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b x)
  -- The preferred trivialization of `V` at `b x` is that of a `C^n` local frame `Y` on `U`.
  obtain ⟨U, hU, Y, hY, hYn, hYe⟩ := (mem_trivializationAtlas_fiberBundle_iff hV eV).mp
    (FiberBundle.trivialization_mem_atlas (ι → 𝕜') (fun z ↦ V z) (b x))
  have hxU : b x ∈ U := by
    rw [← IsSubbundleFrameOn.trivialization_baseSet hY hU, hYe]
    exact hxV
  -- The frame read in `eE`, as a family of `𝕜`-linear operators, is continuous at `x`, and
  -- applied to the coordinates of `σ` in `eV` it gives the coordinates of `σ` in `eE`.
  let A : M → (ι → 𝕜') →L[𝕜] F := fun y ↦
    (IsSubbundleFrameOn.trivOperator 𝕜' F Y (b x) (b y)).restrictScalars 𝕜
  have hA : ContinuousAt A x :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι → 𝕜') F 𝕜 𝕜).continuous.continuousAt.comp
      ((IsSubbundleFrameOn.continuousAt_trivOperator fun i ↦
        ((hYn i).continuousOn.continuousAt (hU.mem_nhds hxU))).comp hb)
  have hcoord (y : M) (hy : b y ∈ U ∩ eE.baseSet) (v : V (b y)) :
      A y (eV ⟨b y, v⟩).2 = (eE ⟨b y, (v : E (b y))⟩).2 := by
    rw [← hYe, IsSubbundleFrameOn.trivialization_apply hY hU (p := ⟨b y, v⟩) hy.1]
    simp only [A, ContinuousLinearMap.coe_restrictScalars']
    rw [IsSubbundleFrameOn.trivOperator_apply hy.2, ← hY.coe_basis_equivFun_symm hy.1,
      LinearEquiv.symm_apply_apply]
  have hσ0 : (eV ⟨b x, σ x⟩).2 = 0 := (eV.snd_apply_eq_zero_iff 𝕜' hxV).2 hσx
  rw [sectionLinearization_def, sectionLinearization_def,
    mvfderiv_eq_comp_of_eventuallyEq_clm_apply
      (Filter.eventually_of_mem (hb.preimage_mem_nhds ((hU.inter eE.open_baseSet).mem_nhds
        ⟨hxU, hxE⟩)) fun y hy ↦ hcoord y hy (σ y)) hA hσ hσ0]
  -- At `b x`, the frame read in `eE` and sent back by `eE` is the inclusion of `V (b x)`.
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Submodule.subtypeL_apply]
  rw [Trivialization.symmL_apply _ hxE, Trivialization.symmL_apply _ hxV]
  generalize mvfderiv IM (fun y ↦ (eV ⟨b y, σ y⟩).2) x w = d
  obtain ⟨v, rfl⟩ : ∃ v, (eV ⟨b x, v⟩).2 = d :=
    ⟨_, congrArg Prod.snd (eV.apply_mk_symm hxV d)⟩
  rw [eV.symm_apply_apply_mk hxV, hcoord x ⟨hxU, hxE⟩, eE.symm_apply_apply_mk hxE]

/-- **Surjectivity of the linearization of a section of a smooth subbundle, read in the ambient
bundle.** Under the hypotheses of `sectionLinearization_coe_of_eq_zero`, the linearization of `σ`
at `x` is surjective exactly when the range of the linearization of `σ` read as a section of `E`
is the fibre `V (b x)`. -/
theorem surjective_sectionLinearization_iff_range_eq
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V) {σ : ∀ y, V (b y)} {x : M}
    (hb : ContinuousAt b x) :
    letI := subbundleTopology F (F' := ι → 𝕜') V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
    MDifferentiableAt IM 𝓘(𝕜, ι → 𝕜')
        (fun y ↦ (trivializationAt (ι → 𝕜') (fun z ↦ V z) (b x) ⟨b y, σ y⟩).2) x →
      σ x = 0 →
      (Function.Surjective
          (sectionLinearization (F := ι → 𝕜') (E := fun z ↦ V z) IM b σ x) ↔
        (sectionLinearization (F := F) IM b (fun y ↦ (σ y : E (b y))) x).range =
          (V (b x)).restrictScalars 𝕜) := by
  let := subbundleTopology F (F' := ι → 𝕜') V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := VectorBundle.restrictScalars 𝕜 𝕜' (ι → 𝕜') fun x ↦ V x
  intro hσ hσx
  rw [hV.sectionLinearization_coe_of_eq_zero hb hσ hσx, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, ← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  have hV' : (V (b x)).restrictScalars 𝕜 =
      Submodule.map ((V (b x)).subtypeL.restrictScalars 𝕜 : V (b x) →ₗ[𝕜] E (b x)) ⊤ := by
    ext v
    simp
  rw [hV', (Submodule.map_injective_of_injective Subtype.val_injective).eq_iff]

end Linearization

end TauCeti.HasLocalContMDiffSubbundleFrames

end

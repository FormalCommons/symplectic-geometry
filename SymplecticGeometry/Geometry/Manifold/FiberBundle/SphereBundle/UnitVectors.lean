/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Smale
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Sphere
public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import SymplecticGeometry.Geometry.Manifold.FiberBundle.ChangeModelFiber
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The unit vectors of a rank-three bundle as an `S²`-bundle

Let `V` be a real vector bundle over `B` with inner products on its fibres. Its unit vectors
`{p : TotalSpace F V // ‖p.snd‖ = 1}` lie over `B` by `p ↦ p.val.proj`. A linear
trivialization `e` of `V`, followed by normalization, restricts to a trivialization
`e.unitVectors hnorm` of the unit vectors with fibre the unit sphere of `F`; this is Tau Ceti's
`Bundle.Trivialization.sphereBundle`, read on the subtype instead of the set
`TauCeti.sphereBundle F V` (`TauCeti.unitVectorsHomeomorphSphereBundle`). When `e` is an isometry
on the fibres the normalization does nothing, so `e.unitVectors hnorm` reads a unit vector in `e`
(`Bundle.Trivialization.coe_unitVectors_apply_snd`), and the coordinate change of two such
trivializations is the restriction of their linear coordinate change
(`Bundle.Trivialization.coe_coordChange_unitVectors`).

For a smooth Riemannian bundle over a boundaryless finite-dimensional manifold, with model fibre
`F` of dimension `d + 1`, the unit vectors carry Tau Ceti's smooth structure as a regular level
set (`TauCeti.sphereBundleChartedSpace`), and `e.unitVectors hnorm` is then smooth with smooth
inverse for every smooth `e` that is an isometry on the fibres
(`Bundle.Trivialization.isContMDiff_unitVectors`).

In rank three, following the charts `trivializationAt ℝ³ V b` by the inverse of
`SymplecticGeometry.roundSphereDiffeomorph` gives an atlas
`SymplecticGeometry.Bundle.unitVectorsAtlas` of the unit vectors with fibre the Riemann sphere
`OnePoint ℂ`. When those charts are isometries on the fibres, the atlas is smooth
(`SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas`); when moreover their coordinate
changes have determinant one, they are rotations, and the atlas has structure group
`SymplecticGeometry.diffPlus`
(`SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas`), since a rotation restricted to
the round sphere is orientation preserving
(`SymplecticGeometry.range_specialOrthogonalToDiffSphere_le_roundDiffPlus`) and conjugation by
`roundSphereDiffeomorph` carries `diffPlus` onto the orientation-preserving diffeomorphisms of the
round sphere (`SymplecticGeometry.map_diffPlus_diffCongr`). The hypotheses are on the charts
`trivializationAt`, so that the atlas applies to any bundle whose charts are isometric rotations,
such as a bundle built from a cocycle of rotations and its pull-backs.

## Main definitions

* `Bundle.Trivialization.unitVectors`: the trivialization of the unit vectors given by a linear
  trivialization of `V`.
* `SymplecticGeometry.Bundle.unitVectorsAtlas`: the atlas with fibre `OnePoint ℂ` of the unit
  vectors of a rank-three bundle.

## Main results

* `IsContMDiffRiemannianBundle.continuous_norm_snd`: the fibre norm of a `C^n` Riemannian bundle
  is continuous, by Tau Ceti's `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`.
* `Bundle.Trivialization.isContMDiff_unitVectors`: smoothness of `e.unitVectors hnorm` for an
  isometric smooth `e`.
* `SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas`: the atlas is smooth.
* `SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas`: under the determinant
  condition, it has structure group `diffPlus`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9 (the flat sphere bundle, which this atlas serves).
* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §12 (sphere
  bundles of Euclidean vector bundles and their structure group).
-/

public section

open Bundle Metric Module Set TauCeti
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable {B : Type u} {F : Type*} {V : B → Type u} [∀ b, NormedAddCommGroup (V b)]
  [TopologicalSpace (TotalSpace F V)]

/-- The unit vectors of `V`, `{p : TotalSpace F V // ‖p.snd‖ = 1}`, are Tau Ceti's sphere bundle
`TauCeti.sphereBundle F V`. -/
noncomputable def unitVectorsHomeomorphSphereBundle :
    {p : TotalSpace F V // ‖p.snd‖ = 1} ≃ₜ TauCeti.sphereBundle F V :=
  Homeomorph.setCongr (s := {p : TotalSpace F V | ‖p.snd‖ = 1}) (by ext; simp)

@[simp]
theorem coe_unitVectorsHomeomorphSphereBundle
    (p : {p : TotalSpace F V // ‖p.snd‖ = 1}) :
    (unitVectorsHomeomorphSphereBundle p : TotalSpace F V) = p.val :=
  (rfl)

@[simp]
theorem coe_unitVectorsHomeomorphSphereBundle_symm (p : TauCeti.sphereBundle F V) :
    (unitVectorsHomeomorphSphereBundle.symm p).val = (p : TotalSpace F V) :=
  (rfl)

end TauCeti

namespace Bundle.Trivialization

variable {B : Type u} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type u} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (e : Trivialization F (π F V)) [e.IsLinear ℝ]
  (hnorm : Continuous fun v : TotalSpace F V ↦ ‖v.snd‖)

/-- The trivialization of the unit vectors `{p : TotalSpace F V // ‖p.snd‖ = 1}` over `B`
given by a linear trivialization `e` of `V`, with fibre the unit sphere of `F`: Tau Ceti's
`Bundle.Trivialization.sphereBundle`, which reads a unit vector in `e` and normalizes it. -/
noncomputable def unitVectors :
    Trivialization (sphere (0 : F) 1)
      fun p : {p : TotalSpace F V // ‖p.snd‖ = 1} ↦ p.val.proj :=
  let t := (e.sphereBundle hnorm).compHomeomorph unitVectorsHomeomorphSphereBundle
  { toOpenPartialHomeomorph := t.toOpenPartialHomeomorph
    baseSet := t.baseSet
    open_baseSet := t.open_baseSet
    source_eq := by rw [t.source_eq]; ext p; simp [t]
    target_eq := t.target_eq
    proj_toFun p hp := by rw [t.proj_toFun p hp]; simp }

@[simp]
theorem unitVectors_baseSet : (e.unitVectors hnorm).baseSet = e.baseSet :=
  e.sphereBundle_baseSet hnorm

@[simp]
theorem unitVectors_source :
    (e.unitVectors hnorm).source =
      (fun p : {p : TotalSpace F V // ‖p.snd‖ = 1} ↦ p.val.proj) ⁻¹' e.baseSet := by
  rw [Trivialization.source_eq, unitVectors_baseSet]

@[simp]
theorem unitVectors_target : (e.unitVectors hnorm).target = e.baseSet ×ˢ univ := by
  rw [Trivialization.target_eq, unitVectors_baseSet]

/-- The trivialization `e.unitVectors hnorm` is Tau Ceti's `e.sphereBundle hnorm`. -/
theorem unitVectors_apply (p : {p : TotalSpace F V // ‖p.snd‖ = 1}) :
    e.unitVectors hnorm p = e.sphereBundle hnorm (unitVectorsHomeomorphSphereBundle p) :=
  (rfl)

/-- The inverse of `e.unitVectors hnorm` is that of Tau Ceti's `e.sphereBundle hnorm`. -/
theorem unitVectors_symm_apply (q : B × sphere (0 : F) 1) :
    (e.unitVectors hnorm).toOpenPartialHomeomorph.symm q =
      unitVectorsHomeomorphSphereBundle.symm
        ((e.sphereBundle hnorm).toOpenPartialHomeomorph.symm q) :=
  (rfl)

/-- Over its base set, the trivialization `e.unitVectors hnorm` reads a unit vector `p` in `e`
and normalizes it; when `e` sends `p` to a unit vector, it reads `p` in `e`. -/
theorem coe_unitVectors_apply_snd {p : {p : TotalSpace F V // ‖p.snd‖ = 1}}
    (hp : p.val.proj ∈ e.baseSet) (h : ‖(e p.val).2‖ = 1) :
    ((e.unitVectors hnorm p).2 : F) = (e p.val).2 := by
  rw [unitVectors_apply, e.coe_sphereBundle_apply_snd hnorm (by simpa using hp),
    coe_unitVectorsHomeomorphSphereBundle, NormedSpace.normalize_eq_self_of_norm_eq_one h]

/-- Over its base set, the inverse of `e.unitVectors hnorm` is the inverse of `e` followed by
normalization; at a point that `e` sends to a unit vector, it is the inverse of `e`. -/
theorem coe_unitVectors_symm_apply {b : B} (hb : b ∈ e.baseSet) (w : sphere (0 : F) 1)
    (h : ‖e.symm b w‖ = 1) :
    ((e.unitVectors hnorm).toOpenPartialHomeomorph.symm (b, w) : TotalSpace F V) =
      ⟨b, e.symm b w⟩ := by
  rw [unitVectors_symm_apply, coe_unitVectorsHomeomorphSphereBundle_symm,
    e.coe_sphereBundle_symm_apply hnorm hb, NormedSpace.normalize_eq_self_of_norm_eq_one h]

omit [NormedSpace ℝ F] [∀ b, NormedSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
  [e.IsLinear ℝ] in
variable {e} in
/-- If a trivialization `e` of `V` is an isometry on the fibres over its base set, so is its
inverse. -/
theorem norm_symm_apply_of_forall_norm_eq
    (he : ∀ p : TotalSpace F V, p.proj ∈ e.baseSet → ‖(e p).2‖ = ‖p.snd‖) {b : B}
    (hb : b ∈ e.baseSet) (v : F) : ‖e.symm b v‖ = ‖v‖ := by
  have h := he ⟨b, e.symm b v⟩ hb
  rwa [e.apply_mk_symm hb, eq_comm] at h

variable {e} in
/-- For two linear trivializations `e`, `e'` of `V` that are isometries on the fibres, the
coordinate change of `e.unitVectors hnorm` and `e'.unitVectors hnorm` over a point `x` of both
base sets is the restriction to the unit sphere of the linear coordinate change of `e` and
`e'`. -/
theorem coe_coordChange_unitVectors {e' : Trivialization F (π F V)} [e'.IsLinear ℝ]
    (he : ∀ p : TotalSpace F V, p.proj ∈ e.baseSet → ‖(e p).2‖ = ‖p.snd‖)
    (he' : ∀ p : TotalSpace F V, p.proj ∈ e'.baseSet → ‖(e' p).2‖ = ‖p.snd‖) {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (w : sphere (0 : F) 1) :
    ((e.unitVectors hnorm).coordChange (e'.unitVectors hnorm) x w : F) =
      e.coordChangeL ℝ e' x w := by
  have h1 : ‖e.symm x w‖ = 1 := by
    rw [norm_symm_apply_of_forall_norm_eq he hx, norm_eq_of_mem_sphere w]
  set p := (e.unitVectors hnorm).toOpenPartialHomeomorph.symm (x, w)
  have hp : p.val = ⟨x, e.symm x w⟩ := e.coe_unitVectors_symm_apply hnorm hx w h1
  have hp' : p.val.proj ∈ e'.baseSet := by rw [hp]; exact hx'
  rw [coordChange, e'.coe_unitVectors_apply_snd hnorm hp' (by rw [he' _ hp', p.property]), hp,
    e.coordChangeL_apply e' ⟨hx, hx'⟩]

end Bundle.Trivialization

/-! ### Smoothness for trivializations that are isometries on the fibres -/

/-- In a `C^n` Riemannian bundle the fibre norm is a continuous function on the total space. -/
theorem IsContMDiffRiemannianBundle.continuous_norm_snd {EB HB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] (I : ModelWithCorners ℝ EB HB) {n : ℕ∞ω}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : B → Type*) [∀ b, NormedAddCommGroup (V b)]
    [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I n F V] :
    Continuous fun v : TotalSpace F V ↦ ‖v.snd‖ :=
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n) (F := F)
    (V := V)
  continuous_norm_bundle F V

namespace Bundle.Trivialization

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [I.Boundaryless]
  {B : Type u} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} [Fact (finrank ℝ F = d + 1)]
  {V : B → Type u} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (hnorm : Continuous fun v : TotalSpace F V ↦ ‖v.snd‖)

variable (I) in
/-- A smooth trivialization `e` of `V` that is an isometry on the fibres over its base set gives a
smooth trivialization `e.unitVectors hnorm` of the unit vectors, with smooth inverse, for their
smooth structure as a regular level set (`TauCeti.sphereBundleChartedSpace`). -/
theorem isContMDiff_unitVectors
    (he : ∀ p : TotalSpace F V, p.proj ∈ e.baseSet → ‖(e p).2‖ = ‖p.snd‖) :
    let := sphereBundleChartedSpace (F := F) (V := V)
      (contMDiff_const (I := I) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
    (e.unitVectors hnorm).IsContMDiff ∞ I (𝓡 d)
      𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) := by
  let := sphereBundleChartedSpace (F := F) (V := V)
    (contMDiff_const (I := I) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
  have hemb := isSmoothEmbedding_coe_sphereBundle (F := F) (V := V)
    (contMDiff_const (I := I) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
  have hval : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F)) ∞
      (Subtype.val : {p : TotalSpace F V // ‖p.snd‖ = 1} → TotalSpace F V) :=
    hemb.contMDiff
  refine ⟨?_, ?_⟩
  · -- On its source the trivialization reads `p ↦ (p.proj, (e p).2)`.
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I ∞
        (fun p : {p : TotalSpace F V // ‖p.snd‖ = 1} ↦ p.val.proj)
        (e.unitVectors hnorm).source :=
      ((Bundle.contMDiff_proj (IB := I) (F := F) V).comp hval).contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, F) ∞
        (fun p : {p : TotalSpace F V // ‖p.snd‖ = 1} ↦ (e p.val).2)
        (e.unitVectors hnorm).source :=
      contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp hval.contMDiffOn fun p hp ↦
        e.mem_source.2 (by simpa using hp))
    refine (h1.prodMk (ContMDiffOn.of_coe_sphere (f := fun p ↦ (e.unitVectors hnorm p).2)
      (h2.congr fun p hp ↦ ?_))).congr fun p hp ↦ ?_
    · have hp' : p.val.proj ∈ e.baseSet := by simpa using hp
      exact e.coe_unitVectors_apply_snd hnorm hp' (by rw [he _ hp', p.property])
    · exact Prod.ext ((e.unitVectors hnorm).coe_fst hp) rfl
  · -- On its target the inverse reads `(b, w) ↦ e.symm (b, w)`.
    rw [hemb.contMDiffOn_iff_comp]
    have hs : ContMDiffOn (I.prod (𝓡 d)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : B × sphere (0 : F) 1 ↦ e.toOpenPartialHomeomorph.symm (q.1, (q.2 : F)))
        (e.unitVectors hnorm).target :=
      e.contMDiffOn_symm.comp
        (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffOn
        fun q hq ↦ e.mk_mem_target.2 (by simpa using hq)
    refine hs.congr fun q hq ↦ ?_
    have hb : q.1 ∈ e.baseSet := by simpa using hq
    have h1 : ‖e.symm q.1 q.2‖ = 1 := by
      rw [norm_symm_apply_of_forall_norm_eq he hb, norm_eq_of_mem_sphere q.2]
    rw [Function.comp_apply, e.coe_unitVectors_symm_apply hnorm hb q.2 h1, e.mk_symm hb]

end Bundle.Trivialization

/-! ### The atlas with fibre the Riemann sphere -/

namespace SymplecticGeometry.Bundle

open Bundle.Trivialization Matrix

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type u} [TopologicalSpace B] [ChartedSpace HB B]
  (V : B → Type u) [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) V]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 3)) V]

variable (I) in
/-- The atlas with fibre the Riemann sphere `OnePoint ℂ` of the projection of the unit vectors
`{p : TotalSpace ℝ³ V // ‖p.snd‖ = 1}` of a rank-three Riemannian bundle `V`: its chart at
`b` is the trivialization `trivializationAt ℝ³ V b` restricted to unit vectors
(`Bundle.Trivialization.unitVectors`), followed on the fibre by the inverse of
`roundSphereDiffeomorph`. -/
noncomputable def unitVectorsAtlas :
    MapFiber.Atlas (OnePoint ℂ)
      fun p : {p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V // ‖p.snd‖ = 1} ↦
        p.val.proj where
  trivAt b := ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).unitVectors
    (IsContMDiffRiemannianBundle.continuous_norm_snd I (n := ∞) _ V)).transFiberHomeomorph
      roundSphereDiffeomorph.symm.toHomeomorph
  mem_baseSet_trivAt b := by simpa using mem_baseSet_trivializationAt _ V b

/-- The chart of `unitVectorsAtlas I V` at `b`, for any proof `hnorm` that the fibre norm is
continuous. -/
theorem unitVectorsAtlas_trivAt
    (hnorm : Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin 3)) V ↦ ‖v.snd‖) (b : B) :
    (unitVectorsAtlas I V).trivAt b =
      ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).unitVectors hnorm).transFiberHomeomorph
        roundSphereDiffeomorph.symm.toHomeomorph :=
  (rfl)

/-- If the trivializations `trivializationAt ℝ³ V b` are isometries on the fibres and their
coordinate changes have determinant one, so that these are rotations, the atlas
`unitVectorsAtlas I V` has structure group `diffPlus`: read on the Riemann sphere through
`roundSphereDiffeomorph`, a rotation of `ℝ³` restricted to the unit sphere preserves the
orientation. -/
theorem hasStructureGroup_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (hdet : ∀ b b' x, x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1) :
    (unitVectorsAtlas I V).HasStructureGroup diffPlus := by
  have hnorm :=
    IsContMDiffRiemannianBundle.continuous_norm_snd I (n := ∞) (EuclideanSpace ℝ (Fin 3)) V
  rw [MapFiber.Atlas.hasStructureGroup_iff]
  intro b b' x hx hx'
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) V b
  set e' := trivializationAt (EuclideanSpace ℝ (Fin 3)) V b'
  rw [unitVectorsAtlas_trivAt V hnorm, transFiberHomeomorph_baseSet, unitVectors_baseSet] at hx
  rw [unitVectorsAtlas_trivAt V hnorm, transFiberHomeomorph_baseSet, unitVectors_baseSet] at hx'
  -- The linear coordinate change `L` of `e` and `e'` over `x` is an isometry of determinant one.
  set L := e.coordChangeL ℝ e' x
  have hL (v : EuclideanSpace ℝ (Fin 3)) : ‖L v‖ = ‖v‖ := by
    rw [e.coordChangeL_apply e' ⟨hx, hx'⟩, hV b' ⟨x, e.symm x v⟩ hx',
      norm_symm_apply_of_forall_norm_eq (hV b) hx]
  let Li : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { L.toLinearEquiv with norm_map' := hL }
  have hA : (UnitaryGroup.ofLinearIsometryEquiv Li : Matrix (Fin 3) (Fin 3) ℝ) ∈
      specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.2 ⟨(UnitaryGroup.ofLinearIsometryEquiv Li).property, by
      rw [← UnitaryGroup.det_toLinearIsometryEquiv,
        UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]
      exact hdet b b' x hx hx'⟩
  -- Its restriction to the sphere is the conjugate by `roundSphereDiffeomorph` of an element `φ`
  -- of `diffPlus`.
  obtain ⟨φ, hφ, hφR⟩ : specialOrthogonalToDiffSphere 2 ∞ ⟨_, hA⟩ ∈
      diffPlus.map (Diffeomorph.diffCongr roundSphereDiffeomorph).toMonoidHom :=
    map_diffPlus_diffCongr ▸ range_specialOrthogonalToDiffSphere_le_roundDiffPlus ⟨_, rfl⟩
  refine ⟨φ, hφ, funext fun z ↦ ?_⟩
  have hR := DFunLike.congr_fun hφR (roundSphereDiffeomorph z)
  rw [MulEquiv.coe_toMonoidHom, Diffeomorph.diffCongr_apply_apply,
    Diffeomorph.symm_apply_apply] at hR
  rw [← roundSphereDiffeomorph.symm_apply_apply (φ z), hR, coordChange,
    unitVectorsAtlas_trivAt V hnorm, unitVectorsAtlas_trivAt V hnorm,
    transFiberHomeomorph_symm_apply, transFiberHomeomorph_apply]
  refine congrArg roundSphereDiffeomorph.symm (Subtype.ext ?_)
  have hO : specialOrthogonalGroup.toOrthogonalGroup ⟨_, hA⟩ =
      UnitaryGroup.ofLinearIsometryEquiv Li :=
    Subtype.ext (specialOrthogonalGroup.coe_toOrthogonalGroup _)
  rw [specialOrthogonalToDiffSphere_apply, coe_orthogonalToDiffSphere_apply, hO,
    UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]
  -- `Li` is `L` with its norm-preserving property, so `Li v` is `L v`.
  exact (e.coe_coordChange_unitVectors _ (hV b) (hV b') hx hx' (roundSphereDiffeomorph z)).symm

variable [FiniteDimensional ℝ EB] [I.Boundaryless] [IsManifold I ∞ B]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 3)) V I]

/-- If the trivializations `trivializationAt ℝ³ V b` are isometries on the fibres, the atlas
`unitVectorsAtlas I V` is smooth for the smooth structure of the unit vectors as a regular level
set (`TauCeti.sphereBundleChartedSpace`). -/
theorem isContMDiff_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖) :
    letI := sphereBundleChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := V)
      (contMDiff_const (I := I) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
    (unitVectorsAtlas I V).IsContMDiff ∞ I 𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EB × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) := by
  let := sphereBundleChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := V)
    (contMDiff_const (I := I) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
  have hnorm :=
    IsContMDiffRiemannianBundle.continuous_norm_snd I (n := ∞) (EuclideanSpace ℝ (Fin 3)) V
  refine MapFiber.Atlas.isContMDiff_iff_forall_isContMDiff_trivAt.2 fun b ↦ ?_
  rw [unitVectorsAtlas_trivAt V hnorm]
  exact ((trivializationAt _ V b).isContMDiff_unitVectors I _
    (hV b)).transFiberHomeomorph_toHomeomorph roundSphereDiffeomorph.symm

end SymplecticGeometry.Bundle

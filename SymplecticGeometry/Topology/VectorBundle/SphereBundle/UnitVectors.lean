/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial

import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Trivializations of the unit vectors of a vector bundle

Let `V` be a real vector bundle over `B` with model fibre `F` and a continuous fibre norm. Its unit
vectors `SymplecticGeometry.Bundle.UnitVectors F V`, the subtype
`{p : TotalSpace F V // ‖p.snd‖ = 1}` as a type of its own, lie over `B` by
`SymplecticGeometry.Bundle.UnitVectors.proj`; this type carries Tau Ceti's smooth structure
`TauCeti.sphereBundleChartedSpace` as an instance
(`Geometry/Manifold/FiberBundle/SphereBundle/UnitVectors.lean`). A linear
trivialization `e` of `V`, followed by normalization, gives Tau Ceti's trivialization
`e.sphereBundle hnorm` of the set `TauCeti.sphereBundle F V`, with fibre the unit sphere of `F`.
`Bundle.Trivialization.unitVectors` reads it on `UnitVectors F V`, along the homeomorphism
`SymplecticGeometry.Bundle.UnitVectors.homeomorphSphereBundle`, by Tau Ceti's
`Bundle.Trivialization.compHomeomorphOfEq`. The subtype and the set are not
definitionally equal in other modules, since Tau Ceti does not expose
`TauCeti.gaugeSphereBundle`.

The coordinate change of `e.unitVectors hnorm` and `e'.unitVectors hnorm` is the linear
coordinate change of `e` and `e'` followed by normalization
(`Bundle.Trivialization.coe_coordChange_unitVectors_eq_normalize`): the inverse of `e` and then
`e'` each normalize, and the positive scale of the first is cancelled by the second.
When `e` is an isometry on the fibres, the normalization does nothing: `e.unitVectors hnorm` reads
a unit vector in `e` (`Bundle.Trivialization.coe_unitVectors_apply_snd`), and the coordinate
change of two such trivializations is the restriction to the unit sphere of their linear
coordinate change (`Bundle.Trivialization.coe_coordChange_unitVectors`), which is then an
isometry (`Bundle.Trivialization.norm_coordChangeL_apply_of_forall_norm_eq`).

## Main definitions

* `SymplecticGeometry.Bundle.UnitVectors`: the unit vectors of `V`, with their constructor
  `SymplecticGeometry.Bundle.UnitVectors.mk`, their underlying vectors
  `SymplecticGeometry.Bundle.UnitVectors.val`, their topology, the embedding
  `SymplecticGeometry.Bundle.UnitVectors.isEmbedding_val` in the total space, and their
  projection `SymplecticGeometry.Bundle.UnitVectors.proj`.
* `SymplecticGeometry.Bundle.UnitVectors.normalizedSection`: the section `x ↦ ‖σ x‖⁻¹ • σ x` of
  the unit vectors given by a nowhere-zero section `σ` of a bundle with real normed fibres.
* `SymplecticGeometry.Bundle.UnitVectors.homeomorphSphereBundle`: the unit vectors are
  homeomorphic to `TauCeti.sphereBundle F V`.
* `Bundle.Trivialization.unitVectors`: the trivialization of the unit vectors given by a linear
  trivialization of `V`.

## Main results

* `Bundle.Trivialization.coe_coordChange_unitVectors_eq_normalize`: the coordinate change of
  the unit vectors is the normalization of `coordChangeL`.
* `Bundle.Trivialization.coe_coordChange_unitVectors`: for trivializations that are isometries on
  the fibres, the coordinate change of the unit vectors is the restriction of `coordChangeL`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §12 (sphere
  bundles of Euclidean vector bundles and their structure group).
-/

public section

open Bundle Metric Set TauCeti

universe u

namespace SymplecticGeometry.Bundle

variable {B : Type*} (F : Type*) (V : B → Type*) [∀ b, NormedAddCommGroup (V b)]

/-- The unit vectors `{p : TotalSpace F V // ‖p.snd‖ = 1}` of a vector bundle `V` with a fibre
norm, as a type of their own: with the topology of a subspace of the total space, and, for a smooth
Riemannian bundle, the smooth structure of a regular level set of the squared fibre norm
(`SphereBundle/UnitVectors.lean` in `Geometry/Manifold/FiberBundle`). -/
@[expose] def UnitVectors : Type _ :=
  {p : TotalSpace F V // ‖p.snd‖ = 1}

namespace UnitVectors

/-- The unit vectors carry the topology of a subspace of the total space. -/
noncomputable instance [TopologicalSpace (TotalSpace F V)] : TopologicalSpace (UnitVectors F V) :=
  inferInstanceAs (TopologicalSpace {p : TotalSpace F V // ‖p.snd‖ = 1})

variable {F V}

-- A projection whose argument has type `UnitVectors F V`: dot notation reads `p.val` as it, and
-- `simp` can rewrite through that term without unfolding `UnitVectors` to its subtype.
/-- The vector of the total space underlying a unit vector. -/
protected def val : UnitVectors F V → TotalSpace F V :=
  Subtype.val

/-- `UnitVectors.val` is the inclusion of the subtype of vectors of norm one. -/
theorem val_def : (UnitVectors.val : UnitVectors F V → TotalSpace F V) = Subtype.val :=
  (rfl)

/-- The unit vector given by a vector `p` of the total space of norm one. -/
def mk (p : TotalSpace F V) (hp : ‖p.snd‖ = 1) : UnitVectors F V :=
  ⟨p, hp⟩

/-- The vector underlying `UnitVectors.mk p hp` is `p`. -/
@[simp]
theorem val_mk (p : TotalSpace F V) (hp : ‖p.snd‖ = 1) : (mk p hp).val = p :=
  (rfl)

/-- Two unit vectors are equal if their underlying vectors are. -/
@[ext]
theorem ext {p q : UnitVectors F V} (h : p.val = q.val) : p = q :=
  Subtype.ext h

/-- A unit vector has norm one. -/
@[simp]
theorem norm_val (p : UnitVectors F V) : ‖p.val.snd‖ = 1 :=
  p.property

/-- A unit vector is `UnitVectors.mk` of its underlying vector. -/
@[simp]
theorem mk_val (p : UnitVectors F V) : mk p.val p.norm_val = p :=
  (rfl)

/-- A property holds for every unit vector if it holds for `UnitVectors.mk v hv` for each vector
`v` of norm one. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem induction_mk {motive : UnitVectors F V → Prop} (mk : ∀ v hv, motive (mk v hv))
    (p : UnitVectors F V) : motive p :=
  mk_val p ▸ mk _ _

/-- The projection of the unit vectors onto the base. -/
def proj (p : UnitVectors F V) : B :=
  p.val.proj

/-- The projection of a unit vector is the base point of the underlying vector. -/
theorem proj_def (p : UnitVectors F V) : proj p = p.val.proj :=
  (rfl)

/-- The base point of the underlying vector of a unit vector is its projection. -/
@[simp]
theorem proj_val (p : UnitVectors F V) : p.val.proj = p.proj :=
  (rfl)

/-- The projection of `UnitVectors.mk p hp` is the base point of `p`. -/
@[simp]
theorem proj_mk (p : TotalSpace F V) (hp : ‖p.snd‖ = 1) : proj (mk p hp) = p.proj :=
  (rfl)

section NormalizedSection

variable [∀ b, NormedSpace ℝ (V b)]

variable (F) in
/-- The section `x ↦ ‖σ x‖⁻¹ • σ x` of the unit vectors of `V` given by a nowhere-zero section
`σ` of `V`. -/
noncomputable def normalizedSection (σ : ∀ x, V x) (hσ : ∀ x, σ x ≠ 0) (x : B) :
    UnitVectors F V :=
  mk ⟨x, ‖σ x‖⁻¹ • σ x⟩ (norm_smul_inv_norm (𝕜 := ℝ) (hσ x))

/-- `normalizedSection F σ hσ x` is the unit vector `‖σ x‖⁻¹ • σ x` over `x`. -/
theorem normalizedSection_def (σ : ∀ x, V x) (hσ : ∀ x, σ x ≠ 0) (x : B) :
    normalizedSection F σ hσ x = mk ⟨x, ‖σ x‖⁻¹ • σ x⟩ (norm_smul_inv_norm (𝕜 := ℝ) (hσ x)) :=
  (rfl)

/-- The vector of `normalizedSection F σ hσ` at `x` is `‖σ x‖⁻¹ • σ x`, in the fibre over `x`. -/
@[simp]
theorem val_normalizedSection (σ : ∀ x, V x) (hσ : ∀ x, σ x ≠ 0) (x : B) :
    (normalizedSection F σ hσ x).val = ⟨x, ‖σ x‖⁻¹ • σ x⟩ :=
  val_mk _ _

/-- `normalizedSection F σ hσ` is a section of the projection of the unit vectors. -/
@[simp]
theorem proj_normalizedSection (σ : ∀ x, V x) (hσ : ∀ x, σ x ≠ 0) (x : B) :
    proj (normalizedSection F σ hσ x) = x :=
  proj_mk _ _

end NormalizedSection

section Topology

variable [TopologicalSpace (TotalSpace F V)]

/-- The inclusion of the unit vectors in the total space is an embedding. -/
theorem isEmbedding_val : Topology.IsEmbedding fun p : UnitVectors F V ↦ p.val :=
  Topology.IsEmbedding.subtypeVal

/-- The inclusion of the unit vectors in the total space is continuous. -/
@[fun_prop]
theorem continuous_val : Continuous fun p : UnitVectors F V ↦ p.val :=
  isEmbedding_val.continuous

/-- A map to the unit vectors is continuous if the underlying map to the total space is. -/
@[fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → TotalSpace F V}
    (hf : Continuous f) (h : ∀ x, ‖(f x).snd‖ = 1) : Continuous fun x ↦ mk (f x) (h x) :=
  hf.subtype_mk h

/-- The projection of the unit vectors of a fibre bundle onto the base is continuous. -/
@[fun_prop]
theorem continuous_proj [TopologicalSpace B] [TopologicalSpace F] [FiberBundle F V] :
    Continuous (proj : UnitVectors F V → B) :=
  (FiberBundle.continuous_proj F V).comp continuous_val

end Topology

end UnitVectors

end SymplecticGeometry.Bundle

namespace SymplecticGeometry.Bundle.UnitVectors

/- Tau Ceti's `TauCeti.sphereBundle` takes the base and the fibres in one universe. -/
variable {B : Type u} {F : Type*} {V : B → Type u} [∀ b, NormedAddCommGroup (V b)]
  [TopologicalSpace (TotalSpace F V)]

/-- The unit vectors of `V`, `{p : TotalSpace F V // ‖p.snd‖ = 1}`, are Tau Ceti's sphere bundle
`TauCeti.sphereBundle F V`. -/
noncomputable def homeomorphSphereBundle : UnitVectors F V ≃ₜ TauCeti.sphereBundle F V :=
  Homeomorph.setCongr (s := {p : TotalSpace F V | ‖p.snd‖ = 1}) (by ext; simp)

@[simp]
theorem coe_homeomorphSphereBundle (p : UnitVectors F V) :
    (homeomorphSphereBundle p : TotalSpace F V) = p.val :=
  (rfl)

@[simp]
theorem coe_homeomorphSphereBundle_symm (p : TauCeti.sphereBundle F V) :
    (homeomorphSphereBundle.symm p).val = (p : TotalSpace F V) :=
  (rfl)

end SymplecticGeometry.Bundle.UnitVectors

open SymplecticGeometry.Bundle (UnitVectors)

namespace Bundle.Trivialization

variable {B : Type u} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type u} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (e : Trivialization F (π F V)) [e.IsLinear ℝ]
  (hnorm : Continuous fun v : TotalSpace F V ↦ ‖v.snd‖)

/-- The trivialization of the unit vectors `SymplecticGeometry.Bundle.UnitVectors F V` over `B`
given by a linear trivialization `e` of `V`, with fibre the unit sphere of `F`: Tau Ceti's
`Bundle.Trivialization.sphereBundle`, which reads a unit vector in `e` and normalizes it. -/
noncomputable def unitVectors :
    Trivialization (sphere (0 : F) 1) (UnitVectors.proj (F := F) (V := V)) :=
  (e.sphereBundle hnorm).compHomeomorphOfEq UnitVectors.homeomorphSphereBundle fun p ↦ by
    rw [sphereBundleProj_apply, UnitVectors.coe_homeomorphSphereBundle, UnitVectors.proj_val]

@[simp]
theorem unitVectors_baseSet : (e.unitVectors hnorm).baseSet = e.baseSet :=
  (compHomeomorphOfEq_baseSet _ _ _).trans (e.sphereBundle_baseSet hnorm)

@[simp]
theorem unitVectors_source :
    (e.unitVectors hnorm).source =
      UnitVectors.proj ⁻¹' e.baseSet := by
  rw [Trivialization.source_eq, unitVectors_baseSet]

@[simp]
theorem unitVectors_target : (e.unitVectors hnorm).target = e.baseSet ×ˢ univ := by
  rw [Trivialization.target_eq, unitVectors_baseSet]

/-- The trivialization `e.unitVectors hnorm` is Tau Ceti's `e.sphereBundle hnorm`. -/
theorem unitVectors_apply (p : UnitVectors F V) :
    e.unitVectors hnorm p = e.sphereBundle hnorm (UnitVectors.homeomorphSphereBundle p) :=
  compHomeomorphOfEq_apply _ _ _ p

/-- The inverse of `e.unitVectors hnorm` is that of Tau Ceti's `e.sphereBundle hnorm`. -/
theorem unitVectors_symm_apply (q : B × sphere (0 : F) 1) :
    (e.unitVectors hnorm).toOpenPartialHomeomorph.symm q =
      UnitVectors.homeomorphSphereBundle.symm
        ((e.sphereBundle hnorm).toOpenPartialHomeomorph.symm q) :=
  compHomeomorphOfEq_toOpenPartialHomeomorph_symm_apply _ _ _ q

/-- Over its base set, the trivialization `e.unitVectors hnorm` reads a unit vector `p` in `e`
and normalizes it. -/
theorem coe_unitVectors_apply_snd_eq_normalize {p : UnitVectors F V}
    (hp : p.val.proj ∈ e.baseSet) :
    ((e.unitVectors hnorm p).2 : F) = NormedSpace.normalize (e p.val).2 := by
  rw [unitVectors_apply, e.coe_sphereBundle_apply_snd hnorm (by simpa using hp),
    UnitVectors.coe_homeomorphSphereBundle]

/-- Over its base set, the trivialization `e.unitVectors hnorm` reads in `e` a unit vector `p`
that `e` sends to a unit vector. -/
theorem coe_unitVectors_apply_snd {p : UnitVectors F V}
    (hp : p.val.proj ∈ e.baseSet) (h : ‖(e p.val).2‖ = 1) :
    ((e.unitVectors hnorm p).2 : F) = (e p.val).2 := by
  rw [e.coe_unitVectors_apply_snd_eq_normalize hnorm hp,
    NormedSpace.normalize_eq_self_of_norm_eq_one h]

/-- Over its base set, the inverse of `e.unitVectors hnorm` is the inverse of `e` followed by
normalization. -/
theorem coe_unitVectors_symm_apply_eq_normalize {b : B} (hb : b ∈ e.baseSet)
    (w : sphere (0 : F) 1) :
    ((e.unitVectors hnorm).toOpenPartialHomeomorph.symm (b, w)).val =
      ⟨b, NormedSpace.normalize (e.symm b w)⟩ := by
  rw [unitVectors_symm_apply, UnitVectors.coe_homeomorphSphereBundle_symm,
    e.coe_sphereBundle_symm_apply hnorm hb]

/-- Over its base set, the inverse of `e.unitVectors hnorm` sends `(b, w)` to `e.symm b w` when
that vector has norm one. -/
theorem coe_unitVectors_symm_apply {b : B} (hb : b ∈ e.baseSet) (w : sphere (0 : F) 1)
    (h : ‖e.symm b w‖ = 1) :
    ((e.unitVectors hnorm).toOpenPartialHomeomorph.symm (b, w)).val =
      ⟨b, e.symm b w⟩ := by
  rw [e.coe_unitVectors_symm_apply_eq_normalize hnorm hb,
    NormedSpace.normalize_eq_self_of_norm_eq_one h]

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

omit [FiberBundle F V] [VectorBundle ℝ F V] in
variable {e} in
/-- The linear coordinate change of two trivializations `e`, `e'` of `V` that are isometries on
the fibres is an isometry over each point of both base sets. -/
theorem norm_coordChangeL_apply_of_forall_norm_eq {e' : Trivialization F (π F V)}
    [e'.IsLinear ℝ] (he : ∀ p : TotalSpace F V, p.proj ∈ e.baseSet → ‖(e p).2‖ = ‖p.snd‖)
    (he' : ∀ p : TotalSpace F V, p.proj ∈ e'.baseSet → ‖(e' p).2‖ = ‖p.snd‖) {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (v : F) : ‖e.coordChangeL ℝ e' x v‖ = ‖v‖ := by
  rw [e.coordChangeL_apply e' ⟨hx, hx'⟩, he' ⟨x, e.symm x v⟩ hx',
    norm_symm_apply_of_forall_norm_eq he hx]

variable {e} in
/-- For two linear trivializations `e`, `e'` of `V`, the coordinate change of
`e.unitVectors hnorm` and `e'.unitVectors hnorm` over a point `x` of both base sets sends a unit
vector `w` of `F` to the normalization of its image under the linear coordinate change of `e` and
`e'`. -/
theorem coe_coordChange_unitVectors_eq_normalize {e' : Trivialization F (π F V)}
    [e'.IsLinear ℝ] {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (w : sphere (0 : F) 1) :
    ((e.unitVectors hnorm).coordChange (e'.unitVectors hnorm) x w : F) =
      NormedSpace.normalize (e.coordChangeL ℝ e' x w) := by
  have hp := e.coe_unitVectors_symm_apply_eq_normalize hnorm hx w
  -- The inverse of `e` normalizes by a positive scale, which the linear coordinate change
  -- carries along and the final normalization cancels.
  have hc : 0 < ‖e.symm x w‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 ((e.symm_apply_ne_zero_iff ℝ hx).2 (ne_zero_of_mem_unit_sphere w)))
  rw [coordChange, e'.coe_unitVectors_apply_snd_eq_normalize hnorm (by rw [hp]; exact hx'), hp,
    NormedSpace.normalize.eq_1 (e.symm x w), ← e.symm_apply_smul hx,
    ← e.coordChangeL_apply (R := ℝ) e' ⟨hx, hx'⟩,
    map_smul, NormedSpace.normalize_smul_of_pos hc]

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
  rw [coe_coordChange_unitVectors_eq_normalize hnorm hx hx',
    NormedSpace.normalize_eq_self_of_norm_eq_one
      (by rw [norm_coordChangeL_apply_of_forall_norm_eq he he' hx hx', norm_eq_of_mem_sphere w])]

end Bundle.Trivialization

end

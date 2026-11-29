/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial

/-!
# Trivializations of the unit vectors of a vector bundle

Let `V` be a real vector bundle over `B` with model fibre `F` and a continuous fibre norm. Its unit
vectors `{p : TotalSpace F V // ‖p.snd‖ = 1}` lie over `B` by `p ↦ p.val.proj`; this subtype is the
type that carries Tau Ceti's smooth structure `TauCeti.sphereBundleChartedSpace`. A linear
trivialization `e` of `V`, followed by normalization, gives Tau Ceti's trivialization
`e.sphereBundle hnorm` of the set `TauCeti.sphereBundle F V`, with fibre the unit sphere of `F`.
`Bundle.Trivialization.unitVectors` reads it on the subtype, along the homeomorphism
`TauCeti.unitVectorsHomeomorphSphereBundle`. The subtype and the set are not definitionally equal
in other modules, since Tau Ceti does not expose `TauCeti.gaugeSphereBundle`.

When `e` is an isometry on the fibres, the normalization does nothing: `e.unitVectors hnorm` reads
a unit vector in `e` (`Bundle.Trivialization.coe_unitVectors_apply_snd`), and the coordinate
change of two such trivializations is the restriction to the unit sphere of their linear
coordinate change (`Bundle.Trivialization.coe_coordChange_unitVectors`).

## Main definitions

* `TauCeti.unitVectorsHomeomorphSphereBundle`: the subtype of unit vectors is homeomorphic to
  `TauCeti.sphereBundle F V`.
* `Bundle.Trivialization.unitVectors`: the trivialization of the unit vectors given by a linear
  trivialization of `V`.

## Main results

* `Bundle.Trivialization.coe_coordChange_unitVectors`: for trivializations that are isometries on
  the fibres, the coordinate change of the unit vectors is the restriction of `coordChangeL`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §12 (sphere
  bundles of Euclidean vector bundles and their structure group).
-/

public section

open Bundle Metric Set TauCeti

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

end

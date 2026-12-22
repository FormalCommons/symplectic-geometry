/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid

/-!
# The isotropy group of a pre-trajectory

The map `w = (u, t, ℓ(s))` of a pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ p q` is
defined on the punctured domain only. Tau Ceti's isotropy groups
`TauCeti.NodalGluing.AuxiliaryAut.isotropy` take maps on the normalization of a curve, so the map
`w` is extended there by a value `y₀` at the other points. The isotropy group of that extension
is the group of automorphisms of the domain that intertwine `w`, so it does not depend on `y₀`,
and each of its elements is a self-isomorphism of the pre-trajectory. Nothing here uses the Floer
equations, so it serves Floer trajectories (`SymplecticGeometry.Floer.Trajectory`) and thickened
trajectories alike.

## Main definitions

* `SymplecticGeometry.Floer.PreTrajectory.normalizationMap`: the map `w` of a pre-trajectory
  extended to the normalization of its domain by a value `y₀`.
* `SymplecticGeometry.Floer.PreTrajectory.isoOfIsotropy`: the self-isomorphism of a
  pre-trajectory given by an element of the isotropy group of its map.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.mem_isotropy_normalizationMap_iff` and
  `SymplecticGeometry.Floer.PreTrajectory.isotropy_normalizationMap_eq`: the isotropy group is
  that of `w` on the punctured domain, and does not depend on the value `y₀`.
* `SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent.normalizationMap_exp_mul`: on a
  trivial cylinder the dilations `z ↦ e^{2πc} z` preserve `w`.
* `PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy` and
  `PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two`: a trivial
  component with at most two special points has infinitely many symmetries, each the identity off
  that component.

## Implementation notes

The proof of `PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`
adapts that of Tau Ceti's `Diffeomorph.infinite_fixingSubgroup_of_encard_le_two` to the dilations
fixing `0` and `∞`, and that of
`PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two` adapts Tau
Ceti's private `TauCeti.NodalGluing.AuxiliaryAut.injective_ofComponent_isotropy`, which proves
`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_fixingSubgroup`, to a map that is
not constant on the component.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public noncomputable section

open Set TauCeti

namespace SymplecticGeometry.Floer

namespace PreTrajectory

open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : PreTrajectory σ p q)

open scoped ContDiff

/-- **The map `w` of a pre-trajectory on the normalization of its domain**, with the value `y₀`
at the points whose classes are not in the punctured domain: the marks `x⁻` and `x⁺` and the
points of the nodes between consecutive cylinders. This is `TrajectoryDomain.normalizationMap`
for the map `w`. At a point whose class lies in the punctured domain it is the map `w` at that
class (`normalizationMap_of_mem`), and elsewhere it is `y₀` (`normalizationMap_of_notMem`). Tau
Ceti's isotropy groups `NodalGluing.AuxiliaryAut.isotropy` take maps on the normalization, and
the isotropy group of this map does not depend on `y₀` (`isotropy_normalizationMap_eq`). -/
def normalizationMap (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    (Σ _ : x.domain.V, OnePoint ℂ) → M × AddCircle (1 : ℝ) × orderPolytope (Fin n) :=
  x.domain.normalizationMap x.map y₀

theorem normalizationMap_def (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    x.normalizationMap y₀ = x.domain.normalizationMap x.map y₀ :=
  (rfl)

/-- At a point whose class lies in the punctured domain, `normalizationMap y₀` is the map `w` at
that class. -/
@[simp]
theorem normalizationMap_of_mem (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∈ x.domain.punctured) :
    x.normalizationMap y₀ z = x.map ⟨_, hz⟩ := by
  rw [normalizationMap_def, TrajectoryDomain.normalizationMap_of_mem]

/-- At a point whose class is not in the punctured domain, `normalizationMap y₀` is `y₀`. -/
@[simp]
theorem normalizationMap_of_notMem (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∉ x.domain.punctured) :
    x.normalizationMap y₀ z = y₀ := by
  rw [normalizationMap_def, TrajectoryDomain.normalizationMap_of_notMem _ _ _ hz]

/-- At the point of the cylinder `i` with cylindrical coordinates `(s, t)`, given by
`z = e^{2π(s + i t)}`, the map `normalizationMap y₀` is the map `w` at the point
`TrajectoryDomain.cylinderPoint i (s, t)` of the punctured domain. -/
theorem normalizationMap_cylinderExp (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.normalizationMap y₀ ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ =
      x.map (x.domain.cylinderPoint i (s, t)) := by
  rw [x.normalizationMap_of_mem y₀ (x.domain.mk_coe_mem_punctured _
    (Complex.cylinderExp_ne_zero _))]
  exact congrArg x.map (Subtype.ext (x.domain.coe_cylinderPoint i (s, t)).symm)

/-- At the point `z` of the sphere component `v`, the map `normalizationMap y₀` is the map `w` at
the point `TrajectoryDomain.spherePoint hv z` of the punctured domain. -/
theorem normalizationMap_spherePoint (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.normalizationMap y₀ ⟨v, z⟩ = x.map (x.domain.spherePoint hv z) := by
  rw [x.normalizationMap_of_mem y₀ (x.domain.mk_mem_punctured_of_notMem_range hv z)]
  exact congrArg x.map (Subtype.ext (x.domain.coe_spherePoint hv z).symm)

/-- **The isotropy group of a pre-trajectory, on its punctured domain.** An automorphism `e` of
the domain, fixing `x⁻` and `x⁺`, lies in the isotropy group of `normalizationMap y₀` exactly when
it intertwines the map `w` on the punctured domain: `w ∘ e = w` there. -/
theorem mem_isotropy_normalizationMap_iff (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (e : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) :
    e ∈ NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀) ↔
      ∀ z, x.map (TrajectoryDomain.puncturedHomeomorph e z) = x.map z := by
  have key (w : Σ _ : x.domain.V, OnePoint ℂ) :
      Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) (e w) ∈ x.domain.punctured ↔
        Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured := by
    simpa using TrajectoryDomain.gluedCurveHomeomorph_mem_punctured_iff e
      (x := Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w)
  have hpt (w : Σ _ : x.domain.V, OnePoint ℂ)
      (hw : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured) :
      TrajectoryDomain.puncturedHomeomorph e ⟨_, hw⟩ = ⟨_, (key w).2 hw⟩ :=
    Subtype.ext (by simp)
  rw [NodalGluing.AuxiliaryAut.mem_isotropy_iff_forall]
  refine ⟨fun he ⟨z, hz⟩ ↦ ?_, fun he w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    rw [hpt w hz, ← x.normalizationMap_of_mem y₀, ← x.normalizationMap_of_mem y₀]
    exact he w
  · by_cases hw : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured
    · rw [x.normalizationMap_of_mem y₀ hw, x.normalizationMap_of_mem y₀ ((key w).2 hw),
        ← he ⟨_, hw⟩, hpt w hw]
    · rw [x.normalizationMap_of_notMem y₀ hw, x.normalizationMap_of_notMem y₀ (mt (key w).1 hw)]

/-- **The isotropy group of a pre-trajectory does not depend on the value at the punctures.** -/
theorem isotropy_normalizationMap_eq (y₀ y₁ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀) =
      NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₁) := by
  ext e
  rw [mem_isotropy_normalizationMap_iff, mem_isotropy_normalizationMap_iff]

/-- **The self-isomorphism of a pre-trajectory given by an isotropy element**: an automorphism `g`
of the domain in the isotropy group of the map `w`, extended to the normalization by any value
`y₀`, intertwines `w` on the punctured domain (`mem_isotropy_normalizationMap_iff`), so it is an
isomorphism of the pre-trajectory with itself, acting on the domain by `g`
(`domainIso_isoOfIsotropy`). -/
def isoOfIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) : x.Iso x where
  domainIso := g
  map_puncturedHomeomorph := (x.mem_isotropy_normalizationMap_iff y₀ _).1 g.property

/-- The self-isomorphism of a pre-trajectory given by an isotropy element acts on the domain by
that element. -/
@[simp]
theorem domainIso_isoOfIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :
    (x.isoOfIsotropy y₀ g).domainIso = g :=
  (rfl)

namespace IsTrivialComponent

variable {x}

/-- **On a trivial cylinder, the dilations preserve `w`.** If the cylinder `i` is trivial, the
dilation `z ↦ e^{2πc} z` of its component, the translation by `c` in `s`, preserves the map `w`
extended to the normalization by any value `y₀`. -/
theorem normalizationMap_exp_mul {i : Fin (x.domain.length + 1)}
    (h : x.IsTrivialComponent (x.domain.cylinders i))
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) (c : ℝ) (z : ℂ) :
    x.normalizationMap y₀
        ⟨x.domain.cylinders i, ((Real.exp (2 * Real.pi * c) * z : ℂ) : OnePoint ℂ)⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, (z : OnePoint ℂ)⟩ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Complex.cylinderCoord z).2
  set s := (Complex.cylinderCoord z).1
  have hzst : z = Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) := by
    rw [← Complex.cylinderExp_cylinderCoord hz]
    exact congrArg Complex.cylinderExp (Prod.ext rfl ht.symm)
  have hc : Complex.cylinderExp (c, 0) = Real.exp (2 * Real.pi * c) := by
    rw [Complex.cylinderExp_def, AddCircle.toCircle_zero, Circle.coe_one, mul_one]
  have hmul : (Real.exp (2 * Real.pi * c) : ℂ) * z =
      Complex.cylinderExp (s + c, (t : AddCircle (1 : ℝ))) := by
    rw [hzst, ← hc, mul_comm, ← Complex.cylinderExp_add, Prod.mk_add_mk, add_zero]
  rw [hmul, hzst, normalizationMap_cylinderExp, normalizationMap_cylinderExp,
    h.map_cylinderPoint_add]

/-- **A trivial component with two special points has infinitely many symmetries supported on
it.** If the component `v` is trivial and carries at most two special points, infinitely many
diffeomorphisms `φ` of `v` fixing its special points, extended by the identity on the other
components (Tau Ceti's `NodalGluing.AuxiliaryAut.ofComponent`), lie in the isotropy group of the
map `w`, extended to the normalization by any value `y₀`. On a sphere, `w` is constant, so every
such `φ` does, and there are infinitely many (Tau Ceti's
`Diffeomorph.infinite_fixingSubgroup_of_encard_le_two`); on a cylinder, the special points are
`0` and `∞`, and the dilations `z ↦ e^{2πc} z`, one for each real `c`, do
(`normalizationMap_exp_mul`). -/
theorem infinite_setOf_ofComponent_mem_isotropy {v : x.domain.V} (h : x.IsTrivialComponent v)
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (hs : (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard ≤ 2) :
    {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      (NodalGluing.AuxiliaryAut.ofComponent (m := x.domain.toTreeCurve.markingSumEmpty) v φ).val ∈
        NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
          (x.normalizationMap y₀)}.Infinite := by
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    set S := x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)
    -- The special points of the cylinder are exactly `0` and `∞`.
    have hS : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) = S := by
      have h0 := x.domain.zero_mem_specialPoints_cylinders i
      have hinf := x.domain.infty_mem_specialPoints_cylinders i
      rw [← StableCurve.TreeCurve.specialPoints_markingSumEmpty] at h0 hinf
      exact (Set.toFinite _).eq_of_subset_of_encard_le
        (Set.insert_subset h0 (Set.singleton_subset_iff.2 hinf))
        (hs.trans (Set.encard_pair (OnePoint.coe_ne_infty 0)).ge)
    -- The dilation by `e^{2πc}`, as a diffeomorphism fixing the special points.
    let a (c : ℝ) : ℂˣ := Units.mk0 (Real.exp (2 * Real.pi * c) : ℂ)
      (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
    let φ (c : ℝ) : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞) S :=
      Subgroup.inclusion (Diffeomorph.fixingSubgroup_congr hS).le
        (OnePoint.dilationFixingZeroInfty ℂ ∞ (a c))
    refine Set.infinite_of_injective_forall_mem (f := φ) (fun c c' hcc' ↦ ?_) fun c ↦ ?_
    · have := OnePoint.dilationFixingZeroInfty_injective (Subgroup.inclusion_injective _ hcc')
      simp only [a, Units.ext_iff, Units.val_mk0, Complex.ofReal_inj, Real.exp_eq_exp] at this
      have hπ : (2 * Real.pi) ≠ 0 := by positivity
      simpa [mul_assoc, hπ] using this
    · refine (NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy_iff _).2 fun z ↦ ?_
      induction z using OnePoint.rec with
      | infty => simp [φ]
      | coe z =>
        simp only [φ, a, Subgroup.coe_inclusion, OnePoint.dilationFixingZeroInfty_apply_coe,
          Units.val_mk0, h.normalizationMap_exp_mul]
  · have := (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞).infinite_fixingSubgroup_of_encard_le_two hs
    refine Set.infinite_univ.mono fun φ _ ↦ Set.mem_ofPred.2 <|
      NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy (u := x.normalizationMap y₀)
        (fun z z' ↦ ?_) φ
    simp [x.normalizationMap_spherePoint y₀ hcyl, ← PreTrajectory.sphereMap_apply,
      (x.isTrivialComponent_iff_of_notMem_range hcyl).1 h z z']

/-- **A trivial component with two special points has infinitely many symmetries.** If the
component `v` is trivial and carries at most two special points, the isotropy group of its map
`w`, extended to the normalization by any value `y₀`, is infinite: it contains infinitely many
diffeomorphisms of `v` extended by the identity on the other components
(`infinite_setOf_ofComponent_mem_isotropy`). -/
theorem infinite_isotropy_of_encard_specialPoints_le_two {v : x.domain.V}
    (h : x.IsTrivialComponent v) (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (hs : (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard ≤ 2) :
    Infinite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :=
  @Infinite.of_injective _ _ (h.infinite_setOf_ofComponent_mem_isotropy y₀ hs).to_subtype
    (fun φ ↦ ⟨_, φ.property⟩) fun _ _ he ↦
    Subtype.ext (NodalGluing.AuxiliaryAut.ofComponent_injective _ (Subtype.ext (Subtype.mk.inj he)))

end IsTrivialComponent

end PreTrajectory

end SymplecticGeometry.Floer

end

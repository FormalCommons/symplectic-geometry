/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# The isotropy group of a pre-trajectory

The map `w = (u, t, ℓ(s))` of a pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ γx γy β` is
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
* `SymplecticGeometry.Floer.PreTrajectory.autMulEquivIsotropy`: the automorphism group of a
  pre-trajectory in the groupoid of pre-trajectories is that isotropy group. The isomorphisms for
  Floer trajectories and for thickened trajectories are derived from it.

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
* `SymplecticGeometry.Floer.PreTrajectory.exists_apply_coe_eq_exp_mul_of_normalizationMap_eq` and
  `SymplecticGeometry.Floer.PreTrajectory.eq_one_of_normalizationMap_eq`: a diffeomorphism of a
  cylinder that fixes its special points and preserves `w` is a translation in `s`, and it is the
  identity unless the cylinder is trivial.
* `PreTrajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`:
  on a sphere whose map is pseudoholomorphic and not constant, only finitely many diffeomorphisms
  fixing the special points preserve `w`.
* `PreTrajectory.finite_setOf_normalizationMap_eq`: these cases together, for a component that
  carries more than two special points if it is trivial and whose map is pseudoholomorphic if it
  is a sphere. Each of these lemmas assumes nothing of the components
  other than the one it concerns, so that it applies to Floer trajectories, through their
  equations, and to thickened trajectories, on their components where the unperturbed equation
  holds.

## Implementation notes

The proof of `SymplecticGeometry.Floer.PreTrajectory.autMulEquivIsotropy` follows that of Tau
Ceti's `TauCeti.NodalGluing.AuxiliaryMarkedCurve.autMulEquivIsotropy`.
The proof of `PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`
adapts that of Tau Ceti's `Diffeomorph.infinite_fixingSubgroup_of_encard_le_two` to the dilations
fixing `0` and `∞`, and
`PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two` follows from
it by `TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_setOf_ofComponent_mem`. The
proof of
`PreTrajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent` is the step of Tau
Ceti's `TauCeti.IsPrestableMap.finite_isotropy_iff` for a component on which the map is not
constant.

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
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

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

/-! ### The automorphism group of a pre-trajectory -/

section Aut

open CategoryTheory

/-- **The automorphisms of a pre-trajectory are its isotropy group**: an automorphism of a
pre-trajectory in the groupoid of pre-trajectories is its automorphism of the domain, which lies in
the isotropy group of the map `w` extended to the normalization by any value `y₀`
(`mem_isotropy_normalizationMap_iff`); conversely an element of that group is the automorphism of
the domain of exactly one automorphism (`isoOfIsotropy`). The product of automorphisms is the
composite of their automorphisms of the domain, as for Tau Ceti's
`NodalGluing.AuxiliaryMarkedCurve.autMulEquivIsotropy` on the map groupoid. -/
def autMulEquivIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    Aut x ≃* NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀) where
  toFun g := ⟨Iso.domainIso g.asIso.hom,
    (x.mem_isotropy_normalizationMap_iff y₀ _).2 (Iso.map_puncturedHomeomorph g.asIso.hom)⟩
  invFun g := .of <| (Groupoid.isoEquivHom x x).symm (x.isoOfIsotropy y₀ g)
  left_inv _ := Aut.ext <| CategoryTheory.Iso.ext <| hom_ext (x.domainIso_isoOfIsotropy y₀ _)
  right_inv g := Subtype.ext (x.domainIso_isoOfIsotropy y₀ g)
  map_mul' g g' := Subtype.ext <| by
    simp [Aut.mul_asIso, NodalGluing.AuxiliaryAut.mul_def]

/-- The isotropy element of an automorphism of a pre-trajectory is its automorphism of the
domain. -/
@[simp]
theorem coe_autMulEquivIsotropy_apply (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : Aut x) :
    (x.autMulEquivIsotropy y₀ g : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) =
      Iso.domainIso g.asIso.hom :=
  (rfl)

/-- The automorphism of a pre-trajectory given by an isotropy element acts on the domain by that
element. -/
@[simp]
theorem domainIso_autMulEquivIsotropy_symm_apply_hom
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :
    Iso.domainIso ((x.autMulEquivIsotropy y₀).symm g).asIso.hom = g :=
  x.domainIso_isoOfIsotropy y₀ g

end Aut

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
  NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_setOf_ofComponent_mem
    (h.infinite_setOf_ofComponent_mem_isotropy y₀ hs)

end IsTrivialComponent

/-! ### The symmetries of a component that is not trivial -/

open scoped TauCeti.ComplexManifold

/-- **The automorphisms of a cylinder that preserve `w` are translations in `s`.** Let `φ` be a
diffeomorphism of the component of the cylinder `i` that fixes the special points of that
component and preserves the map `w` there, extended to the normalization by any value `y₀`
(`PreTrajectory.normalizationMap`). Then `φ` is the dilation `z ↦ e^{2πc} z` for some real `c`,
the translation by `c` in `s`, and this translation preserves the map and the flow line of the
cylinder. A rotation in `t` is ruled out by the second component of `w`, the coordinate `t`. -/
theorem exists_apply_coe_eq_exp_mul_of_normalizationMap_eq
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) (i : Fin (x.domain.length + 1))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)))
    (hφ : ∀ z, x.normalizationMap y₀
        ⟨x.domain.cylinders i, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, z⟩) :
    ∃ c : ℝ, (∀ z : ℂ, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z =
        ((Real.exp (2 * Real.pi * c) * z : ℂ) : OnePoint ℂ)) ∧
      (∀ s t, x.cylinderMap i (s + c, t) = x.cylinderMap i (s, t)) ∧
      c +ᵥ x.flowLine i = x.flowLine i := by
  have hfix {z} (hz : z ∈ x.domain.marking.specialPoints (x.domain.cylinders i)) :=
    Diffeomorph.apply_eq_of_mem_fixingSubgroup φ.property
      ((StableCurve.TreeCurve.specialPoints_markingSumEmpty _ _).symm ▸ hz)
  obtain ⟨a, ha⟩ := (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).exists_apply_coe_eq_mul
    (by simp) (hfix (x.domain.zero_mem_specialPoints_cylinders i))
    (hfix (x.domain.infty_mem_specialPoints_cylinders i))
  set c := (Complex.cylinderCoord (a : ℂ)).1
  -- The equation `w ∘ φ = w` at the point with coordinates `(s, t)` of the cylinder.
  have hw (s t : ℝ) := hφ ((Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
  have hmul (s t : ℝ) : (a : ℂ) * Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) =
      Complex.cylinderExp ((s, (t : AddCircle (1 : ℝ))) + Complex.cylinderCoord (a : ℂ)) := by
    rw [Complex.cylinderExp_add, Complex.cylinderExp_cylinderCoord a.ne_zero, mul_comm]
  simp only [ha, hmul, x.normalizationMap_of_mem y₀ (x.domain.mk_coe_mem_punctured _
      (Complex.cylinderExp_ne_zero _)), x.map_mk_cylinders i (Complex.cylinderExp_ne_zero _),
    Complex.cylinderCoord_cylinderExp, Prod.mk.injEq] at hw
  -- No rotation: the coordinate `t` is preserved.
  have hθ : (Complex.cylinderCoord (a : ℂ)).2 = 0 := by simpa using (hw 0 0).2.1
  have hsum (s t : ℝ) : (s, (t : AddCircle (1 : ℝ))) + Complex.cylinderCoord (a : ℂ) =
      (s + c, (t : AddCircle (1 : ℝ))) := Prod.ext rfl (by rw [Prod.snd_add, hθ, add_zero])
  simp only [hsum] at hw
  refine ⟨c, fun z ↦ ?_, fun s t ↦ ?_, SimplexFlowLine.ext fun s ↦ ?_⟩
  · rw [ha, ← Complex.cylinderExp_cylinderCoord a.ne_zero, Complex.cylinderExp_def, hθ,
      AddCircle.toCircle_zero, Circle.coe_one, mul_one]
  · have hpt (s : ℝ) : x.domain.cylinderPoint i (s, t) = ⟨_, x.domain.mk_coe_mem_punctured _
        (Complex.cylinderExp_ne_zero (s, (t : AddCircle (1 : ℝ))))⟩ :=
      Subtype.ext (x.domain.coe_cylinderPoint i _)
    rw [PreTrajectory.cylinderMap_apply, PreTrajectory.cylinderMap_apply, hpt, hpt]
    exact (hw s t).1
  · rw [SimplexFlowLine.vadd_apply, ← SimplexFlowLine.coe_curve_apply,
      ← SimplexFlowLine.coe_curve_apply, (hw s 0).2.2]

/-- **On a cylinder that is not trivial, only the identity preserves `w`.** A diffeomorphism of
the component of a cylinder that is not trivial, fixing the special points of that component and
preserving the map `w` there (extended to the normalization by any value `y₀`), is the identity.
-/
theorem eq_one_of_normalizationMap_eq (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {i : Fin (x.domain.length + 1)} (hi : ¬x.IsTrivialComponent (x.domain.cylinders i))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)))
    (hφ : ∀ z, x.normalizationMap y₀
        ⟨x.domain.cylinders i, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, z⟩) :
    φ = 1 := by
  obtain ⟨c, hc, hu, hℓ⟩ := x.exists_apply_coe_eq_exp_mul_of_normalizationMap_eq y₀ i φ hφ
  obtain rfl : c = 0 := by
    by_contra hc0
    exact hi (x.isTrivialComponent_cylinders_of_cylinderMap_add hc0 hu hℓ)
  refine Subtype.ext (Diffeomorph.ext fun z ↦ ?_)
  induction z using OnePoint.rec with
  | infty =>
    rw [OneMemClass.coe_one, Diffeomorph.one_apply]
    refine Diffeomorph.apply_eq_of_mem_fixingSubgroup φ.property ?_
    rw [StableCurve.TreeCurve.specialPoints_markingSumEmpty]
    exact x.domain.infty_mem_specialPoints_cylinders i
  | coe z => simp [hc]

/-- **On a pseudoholomorphic sphere where `u` is not constant, finitely many symmetries preserve
`w`.** Let `v` be a component that is not a cylinder, on which `u` is not constant, and whose map
is pseudoholomorphic for some almost complex structure `J` on `M`. Then only finitely many
diffeomorphisms fixing the special points of `v` preserve the map `w`, extended to the
normalization by any value `y₀`: they preserve the map of the sphere (Tau Ceti's
`finite_setOf_comp_eq_of_isPseudoholomorphic`). -/
theorem finite_setOf_normalizationMap_eq_of_not_isTrivialComponent [I.Boundaryless]
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) {J : SmoothAlmostComplexStructure I M}
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      (x.sphereMap hv)) (hvt : ¬x.IsTrivialComponent v) :
    {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      ∀ z, x.normalizationMap y₀ ⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
        x.normalizationMap y₀ ⟨v, z⟩}.Finite := by
  rw [x.isTrivialComponent_iff_of_notMem_range hv] at hvt
  push Not at hvt
  refine ((finite_setOf_comp_eq_of_isPseudoholomorphic ((x.contMDiff_sphereMap hv).of_le
    (by simp)) hJ hvt).preimage
      (f := fun φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
          (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) ↦
        (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).toHomeomorph)
      fun φ _ ψ _ hφψ ↦ ?_).subset fun φ hφ ↦ ?_
  · exact Subtype.ext <| Diffeomorph.ext fun z ↦ by simpa using DFunLike.congr_fun hφψ z
  · refine funext fun z ↦ ?_
    have := congrArg Prod.fst (hφ z)
    simpa [x.normalizationMap_spherePoint y₀ hv] using this

/-- **On each component, finitely many symmetries preserve `w`.** Let `v` be a component of the
domain that carries more than two special points if the data are trivial on it
(`IsTrivialComponent`), and whose map is pseudoholomorphic for some almost complex structure on
`M` if it is not a cylinder. Then only finitely many diffeomorphisms fixing the special points of
`v` preserve the map `w`, extended to the normalization by any value `y₀`. On a trivial component
all of them form a finite group (Tau Ceti's `Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard`);
on a cylinder that is not trivial only the identity does (`eq_one_of_normalizationMap_eq`); on a
sphere that is not trivial this is `finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`. -/
theorem finite_setOf_normalizationMap_eq [I.Boundaryless]
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) {v : x.domain.V}
    (htriv : x.IsTrivialComponent v →
      2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard)
    (hJ : ∀ hv : v ∉ range x.domain.cylinders, ∃ J : SmoothAlmostComplexStructure I M,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
        (x.sphereMap hv)) :
    {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      ∀ z, x.normalizationMap y₀ ⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
        x.normalizationMap y₀ ⟨v, z⟩}.Finite := by
  by_cases hvt : x.IsTrivialComponent v
  · have := (Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard
      (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (by simp)).2 (htriv hvt)
    exact Set.toFinite _
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    exact (Set.finite_singleton 1).subset fun φ hφ ↦ x.eq_one_of_normalizationMap_eq y₀ hvt φ hφ
  · obtain ⟨J, hJ⟩ := hJ hcyl
    exact x.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent y₀ hcyl hJ hvt

end PreTrajectory

end SymplecticGeometry.Floer

end

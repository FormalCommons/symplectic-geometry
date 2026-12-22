/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Isotropy
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.SegmentSymmetry

/-!
# Stability of thickened trajectories

A thickened trajectory `x` is stable when it has finitely many automorphisms
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsStable`). This file gives a sufficient and a
necessary condition for it, the thickened analogues of the two directions of
`SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial`.

An automorphism of `x` is an automorphism of the domain that intertwines the map `w` of the
pre-trajectory, extended to the normalization
(`SymplecticGeometry.Floer.PreTrajectory.normalizationMap`), and that also fixes each extra mark
of each datum (`SymplecticGeometry.Floer.ThickenedTrajectory.KeepsThickening`). Both conditions
say that it lies in the isotropy group of one map: the map `w` paired, at each point, with the
labels `(α, k)` of the extra marks there
(`SymplecticGeometry.Floer.ThickenedTrajectory.markedNormalizationMap`). The automorphism group of
`x` is isomorphic to that isotropy group
(`SymplecticGeometry.Floer.ThickenedTrajectory.autMulEquivIsotropy`), as for trajectories
(`SymplecticGeometry.Floer.Trajectory.autMulEquivIsotropy`), so `x` is stable exactly when that
isotropy group is finite
(`SymplecticGeometry.Floer.ThickenedTrajectory.isStable_iff_finite_isotropy`). Both isomorphisms
come from that of pre-trajectories
(`SymplecticGeometry.Floer.PreTrajectory.autMulEquivIsotropy`): the thickened one is its
restriction to the automorphisms of the underlying pre-trajectory that keep the thickening data
(`SymplecticGeometry.Floer.ThickenedTrajectory.toPreTrajectoryAut`).

For the sufficient condition, the finiteness of that isotropy group is checked one component at
a time, by Tau Ceti's `TauCeti.NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf`.
On a component in the segment of a datum, the isotropy group of `w` alone may be infinite: only
the extra marks make the symmetries there finitely many, and only the identity fixes the special
points and the extra marks of the datum
(`SymplecticGeometry.Floer.ThickenedTrajectory.finite_setOf_forall_marking_point_inr`). On a
component in no segment the perturbation terms vanish, so the map solves the unperturbed equations
there, and the analysis of one component shared with the trajectory criterion applies
(`SymplecticGeometry.Floer.PreTrajectory.finite_setOf_normalizationMap_eq`), since a sphere in no
segment is pseudoholomorphic
(`SymplecticGeometry.Floer.ThickenedTrajectory.isPseudoholomorphic_sphere_of_forall_notMem`). The
proof follows that of
`SymplecticGeometry.Floer.Trajectory.isStable_of_forall_two_lt_encard_specialPoints`.

For the necessary condition, a trivial component `v`
(`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`) with at most two special points
carries infinitely many diffeomorphisms which, extended by the identity off `v`, preserve `w`
(`PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`). No extra mark lies
on a trivial component
(`SymplecticGeometry.Floer.ThickenedTrajectory.not_isTrivialComponent_marking_inr`), so they fix
every extra mark too, and the isotropy group above is infinite
(`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_setOf_ofComponent_mem`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.toPreTrajectoryAut`: the injective homomorphism
  from the automorphisms of a thickened trajectory to those of its pre-trajectory.
* `SymplecticGeometry.Floer.ThickenedTrajectory.markedNormalizationMap`: the map `w` on the
  normalization, paired with the labels of the extra marks at each point.
* `SymplecticGeometry.Floer.ThickenedTrajectory.autMulEquivIsotropy`: the automorphism group of a
  thickened trajectory is isomorphic to the isotropy group of `markedNormalizationMap`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_iff_finite_isotropy`: a thickened
  trajectory is stable exactly when the isotropy group of `markedNormalizationMap` is finite.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_of_forall_finite_setOf`: if on every
  component of the domain only finitely many diffeomorphisms fixing the special points preserve
  the map `w` and fix every extra mark on that component, the thickened trajectory is stable.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_of_forall_two_lt_encard_specialPoints`:
  if every trivial component of the domain that lies in the segment of no datum carries more than
  two special points, the thickened trajectory is stable.
* `SymplecticGeometry.Floer.ThickenedTrajectory.IsStable.two_lt_encard_specialPoints`: on a
  stable thickened trajectory, each trivial component carries more than two special points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, for thickened Floer trajectories
  and their isomorphisms.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A)

open scoped ContDiff

/-! ### The automorphisms of the underlying pre-trajectory -/

/-- **The automorphism of the underlying pre-trajectory** of an automorphism of a thickened
trajectory, as a group homomorphism: the action on automorphisms of the inclusion of the groupoid
of thickened trajectories in that of pre-trajectories. It is injective
(`toPreTrajectoryAut_injective`), since an isomorphism of thickened trajectories is an isomorphism
of pre-trajectories with a property. -/
def toPreTrajectoryAut : Aut x →* Aut x.toPreTrajectory :=
  (InducedWideGroupoid.inclusion isoSubgroupoid isWide_isoSubgroupoid ⋙
    inducedFunctor toPreTrajectory).mapAut x

/-- The automorphism of the underlying pre-trajectory of an automorphism of a thickened trajectory
is its isomorphism of pre-trajectories. -/
@[simp]
theorem toPreTrajectoryAut_apply_asIso_hom (g : Aut x) :
    (x.toPreTrajectoryAut g).asIso.hom = (g.asIso.hom : x.Iso x).val.hom :=
  (rfl)

/-- Distinct automorphisms of a thickened trajectory have distinct automorphisms of the underlying
pre-trajectory. -/
theorem toPreTrajectoryAut_injective : Function.Injective x.toPreTrajectoryAut :=
  fun g g' h ↦ Aut.ext <| CategoryTheory.Iso.ext <| InducedWideGroupoid.hom_ext <| by
    simpa using congrArg (fun g ↦ g.asIso.hom) h

/-! ### The isotropy group of the map with the extra marks -/

/-- **The map `w` with the extra marks.** At a point of the normalization of the domain, the
value of the map `w` of the pre-trajectory, extended to the normalization by `y₀`
(`PreTrajectory.normalizationMap`), together with the set of labels `(α, k)` of the extra marks
of the data at that point. -/
def markedNormalizationMap (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (w : Σ _ : x.domain.V, OnePoint ℂ) :
    (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) × Set (Σ α : A, Fin α.val.2.r) :=
  (x.normalizationMap y₀ w, {l | x.domain.segmentIncl (x.start l.1) (x.stop l.1)
    (x.start_lt_stop l.1) ((x.marking l.1).point (.inr l.2)) = w})

@[simp]
theorem fst_markedNormalizationMap (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (w : Σ _ : x.domain.V, OnePoint ℂ) :
    (x.markedNormalizationMap y₀ w).1 = x.normalizationMap y₀ w :=
  (rfl)

@[simp]
theorem mem_snd_markedNormalizationMap (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (w : Σ _ : x.domain.V, OnePoint ℂ) (l : Σ α : A, Fin α.val.2.r) :
    l ∈ (x.markedNormalizationMap y₀ w).2 ↔
      x.domain.segmentIncl (x.start l.1) (x.stop l.1) (x.start_lt_stop l.1)
        ((x.marking l.1).point (.inr l.2)) = w :=
  Iff.rfl

/-- An automorphism of the domain intertwines `markedNormalizationMap` exactly when it
intertwines the map `w`, extended to the normalization, and fixes every extra mark of every
datum. -/
theorem mem_isotropy_markedNormalizationMap_iff
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (e : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) :
    e ∈ AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.markedNormalizationMap y₀) ↔
      e ∈ AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
          (x.normalizationMap y₀) ∧
        ∀ (α : A) k, e (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
            ((x.marking α).point (.inr k))) =
          x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
            ((x.marking α).point (.inr k)) := by
  simp only [AuxiliaryAut.mem_isotropy_iff_forall]
  refine ⟨fun he ↦ ⟨fun w ↦ by simpa using congrArg Prod.fst (he w), fun α k ↦ ?_⟩,
    fun he w ↦ Prod.ext (he.1 w) (Set.ext fun l ↦ ?_)⟩
  · exact ((Set.ext_iff.1 (congrArg Prod.snd (he _)) ⟨α, k⟩).2 rfl).symm
  · rw [mem_snd_markedNormalizationMap, mem_snd_markedNormalizationMap]
    exact ⟨fun h ↦ EquivLike.injective e ((he.2 l.1 l.2).trans h), fun h ↦ h ▸ (he.2 l.1 l.2).symm⟩

/-- **A symmetry of `w` fixing the extra marks keeps the thickening data.** If an element `g` of
the isotropy group of `w`, extended to the normalization by `y₀`, fixes every extra mark of
every datum, the automorphism of the pre-trajectory that it gives (`PreTrajectory.isoOfIsotropy`)
keeps the thickening data. -/
theorem keepsThickening_isoOfIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀))
    (hg : ∀ (α : A) k, (g : x.domain.toTreeCurve.Iso x.domain.toTreeCurve)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) =
      x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))) :
    KeepsThickening x x (x.isoOfIsotropy y₀ g) where
  val_start _ := rfl
  val_stop _ := rfl
  e_eq _ := rfl
  domainIso_segmentIncl_marking_point_inr α k := by
    rw [PreTrajectory.domainIso_isoOfIsotropy]
    exact hg α k

/-- **The automorphisms of a thickened trajectory are an isotropy group.** For any value `y₀`,
an automorphism of `x` is an automorphism of the underlying pre-trajectory that keeps the
thickening data, so it is its automorphism of the domain, which lies in the isotropy group of the
map `w` extended to the normalization by `y₀` (`PreTrajectory.autMulEquivIsotropy`) and fixes every
extra mark: it lies in the isotropy group of `markedNormalizationMap y₀`. Conversely, each element
of that isotropy group is the automorphism of the domain of exactly one automorphism of `x`
(`PreTrajectory.isoOfIsotropy`, which keeps the thickening data by
`keepsThickening_isoOfIsotropy`). The product of automorphisms is the composite of their
automorphisms of the domain. This is the thickened counterpart of
`Trajectory.autMulEquivIsotropy`. -/
def autMulEquivIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    Aut x ≃* AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.markedNormalizationMap y₀) :=
  MulEquiv.ofBijective
    (((AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀)).subtype.comp
      ((x.toPreTrajectory.autMulEquivIsotropy y₀).toMonoidHom.comp
        x.toPreTrajectoryAut)).codRestrict _ fun g ↦
      (x.mem_isotropy_markedNormalizationMap_iff y₀ _).2 ⟨SetLike.coe_mem _, by
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
          PreTrajectory.coe_autMulEquivIsotropy_apply, toPreTrajectoryAut_apply_asIso_hom] using
          (Iso.keepsThickening g.asIso.hom).domainIso_segmentIncl_marking_point_inr⟩)
    ⟨fun g g' h ↦ x.toPreTrajectoryAut_injective <|
      (x.toPreTrajectory.autMulEquivIsotropy y₀).injective <| Subtype.ext <| by
        simpa only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          Subgroup.coe_subtype] using congrArg Subtype.val h,
    fun g ↦ ⟨.of <| asIso
      (⟨InducedCategory.homMk (x.isoOfIsotropy y₀
          ⟨g, ((x.mem_isotropy_markedNormalizationMap_iff y₀ _).1 g.property).1⟩),
        mem_isoSubgroupoid_arrows_iff.2 <| x.keepsThickening_isoOfIsotropy y₀ _
          ((x.mem_isotropy_markedNormalizationMap_iff y₀ _).1 g.property).2⟩ : x.Iso x), by
      ext1
      simp only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.coe_subtype, PreTrajectory.coe_autMulEquivIsotropy_apply,
        toPreTrajectoryAut_apply_asIso_hom, asIso_hom, InducedCategory.homMk_hom,
        PreTrajectory.domainIso_isoOfIsotropy]⟩⟩

/-- The isotropy element of an automorphism of a thickened trajectory is its automorphism of the
domain. -/
@[simp]
theorem coe_autMulEquivIsotropy_apply (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : Aut x) :
    (x.autMulEquivIsotropy y₀ g : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) =
      PreTrajectory.Iso.domainIso (g.asIso.hom : x.Iso x).val.hom :=
  -- By its definition, `autMulEquivIsotropy y₀ g` is `PreTrajectory.autMulEquivIsotropy y₀` at
  -- `toPreTrajectoryAut g`; `trans` sees this by unfolding the definition, since rewriting with
  -- it gives a term that is not type correct.
  (PreTrajectory.coe_autMulEquivIsotropy_apply _ y₀ (x.toPreTrajectoryAut g)).trans
    (congrArg _ (x.toPreTrajectoryAut_apply_asIso_hom g))

/-- The automorphism of a thickened trajectory given by an isotropy element acts on the domain
by that element. -/
@[simp]
theorem domainIso_autMulEquivIsotropy_symm_apply_hom
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.markedNormalizationMap y₀)) :
    PreTrajectory.Iso.domainIso
        (((x.autMulEquivIsotropy y₀).symm g).asIso.hom : x.Iso x).val.hom = g := by
  rw [← coe_autMulEquivIsotropy_apply, MulEquiv.apply_symm_apply]

/-- **Stability is the finiteness of an isotropy group.** For any value `y₀`, a thickened
trajectory is stable exactly when only finitely many automorphisms of its domain intertwine
`markedNormalizationMap y₀`, that is, preserve the map `w` and fix every extra mark. -/
theorem isStable_iff_finite_isotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    x.IsStable ↔ Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.markedNormalizationMap y₀)) :=
  x.isStable_def.trans (x.autMulEquivIsotropy y₀).toEquiv.finite_iff

/-! ### A sufficient condition -/

/-- **Stability of a thickened trajectory, one component at a time.** Let `y₀` be any value. If
on every component `v` of the domain only finitely many diffeomorphisms `φ` fixing the special
points of `v` both preserve the map `w` of the pre-trajectory on `v`, extended to the
normalization by `y₀` (`PreTrajectory.normalizationMap`), and fix every extra mark of every
datum that lies on `v`, then the thickened trajectory is stable. -/
theorem isStable_of_forall_finite_setOf (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (hfin : ∀ v, {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      (∀ z, x.normalizationMap y₀ ⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
          x.normalizationMap y₀ ⟨v, z⟩) ∧
        ∀ (α : A) k z, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
            ((x.marking α).point (.inr k)) = ⟨v, z⟩ →
          (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z = z}.Finite) :
    x.IsStable :=
  (x.isStable_iff_finite_isotropy y₀).2 <|
    AuxiliaryAut.finite_isotropy_of_forall_finite_setOf fun v ↦ (hfin v).subset fun φ hφ ↦
      ⟨fun z ↦ by simpa using congrArg Prod.fst (hφ z), fun α k z hz ↦ by
        have hl := (Set.ext_iff.1 (congrArg Prod.snd (hφ z)) ⟨α, k⟩).2 hz
        rw [mem_snd_markedNormalizationMap] at hl
        exact eq_of_heq (Sigma.mk.inj_iff.1 (hz.symm.trans hl)).2.symm⟩

/-- **A thickened trajectory whose trivial components off the segments carry three or more
special points is stable.** If every component `v` of the domain that lies in the segment of no
datum, and on which the data of `x` are trivial (`IsTrivialComponent`), has more than two special
points, then `x` has finitely many automorphisms. -/
theorem isStable_of_forall_two_lt_encard_specialPoints
    (hx : ∀ v, (∀ α : A, v ∉ x.domain.segmentSet (x.start α) (x.stop α)) →
      x.IsTrivialComponent v →
        2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    x.IsStable := by
  refine x.isStable_of_forall_finite_setOf
    (x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩) fun v ↦ ?_
  by_cases hseg : ∃ α : A, v ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · obtain ⟨α, hα⟩ := hseg
    exact (x.finite_setOf_forall_marking_point_inr α hα).subset fun φ hφ ↦ hφ.2 α
  push Not at hseg
  refine (x.toPreTrajectory.finite_setOf_normalizationMap_eq _ (hx v hseg) fun hcyl ↦ ?_).subset
    fun φ hφ ↦ hφ.1
  have hJ := x.isPseudoholomorphic_sphere_of_forall_notMem hcyl hseg
  simp only [← PreTrajectory.sphereMap_apply] at hJ
  exact ⟨_, hJ⟩

/-! ### A necessary condition -/

/-- **On a stable thickened trajectory, every trivial component carries three or more special
points.** If `x` is stable, each component `v` of its domain on which its data are trivial
(`PreTrajectory.IsTrivialComponent`), sphere or cylinder, has more than two special points.
Otherwise infinitely many diffeomorphisms of `v`, extended by the identity off `v`, preserve `w`
(`PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`). They fix every
extra mark, since none lies on `v` (`not_isTrivialComponent_marking_inr`), so the theorem needs
no hypothesis on the marks, and they make the automorphisms of `x` infinitely many
(`isStable_iff_finite_isotropy`). -/
theorem IsStable.two_lt_encard_specialPoints (hx : x.IsStable) {v : x.domain.V}
    (hv : x.IsTrivialComponent v) :
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard := by
  refine lt_of_not_ge fun hs ↦ ?_
  let y₀ := x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩
  refine not_finite_iff_infinite.2
    (AuxiliaryAut.infinite_isotropy_of_infinite_setOf_ofComponent_mem
      ((hv.infinite_setOf_ofComponent_mem_isotropy y₀ hs).mono fun φ hφ ↦
        (x.mem_isotropy_markedNormalizationMap_iff y₀ _).2 ⟨hφ, fun α k ↦ ?_⟩))
    ((x.isStable_iff_finite_isotropy y₀).1 hx)
  exact AuxiliaryAut.ofComponent_apply_mk_of_ne (m := x.domain.toTreeCurve.markingSumEmpty)
    (fun he ↦ x.not_isTrivialComponent_marking_inr α k (by rwa [he])) φ _

end ThickenedTrajectory

end SymplecticGeometry.Floer

end

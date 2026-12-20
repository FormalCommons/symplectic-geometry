/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.LatchingProd
import Mathlib.Algebra.Category.ModuleCat.Projective
import SymplecticGeometry.Algebra.Homology.Monoidal.Closed
import SymplecticGeometry.Algebra.Homology.Monoidal.Projective
import SymplecticGeometry.CategoryTheory.Preadditive.Projective.Latching
import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.CategoryTheory.MorphismProperty.Cokernel
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Latching maps of a flow module of complexes with cofibrant factors

Let `W` be a flow module of cochain complexes of modules over a commutative ring, and `s` a stratum
of `W` at a triple `t` (for the support of `W` with respect to `IsZero`). When the factors of
`s` are cofibrant in the sense of `FlowModule.IsCofibrant` [Pardon2016, §7.4]:

* `W.totalObj s` is projective in each degree, as soon as the objects `W.obj t'` at the factors
  `t'` of `s` are (`FlowModule.projective_totalObj_X`);
* when the strata of `W` below `s` are finitely many, the latching map of `W` at `s`
  (`FlowModule.stratumLatchingMap`) is in each degree a monomorphism with projective cokernel, as
  soon as the boundary inclusions of `W` at the factors of `s` are
  (`FlowModule.mono_stratumLatchingMap_f`, `FlowModule.projective_cokernel_stratumLatchingMap_f`).

Both are proved by induction on the number of factors of `s`. With one factor `u`, the latching
map is the boundary inclusion of `W` at `u`
(`FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion`) and `W.totalObj s` is `W.obj u`. With
more, `s` is the product of a stratum with one factor and a stratum of the remaining factors
(`Stratum.exists_prod_eq_of_lt`); `W.totalObj s` is the tensor product of their objects
(`FlowModule.totalObjProdIso`), projective in each degree by
`HomologicalComplex.projective_tensorObj_X`, and the latching map is the pushout-product of
theirs (`FlowModule.stratumLatchingMapProdIso`), a monomorphism with projective cokernel in each
degree by `HomologicalComplex.mono_pushoutProduct_hom_f` and
`HomologicalComplex.projective_cokernel_pushoutProduct_hom_f`.

When the strata of `W` at `t` are finitely many, the latching maps of the boundary diagram
`W.boundaryDiagram IsZero t`, evaluated in a degree `n`, are therefore monomorphisms with
projective cokernels (`FlowModule.mono_latchingMap_boundaryDiagram_comp_eval`,
`FlowModule.projective_cokernel_latchingMap_boundaryDiagram_comp_eval`), as
`CategoryTheory.projective_colimit_of_mono_of_projective_cokernel` asks of the diagram
`W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n`. The latching map of that diagram
is the degree `n` part of the latching map of the boundary diagram
(`CategoryTheory.Functor.latchingMapCompArrowIso`), which is that of `W` at the stratum
(`FlowModule.stratumLatchingMapArrowIso`).

Hence the boundary colimit of `W` at `t` is projective in each degree as soon as `W` has finitely
many strata at `t` and the boundary inclusions of `W` at the triples that precede `t` in
`FlowModule.factorLT W IsZero` are monomorphisms with projective cokernels in each degree
(`FlowModule.projective_boundaryColimit_X`). Unlike
`FlowModule.IsCofibrant.projective_boundaryColimit`, this needs nothing at `t` itself, so it can
serve in an induction over `FlowModule.factorLT`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory ObjectProperty

universe w v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {R : Type w} [CommRing R]
  {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)} {empty : _ → Prop} {t : Triple P}

/-- The latching object of a flow module of complexes of modules at a stratum `s` exists when the
strata of `W` below `s` are finitely many. -/
instance hasColimit_iicDiagram_latchingDiagram (s : W.strata empty t) [Finite (Set.Iic s)] :
    HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤) :=
  have := HasColimitsOfShape.of_small.{w, w} (ModuleCat.{w} R) (Set.Iio (⊤ : Set.Iic s))
  inferInstance

/-- The object of a flow module of complexes of modules along a stratum `s` is projective in each
degree when the objects at the factors of `s` are [Pardon2016, §7.4]. -/
theorem projective_totalObj_X (s : Stratum t)
    (hproj : ∀ t' ∈ s.factors, ∀ n, Projective ((W.obj t').X n)) (n : ℤ) :
    Projective ((W.totalObj s).X n) := by
  induction hm : s.m using Nat.strong_induction_on generalizing t n with
  | _ m ih =>
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨t₁, t₂, h, s₁, s₂, hm₁, rfl⟩ := s.exists_prod_eq_of_lt ⟨1, by omega⟩
      Nat.one_pos (show 1 < _ by omega)
    replace hm₁ : s₁.m = 1 := hm₁
    simp only [Stratum.m_prod] at hm
    simp only [Stratum.factors_prod, List.mem_append] at hproj
    have := fun n ↦ ih s₁.m (by omega) s₁ (fun t' ht' ↦ hproj t' (Or.inl ht')) n rfl
    have := fun n ↦ ih s₂.m (by omega) s₂ (fun t' ht' ↦ hproj t' (Or.inr ht')) n rfl
    have : Module.Projective R ((W.totalObj s₁ ⊗ W.totalObj s₂).X n) :=
      HomologicalComplex.projective_tensorObj_X _ _ n
    exact Projective.of_iso ((HomologicalComplex.eval _ _ n).mapIso
      (W.totalObjProdIso h s₁ s₂)).symm
      (ModuleCat.projective_of_categoryTheory_projective
        ((W.totalObj s₁ ⊗ W.totalObj s₂).X n))
  · obtain ⟨u, e⟩ := List.length_eq_one_iff.1 (s.length_factors.trans
      (by have := s.one_le_m; omega))
    exact Projective.of_iso ((HomologicalComplex.eval _ _ n).mapIso
      (W.totalObjIsoOfFactorsEqSingleton e)).symm (hproj u (by simp [e]) n)

variable [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)]

/-- The induction on the number of factors behind `FlowModule.mono_stratumLatchingMap_f` and
`FlowModule.projective_cokernel_stratumLatchingMap_f`. -/
private theorem monoWithCokernel_stratumLatchingMap_f (m : ℕ) :
    ∀ {t : Triple P} (s : W.strata IsZero t) [Finite (Set.Iic s)], s.val.m = m →
      (∀ t' ∈ s.val.factors, ∀ n,
        (isProjective _).monoWithCokernel ((W.boundaryInclusion IsZero t').f n)) →
      ∀ n, (isProjective _).monoWithCokernel ((W.stratumLatchingMap IsZero s).f n) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t s _ hm hW n
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨t₁, t₂, h, s₁, s₂, hm₁, hs⟩ := s.val.exists_prod_eq_of_lt ⟨1, by omega⟩
      Nat.one_pos (show 1 < _ by omega)
    replace hm₁ : s₁.m = 1 := hm₁
    obtain ⟨h₁, h₂⟩ := (prod_mem_strata_iff h).1 (hs ▸ s.prop)
    obtain rfl : strataProdMk h ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ = s := Subtype.ext hs
    simp only [Stratum.m_prod] at hm
    simp only [Stratum.factors_prod, List.mem_append] at hW
    have := finite_Iic_left_of_finite_Iic_strataProdMk h ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    have := finite_Iic_right_of_finite_Iic_strataProdMk h ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    have h₁' := fun n ↦
      ih s₁.m (by omega) ⟨s₁, h₁⟩ rfl (fun t' ht' ↦ hW t' (Or.inl ht')) n
    have h₂' := fun n ↦
      ih s₂.m (by omega) ⟨s₂, h₂⟩ rfl (fun t' ht' ↦ hW t' (Or.inr ht')) n
    have := fun n ↦ ((mem_monoWithCokernel_iff _).1 (h₁' n)).1
    have := fun n ↦ ((mem_monoWithCokernel_iff _).1 (h₁' n)).2
    have := fun n ↦ ((mem_monoWithCokernel_iff _).1 (h₂' n)).1
    have := fun n ↦ ((mem_monoWithCokernel_iff _).1 (h₂' n)).2
    exact ((isProjective _).monoWithCokernel.arrow_iso_iff
      ((HomologicalComplex.eval _ _ n).mapArrow.mapIso
        (W.stratumLatchingMapProdIso IsZero h ⟨s₁, h₁⟩ ⟨s₂, h₂⟩).symm)).1
      ((mem_monoWithCokernel_iff _).2 ⟨HomologicalComplex.mono_pushoutProduct_hom_f _ _ n,
        HomologicalComplex.projective_cokernel_pushoutProduct_hom_f _ _ n⟩)
  · obtain ⟨u, e⟩ := List.length_eq_one_iff.1 (s.val.length_factors.trans
      (by have := s.val.one_le_m; omega))
    exact ((isProjective _).monoWithCokernel.arrow_iso_iff
      ((HomologicalComplex.eval _ _ n).mapArrow.mapIso
        (W.stratumLatchingMapArrowIsoBoundaryInclusion IsZero e).symm)).1 (hW u (by simp [e]) n)

section Latching

variable (s : W.strata IsZero t) [Finite (Set.Iic s)]
  (hmono : ∀ t' ∈ s.val.factors, ∀ n, Mono ((W.boundaryInclusion IsZero t').f n))
  (hcok : ∀ t' ∈ s.val.factors, ∀ n,
    Projective (cokernel ((W.boundaryInclusion IsZero t').f n)))

include hmono hcok

/-- The latching map of a flow module of complexes of modules at a stratum `s`, below which `W`
has finitely many strata, is a monomorphism in each degree when the boundary inclusions of `W`
at the factors of `s` are monomorphisms with projective cokernels in each degree
[Pardon2016, §7.4]. -/
theorem mono_stratumLatchingMap_f (n : ℤ) : Mono ((W.stratumLatchingMap IsZero s).f n) :=
  ((mem_monoWithCokernel_iff _).1 (monoWithCokernel_stratumLatchingMap_f _ s rfl
    (fun t' ht' n ↦ (mem_monoWithCokernel_iff _).2 ⟨hmono t' ht' n, hcok t' ht' n⟩) n)).1

/-- The latching map of a flow module of complexes of modules at a stratum `s`, below which `W`
has finitely many strata, has projective cokernel in each degree when the boundary inclusions of
`W` at the factors of `s` are monomorphisms with projective cokernels in each degree
[Pardon2016, §7.4]. -/
theorem projective_cokernel_stratumLatchingMap_f (n : ℤ) :
    Projective (cokernel ((W.stratumLatchingMap IsZero s).f n)) :=
  ((mem_monoWithCokernel_iff _).1 (monoWithCokernel_stratumLatchingMap_f _ s rfl
    (fun t' ht' n ↦ (mem_monoWithCokernel_iff _).2 ⟨hmono t' ht' n, hcok t' ht' n⟩) n)).2

end Latching

/-! ### The boundary diagram in one degree -/

section Boundary

variable (hfin : (W.strata IsZero t).Finite) (b : W.boundaryStrata IsZero t)
  (hmono : ∀ t' ∈ b.val.factors, ∀ n, Mono ((W.boundaryInclusion IsZero t').f n))
  (hcok : ∀ t' ∈ b.val.factors, ∀ n,
    Projective (cokernel ((W.boundaryInclusion IsZero t').f n)))
  (n : ℤ)
  [HasColimit ((W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n).latchingDiagram b)]

include hfin hmono hcok

/-- The two statements of `FlowModule.mono_latchingMap_boundaryDiagram_comp_eval` and
`FlowModule.projective_cokernel_latchingMap_boundaryDiagram_comp_eval`, through the isomorphism of
arrows between the latching map of the boundary diagram at `b`, evaluated in degree `n`, and the
degree `n` part of the latching map of `W` at `b` as a stratum of `W`. -/
private lemma mono_and_projective_cokernel_latchingMap_boundaryDiagram_comp_eval :
    Mono ((W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n).latchingMap b) ∧
      Projective (cokernel
        ((W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n).latchingMap b)) := by
  have := hfin.to_subtype
  have : Finite (W.boundaryStrata IsZero t) :=
    (hfin.subset fun _ hx ↦ (mem_boundaryStrata_iff.1 hx).1).to_subtype
  let s : W.strata IsZero t := ⟨b.val, (mem_boundaryStrata_iff.1 b.prop).1⟩
  have := HasColimitsOfShape.of_small.{w, w} (ModuleCat.{w} R) (Set.Iio b)
  have h : (isProjective _).monoWithCokernel
      ((HomologicalComplex.eval _ _ n).map ((W.boundaryDiagram IsZero t).latchingMap b)) :=
    ((isProjective _).monoWithCokernel.arrow_iso_iff
      ((HomologicalComplex.eval _ _ n).mapArrow.mapIso
        (W.stratumLatchingMapArrowIso IsZero (s := s) b.prop))).1
      ((mem_monoWithCokernel_iff _).2 ⟨mono_stratumLatchingMap_f s hmono hcok n,
        projective_cokernel_stratumLatchingMap_f s hmono hcok n⟩)
  exact (mem_monoWithCokernel_iff _).1 (((isProjective _).monoWithCokernel.arrow_iso_iff
    (Functor.latchingMapCompArrowIso (W.boundaryDiagram IsZero t)
      (HomologicalComplex.eval _ _ n) b).symm).1 h)

/-- When a flow module `W` of complexes of modules has finitely many strata at `t`, the latching
map at a boundary stratum `b` of the boundary diagram of `W` at `t`, evaluated in degree `n`, is a
monomorphism if the boundary inclusions of `W` at the factors of `b` are monomorphisms with
projective cokernels in each degree [Pardon2016, §7.4]. This is one hypothesis of
`CategoryTheory.projective_colimit_of_mono_of_projective_cokernel`. -/
theorem mono_latchingMap_boundaryDiagram_comp_eval :
    Mono ((W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n).latchingMap b) :=
  (mono_and_projective_cokernel_latchingMap_boundaryDiagram_comp_eval
    hfin b hmono hcok n).1

/-- When a flow module `W` of complexes of modules has finitely many strata at `t`, the latching
map at a boundary stratum `b` of the boundary diagram of `W` at `t`, evaluated in degree `n`, has
projective cokernel if the boundary inclusions of `W` at the factors of `b` are monomorphisms
with projective cokernels in each degree [Pardon2016, §7.4]. This is one hypothesis of
`CategoryTheory.projective_colimit_of_mono_of_projective_cokernel`. -/
theorem projective_cokernel_latchingMap_boundaryDiagram_comp_eval :
    Projective (cokernel
      ((W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n).latchingMap b)) :=
  (mono_and_projective_cokernel_latchingMap_boundaryDiagram_comp_eval
    hfin b hmono hcok n).2

end Boundary

/-- The boundary colimit of a flow module `W` of complexes of modules at a triple `t`, at which
`W` has finitely many strata, is projective in each degree when, at every triple `t'` that
precedes `t` in the order `FlowModule.factorLT W IsZero`, the boundary inclusion of `W` is a
monomorphism with projective cokernel in each degree [Pardon2016, §7.4].

Unlike `FlowModule.IsCofibrant.projective_boundaryColimit`, this asks nothing of `W` at `t`
itself. In degree `n`, the boundary colimit is the colimit of the boundary diagram evaluated in
degree `n`, whose latching maps are monomorphisms with projective cokernels
(`FlowModule.mono_latchingMap_boundaryDiagram_comp_eval`,
`FlowModule.projective_cokernel_latchingMap_boundaryDiagram_comp_eval`), so that
`CategoryTheory.projective_colimit_of_mono_of_projective_cokernel` applies. -/
theorem projective_boundaryColimit_X (hfin : (W.strata IsZero t).Finite)
    (hmono : ∀ t', W.factorLT IsZero t' t → ∀ n, Mono ((W.boundaryInclusion IsZero t').f n))
    (hcok : ∀ t', W.factorLT IsZero t' t → ∀ n,
      Projective (cokernel ((W.boundaryInclusion IsZero t').f n)))
    (n : ℤ) : Projective ((W.boundaryColimit IsZero t).X n) := by
  have : Finite (W.boundaryStrata IsZero t) :=
    (hfin.subset fun _ hx ↦ (mem_boundaryStrata_iff.1 hx).1).to_subtype
  have := HasColimitsOfShape.of_small.{w, w} (ModuleCat.{w} R) (W.boundaryStrata IsZero t)
  have (b : W.boundaryStrata IsZero t) :=
    HasColimitsOfShape.of_small.{w, w} (ModuleCat.{w} R) (Set.Iio b)
  have (b : W.boundaryStrata IsZero t) :=
    mono_latchingMap_boundaryDiagram_comp_eval hfin b
      (fun t' ht' ↦ hmono t' (factorLT_of_mem_factors b.prop ht'))
      (fun t' ht' ↦ hcok t' (factorLT_of_mem_factors b.prop ht')) n
  have (b : W.boundaryStrata IsZero t) :=
    projective_cokernel_latchingMap_boundaryDiagram_comp_eval hfin b
      (fun t' ht' ↦ hmono t' (factorLT_of_mem_factors b.prop ht'))
      (fun t' ht' ↦ hcok t' (factorLT_of_mem_factors b.prop ht')) n
  exact Projective.of_iso
    (preservesColimitIso (HomologicalComplex.eval _ _ n) (W.boundaryDiagram IsZero t)).symm
    (projective_colimit_of_mono_of_projective_cokernel
      (F := W.boundaryDiagram IsZero t ⋙ HomologicalComplex.eval _ _ n))

end FlowModule

end SymplecticGeometry

end

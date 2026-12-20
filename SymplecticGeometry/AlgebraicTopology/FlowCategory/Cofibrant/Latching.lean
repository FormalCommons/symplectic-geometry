/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Basic
public import SymplecticGeometry.CategoryTheory.Limits.Latching
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Face

/-!
# The latching map of a flow module at a stratum

For a flow module `W`, a predicate `empty` on the objects of its category and a stratum `s` of `W`
at a triple `t` (`s : W.strata empty t`), the latching map of `W` at `s` is the map to
`W.totalObj s` from the colimit of the objects `W.totalObj s'` over the strata `s'` of `W` at `t`
with `s' < s`, along the maps `FlowModule.stratumMap` [Pardon2016, §7.4]. It is the latching map,
in the sense of Reedy diagrams [Hovey1999, §5.1], at the top element `s` of the restriction of
`FlowModule.totalObjFunctor W t` to the strata of `W` below `s`.

Each stratum of `W` below a boundary stratum is a boundary stratum
(`FlowModule.mem_boundaryStrata_of_le`), so at a boundary stratum `s` the latching map of `W` is
also that of the boundary diagram `FlowModule.boundaryDiagram W empty t` at `s`, by
`CategoryTheory.Functor.latchingMapArrowIso`.

At a stratum `s` with a single factor `u`, the latching map of `W` is the boundary inclusion of
`W` at `u`: removing the vertices that `s` misses one at a time by `Stratum.face` carries the
strata of `u` onto the strata of `t` below `s`, keeping their factors and the maps of `W`
between them (`FlowModule.stratumMap_face`), and the top stratum of `u` onto `s`.

## Main definitions and results

* `FlowModule.iicDiagram W empty s`: the functor `s' ↦ W.totalObj s'` on the strata of `W` at `t`
  below `s`, a poset whose top element is `s`.
* `FlowModule.stratumLatchingMap W empty s`: the latching map of `FlowModule.iicDiagram W empty s`
  at its top element, a map to `W.totalObj s`. As it is reducible, `Functor.ι_latchingMap` says
  that it restricts to `FlowModule.stratumMap` on every stratum of `W` strictly below `s`.
* `FlowModule.stratumLatchingMapArrowIso W empty hs`: for a stratum `s` of `W` that is a boundary
  stratum, the latching map of `W` at `s` is isomorphic as an arrow to the latching map of
  `FlowModule.boundaryDiagram W empty t` at `s`, by the identity of `W.totalObj s` on targets
  (`FlowModule.stratumLatchingMapArrowIso_hom_right`), and on latching objects by the colimit
  injections (`FlowModule.ι_stratumLatchingMapArrowIso_hom_left` and its inverse).
* `FlowModule.exists_orderEmbedding_of_factors_eq_singleton`, `FlowModule.singleFactorEmbedding`:
  for a stratum `s` of `t` with the single factor `u`, an order embedding of the strata of `u`
  into those of `t`, onto the strata below `s`, that keeps factors, sends the top stratum to `s`
  and is compatible with the maps of `W`.
* `FlowModule.boundaryStrataOrderIsoIio e`: for such a stratum `s` of `W`, the order
  isomorphism from the boundary strata of `W` at `u` to the strata of `W` strictly below `s`.
* `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion W empty e`: the latching map of `W` at
  such a stratum `s` is isomorphic as an arrow to `FlowModule.boundaryInclusion W empty u`, by
  `FlowModule.totalObjIsoOfFactorsEqSingleton` (`W.totalObj s ≅ W.obj u`) on targets.

## Implementation notes

The latching objects are taken under `HasColimit` hypotheses on their diagrams, as the boundary
colimit is in `FlowCategory/Cofibrant/Basic.lean`.

The induction on the vertices that a stratum with a single factor misses follows the proof of
`Stratum.exists_le_factors_eq_of_m_eq_one`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [M. Hovey, *Model categories*][Hovey1999], §5.1, for latching objects.
-/

public section

open CategoryTheory Limits

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) {t : Triple P}

/-- The objects of a flow module `W` along the strata of `W` at `t` below a stratum `s` of `W`:
the restriction of `FlowModule.totalObjFunctor W t` to `Set.Iic s`, a poset whose top element is
`s`. -/
-- An `abbrev` with explicit fields, as `FlowModule.boundaryDiagram` is, so that its objects are
-- `W.totalObj s'.val.val` at reducible transparency.
noncomputable abbrev iicDiagram (s : W.strata empty t) : Set.Iic s ⥤ C where
  obj s' := W.totalObj s'.val.val
  map f := W.stratumMap (leOfHom f)

/-- The latching map of a flow module `W` at a stratum `s` of `W` [Pardon2016, §7.4]: the map to
`W.totalObj s` from the colimit of the objects `W.totalObj s'` over the strata `s'` of `W` with
`s' < s`, that is, the latching map of `FlowModule.iicDiagram W empty s` at its top element. -/
noncomputable abbrev stratumLatchingMap (s : W.strata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)] :
    (W.iicDiagram empty s).latchingObj ⊤ ⟶ W.totalObj s.val :=
  (W.iicDiagram empty s).latchingMap ⊤

variable {W empty} in
/-- For a boundary stratum `s` of `W`, the strata of `W` below `s` as boundary strata. -/
def iicToBoundaryStrata {s : W.strata empty t} (hs : s.val ∈ W.boundaryStrata empty t) :
    Set.Iic s ↪o W.boundaryStrata empty t :=
  OrderEmbedding.ofMapLEIff
    (fun s' ↦ ⟨s'.val.val, mem_boundaryStrata_of_le s'.val.property s'.property hs⟩)
    fun _ _ ↦ Iff.rfl

variable {W empty} in
@[simp]
lemma coe_iicToBoundaryStrata_apply {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t) (s' : Set.Iic s) :
    (iicToBoundaryStrata hs s' : Stratum t) = s'.val.val :=
  (rfl)

variable {W empty} in
/-- Every boundary stratum below `s` is the image of a stratum of `W` below `s`. -/
lemma exists_iicToBoundaryStrata_eq {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t) (r : W.boundaryStrata empty t)
    (hr : r < ⟨s.val, hs⟩) : ∃ s', iicToBoundaryStrata hs s' = r :=
  ⟨⟨⟨r.val, (mem_boundaryStrata_iff.1 r.property).1⟩, hr.le⟩, rfl⟩

/-- For a stratum `s` of `W` that is a boundary stratum, the latching map of `W` at `s` is
isomorphic as an arrow to the latching map of the boundary diagram `W.boundaryDiagram empty t` at
`s`, by the identity of `W.totalObj s` on targets: the strata of `W` strictly below `s` are the
boundary strata strictly below `s`. -/
noncomputable def stratumLatchingMapArrowIso {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    Arrow.mk (W.stratumLatchingMap empty s) ≅
      Arrow.mk ((W.boundaryDiagram empty t).latchingMap ⟨s.val, hs⟩) :=
  Functor.latchingMapArrowIso (F := W.boundaryDiagram empty t) (G := W.iicDiagram empty s)
    (b := ⊤) (b' := ⟨s.val, hs⟩)
    (iicToBoundaryStrata hs) rfl (exists_iicToBoundaryStrata_eq hs) (Iso.refl _)

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_hom_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    (W.stratumLatchingMapArrowIso empty hs).hom.right = 𝟙 _ :=
  (Functor.latchingMapArrowIso_hom_right _ _ _ _).trans
    ((Category.id_comp _).trans (eqToHom_refl _ _))

variable {W empty} in
@[simp]
lemma stratumLatchingMapArrowIso_inv_right {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)] :
    (W.stratumLatchingMapArrowIso empty hs).inv.right = 𝟙 _ :=
  (Functor.latchingMapArrowIso_inv_right _ _ _ _).trans
    ((Category.comp_id _).trans (eqToHom_refl _ _))

variable {W empty} in
/-- On the colimit injection at a stratum `j` of `W` strictly below `s`, the map of latching
objects of `FlowModule.stratumLatchingMapArrowIso` is the colimit injection at `j` as a boundary
stratum. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIso_hom_left {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)]
    (j : Set.Iio (⊤ : Set.Iic s)) :
    colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j ≫
        (W.stratumLatchingMapArrowIso empty hs).hom.left =
      colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
        ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
          j.property⟩ :=
  (Functor.ι_latchingMapArrowIso_hom_left _ _ _ _ j).trans (Category.id_comp _)

variable {W empty} in
/-- On the colimit injection at a boundary stratum `j` strictly below `s`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIso` is the colimit injection at `j` as a
stratum of `W` below `s`. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIso_inv_left {s : W.strata empty t}
    (hs : s.val ∈ W.boundaryStrata empty t)
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)]
    (j : Set.Iio (⊤ : Set.Iic s)) :
    colimit.ι ((W.boundaryDiagram empty t).latchingDiagram ⟨s.val, hs⟩)
          ⟨⟨j.val.val.val, mem_boundaryStrata_of_le j.val.val.property j.val.property hs⟩,
            j.property⟩ ≫
        (W.stratumLatchingMapArrowIso empty hs).inv.left =
      colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) j := by
  rw [← cancel_mono (W.stratumLatchingMapArrowIso empty hs).hom.left]
  simp

/-! ### A stratum with a single factor -/

variable {W} in
/-- For a stratum `s` of `t` with the single factor `u`, there is an order embedding `g` of the
strata of `u` into the strata of `t`, a composite of the face maps `Stratum.face` at the vertices
that `s` misses, such that `g` keeps the factors of each stratum, sends the top stratum of `u` to
`s`, has every stratum below `s` in its range, and carries the maps of `W` between strata of `u`
to those between their images, after the identifications of the objects along strata with the
same factors. -/
theorem exists_orderEmbedding_of_factors_eq_singleton {s : Stratum t} {u : Triple P}
    (e : s.factors = [u]) :
    ∃ (g : Stratum u ↪o Stratum t) (hg : ∀ r, (g r).factors = r.factors),
      g (Stratum.top u) = s ∧ (∀ r ≤ s, ∃ r', g r' = r) ∧
        ∀ {r r' : Stratum u} (h : r ≤ r'), W.stratumMap (g.le_iff_le.2 h) =
          eqToHom (W.totalObj_eq_of_factors_eq (hg r)) ≫ W.stratumMap h ≫
            eqToHom (W.totalObj_eq_of_factors_eq (hg r')).symm := by
  generalize hd : t.n - s.ℓ = d
  induction d using Nat.strong_induction_on generalizing t with
  | _ d ih =>
  have hm : s.m = 1 := by rw [← Stratum.length_factors, e, List.length_singleton]
  rcases Nat.lt_or_ge s.ℓ t.n with hℓ | hℓ
  · obtain ⟨v, hv⟩ := s.exists_notMem_vertices_of_ℓ_lt hℓ
    have h₀ : 0 < (v : ℕ) := Fin.pos_iff_ne_zero.2 (s.ne_zero_of_notMem_vertices hv)
    have h₁ : (v : ℕ) < t.n := Fin.val_lt_last (s.ne_last_of_notMem_vertices hv)
    have hf := Triple.isFace_face t v h₀ h₁
    obtain ⟨s₀, rfl⟩ := (Stratum.exists_face_eq_iff hf s).2 fun x hx ↦
      hv ((Stratum.mem_vertices _).2 ⟨x, Fin.ext hx⟩)
    rw [Stratum.factors_face] at e
    rw [Stratum.ℓ_face] at hd hℓ
    obtain ⟨g, hg, hgtop, hgr, hgm⟩ := ih (t.n - 1 - s₀.ℓ) (by omega) e rfl
    refine ⟨g.trans (OrderEmbedding.ofMapLEIff (Stratum.face hf)
        fun _ _ ↦ Stratum.face_le_face_iff hf),
      fun r ↦ (Stratum.factors_face hf _).trans (hg r), congrArg (Stratum.face hf) hgtop,
      fun r hr ↦ ?_, fun {r r'} h ↦ ?_⟩
    · obtain ⟨r₀, rfl⟩ := (Stratum.exists_face_eq_iff hf r).2 fun x hx ↦
        Stratum.notMem_vertices_face hf s₀
          (Stratum.vertices_subset_of_le hr ((Stratum.mem_vertices _).2 ⟨x, Fin.ext hx⟩))
      obtain ⟨r', hr'⟩ := hgr r₀ ((Stratum.face_le_face_iff hf).1 hr)
      exact ⟨r', congrArg (Stratum.face hf) hr'⟩
    · refine (W.stratumMap_face hf (g.le_iff_le.2 h)).trans ?_
      rw [hgm h]
      simp
  · obtain rfl := s.eq_top_of_m_eq_one_of_ℓ_eq hm (le_antisymm s.ℓ_le hℓ)
    rw [Stratum.factors_top, List.singleton_inj] at e
    subst e
    refine ⟨RelEmbedding.refl _, fun r ↦ by rw [RelEmbedding.refl_apply],
      RelEmbedding.refl_apply _ _,
      fun r _ ↦ ⟨r, RelEmbedding.refl_apply _ _⟩, fun _ ↦ ?_⟩
    -- `RelEmbedding.refl _ r` is `r` only up to unfolding, so the identifications of objects are
    -- the identity by an argument that holds for all proofs of `X = X`.
    have key (a b : Stratum t) (h : a ≤ b) (e₁ : W.totalObj a = W.totalObj a)
        (e₂ : W.totalObj b = W.totalObj b) :
        W.stratumMap h = eqToHom e₁ ≫ W.stratumMap h ≫ eqToHom e₂.symm := by
      simp
    exact key _ _ _ rfl rfl

section SingleFactor

variable {s : Stratum t} {u : Triple P} (e : s.factors = [u])

/-- For a stratum `s` of `t` with the single factor `u`, an order embedding of the strata of `u`
into the strata of `t`, chosen for the flow module `W`, that keeps factors, sends the top stratum
of `u` to `s`, has every stratum below `s` in its range, and is compatible with the maps of `W`
between strata, as `FlowModule.exists_orderEmbedding_of_factors_eq_singleton` gives. -/
noncomputable def singleFactorEmbedding : Stratum u ↪o Stratum t :=
  (exists_orderEmbedding_of_factors_eq_singleton (W := W) e).choose

/-- The object of a flow module along a stratum `s` with the single factor `u` is `W.obj u`. -/
noncomputable def totalObjIsoOfFactorsEqSingleton : W.totalObj s ≅ W.obj u :=
  eqToIso (W.totalObj_eq_of_factors_eq (e.trans Stratum.factors_top.symm)) ≪≫ W.totalObjTopIso u

variable {W}

/-- The embedding `FlowModule.singleFactorEmbedding` keeps the factors of each stratum. -/
lemma factors_singleFactorEmbedding (r : Stratum u) :
    (W.singleFactorEmbedding e r).factors = r.factors :=
  (exists_orderEmbedding_of_factors_eq_singleton (W := W) e).choose_spec.choose r

/-- The embedding `FlowModule.singleFactorEmbedding` sends the top stratum of `u` to `s`. -/
@[simp]
lemma singleFactorEmbedding_top : W.singleFactorEmbedding e (Stratum.top u) = s :=
  (exists_orderEmbedding_of_factors_eq_singleton (W := W) e).choose_spec.choose_spec.1

/-- Every stratum of `t` below `s` is in the range of `FlowModule.singleFactorEmbedding`. -/
lemma exists_singleFactorEmbedding_eq {r : Stratum t} (hr : r ≤ s) :
    ∃ r', W.singleFactorEmbedding e r' = r :=
  (exists_orderEmbedding_of_factors_eq_singleton (W := W) e).choose_spec.choose_spec.2.1 r hr

/-- The maps of `W` between the images of strata of `u` under
`FlowModule.singleFactorEmbedding` are those between the strata of `u`, after the identifications
of the objects along strata with the same factors. -/
lemma stratumMap_singleFactorEmbedding {r r' : Stratum u} (h : r ≤ r') :
    W.stratumMap ((W.singleFactorEmbedding e).le_iff_le.2 h) =
      eqToHom (W.totalObj_eq_of_factors_eq (factors_singleFactorEmbedding e r)) ≫
        W.stratumMap h ≫
          eqToHom (W.totalObj_eq_of_factors_eq (factors_singleFactorEmbedding e r')).symm :=
  (exists_orderEmbedding_of_factors_eq_singleton (W := W) e).choose_spec.choose_spec.2.2 h

/-- The maps of `W` from the images of strata `r` of `u` under
`FlowModule.singleFactorEmbedding` to `s` are the total maps of `W` along `r`, after the
identifications of the objects along `r` and its image, and along `s` and the top stratum of
`u`. -/
lemma eqToHom_comp_stratumMap_singleFactorEmbedding (r : Stratum u)
    (h : W.singleFactorEmbedding e r ≤ s) :
    eqToHom (W.totalObj_eq_of_factors_eq (factors_singleFactorEmbedding e r)).symm ≫
        W.stratumMap h =
      W.totalMap r ≫ (W.totalObjIsoOfFactorsEqSingleton e).inv := by
  rw [W.stratumMap_eq_comp_eqToHom ((W.singleFactorEmbedding e).le_iff_le.2 (Stratum.le_top r))
      (singleFactorEmbedding_top e) h, stratumMap_singleFactorEmbedding e (Stratum.le_top r),
    ← W.stratumMap_comp_totalObjTopIso_hom (Stratum.le_top r)]
  simp only [totalObjIsoOfFactorsEqSingleton, Iso.trans_inv, eqToIso.inv, Category.assoc,
    Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A commuting square of maps of `W` between strata of `t` and of `u`, with identifications
of the objects on its sides, in the form that the naturality of a family of `eqToHom` asks. -/
private lemma stratumMap_comp_eqToHom_of_eq {a b : Stratum t} {a' b' : Stratum u} {p : a ≤ b}
    {p' : a' ≤ b'} {e₁ : W.totalObj a = W.totalObj a'} {e₂ : W.totalObj b = W.totalObj b'}
    (H : W.stratumMap p = eqToHom e₁ ≫ W.stratumMap p' ≫ eqToHom e₂.symm) :
    W.stratumMap p ≫ eqToHom e₂ = eqToHom e₁ ≫ W.stratumMap p' := by
  simp [H]

variable {empty} {s : W.strata empty t} (e : s.val.factors = [u])

/-- The image under `FlowModule.singleFactorEmbedding` of a boundary stratum of `W` at `u`, as a
stratum of `W` at `t` strictly below `s`. -/
private noncomputable def boundaryStrataToIio (r : W.boundaryStrata empty u) :
    Set.Iio (⊤ : Set.Iic s) :=
  ⟨⟨⟨W.singleFactorEmbedding e r.val, mem_strata_iff.2 fun x hx ↦
        mem_strata_iff.1 (mem_boundaryStrata_iff.1 r.property).1 x
          (by rwa [factors_singleFactorEmbedding] at hx)⟩,
      ((W.singleFactorEmbedding e).le_iff_le.2 (Stratum.le_top r.val)).trans_eq
        (singleFactorEmbedding_top e)⟩,
    lt_of_le_of_ne le_top fun h ↦ (mem_boundaryStrata_iff.1 r.property).2
      ((W.singleFactorEmbedding e).injective
        ((congrArg (fun x : Set.Iic s ↦ x.val.val) h).trans (singleFactorEmbedding_top e).symm))⟩

/-- For a stratum `s` of `W` at `t` with the single factor `u`, the boundary strata of `W` at `u`
are order isomorphic to the strata of `W` at `t` strictly below `s`, by
`FlowModule.singleFactorEmbedding`. -/
noncomputable def boundaryStrataOrderIsoIio :
    W.boundaryStrata empty u ≃o Set.Iio (⊤ : Set.Iic s) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (boundaryStrataToIio e)
      fun _ _ ↦ (W.singleFactorEmbedding e).le_iff_le)
    fun j ↦ by
      obtain ⟨r, hr⟩ := exists_singleFactorEmbedding_eq (W := W) e (s := s.val) j.val.property
      have hrW : r ∈ W.strata empty u := mem_strata_iff.2 fun x hx ↦
        mem_strata_iff.1 j.val.val.property x
          (by rw [← hr, factors_singleFactorEmbedding]; exact hx)
      refine ⟨⟨r, mem_boundaryStrata_iff.2 ⟨hrW, ?_⟩⟩, Subtype.ext (Subtype.ext (Subtype.ext hr))⟩
      rintro rfl
      exact j.property.ne (Subtype.ext (Subtype.ext (hr.symm.trans (singleFactorEmbedding_top e))))

@[simp]
lemma coe_boundaryStrataOrderIsoIio_apply (r : W.boundaryStrata empty u) :
    ((boundaryStrataOrderIsoIio e r).val.val.val : Stratum t) = W.singleFactorEmbedding e r.val :=
  (rfl)

variable (W empty) in
/-- The latching map of a flow module `W` at a stratum `s` of `W` at `t` with the single factor
`u` is isomorphic as an arrow to the boundary inclusion of `W` at `u` [Pardon2016, §7.4], by
`FlowModule.totalObjIsoOfFactorsEqSingleton` on targets, and on latching objects by the colimit
injections along `FlowModule.boundaryStrataOrderIsoIio`
(`FlowModule.ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left`). -/
noncomputable def stratumLatchingMapArrowIsoBoundaryInclusion
    [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
    [HasColimit (W.boundaryDiagram empty u)] :
    Arrow.mk (W.stratumLatchingMap empty s) ≅ Arrow.mk (W.boundaryInclusion empty u) :=
  Iso.symm <| Arrow.isoMk
    (HasColimit.isoOfEquivalence (boundaryStrataOrderIsoIio e).equivalence
      (NatIso.ofComponents
        (fun r ↦ eqToIso (W.totalObj_eq_of_factors_eq (factors_singleFactorEmbedding e r.val)))
        fun {_ r₂} f ↦ stratumMap_comp_eqToHom_of_eq
          (e₂ := W.totalObj_eq_of_factors_eq (factors_singleFactorEmbedding e r₂.val))
          (stratumMap_singleFactorEmbedding e (leOfHom f))))
    (W.totalObjIsoOfFactorsEqSingleton e).symm
    (colimit.hom_ext fun r ↦ by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom,
        HasColimit.ι_isoOfEquivalence_hom_assoc, Functor.ι_latchingMap, ι_boundaryInclusion_assoc,
        Iso.symm_hom]
      exact eqToHom_comp_stratumMap_singleFactorEmbedding e r.val _)

section

variable [HasColimit ((W.iicDiagram empty s).latchingDiagram ⊤)]
  [HasColimit (W.boundaryDiagram empty u)]

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_hom_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).hom.right =
      (W.totalObjIsoOfFactorsEqSingleton e).hom := by
  simp [stratumLatchingMapArrowIsoBoundaryInclusion]

@[simp]
lemma stratumLatchingMapArrowIsoBoundaryInclusion_inv_right :
    (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.right =
      (W.totalObjIsoOfFactorsEqSingleton e).inv := by
  simp [stratumLatchingMapArrowIsoBoundaryInclusion]

/-- On the colimit injection at a boundary stratum `r` of `W` at `u`, the inverse map of
latching objects of `FlowModule.stratumLatchingMapArrowIsoBoundaryInclusion` is the colimit
injection at the image of `r` under `FlowModule.boundaryStrataOrderIsoIio`, after the
identification of the objects along `r` and along its image. -/
@[reassoc (attr := simp)]
lemma ι_stratumLatchingMapArrowIsoBoundaryInclusion_inv_left (r : W.boundaryStrata empty u) :
    colimit.ι (W.boundaryDiagram empty u) r ≫
        (W.stratumLatchingMapArrowIsoBoundaryInclusion empty e).inv.left =
      eqToHom (W.totalObj_eq_of_factors_eq ((congrArg Stratum.factors
          (coe_boundaryStrataOrderIsoIio_apply e r)).trans
            (factors_singleFactorEmbedding e r.val))).symm ≫
        colimit.ι ((W.iicDiagram empty s).latchingDiagram ⊤) (boundaryStrataOrderIsoIio e r) :=
  HasColimit.ι_isoOfEquivalence_hom _ _ r

end

end SingleFactor

end FlowModule

end SymplecticGeometry

end

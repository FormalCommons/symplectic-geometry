/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The boundary colimit of a flow module, and cofibrant flow modules

For a flow module `W` in a monoidal category `C`, a predicate `empty` on the objects of `C` and a
triple `t`, the boundary colimit of `W` at `t` is the colimit of the objects `W.totalObj s` over
the strata `s` of `W` at `t` other than the top stratum, along the maps `FlowModule.stratumMap`
between them [Pardon2016, §7.4]. The total maps
`FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t` are compatible with these maps, so they induce
the boundary inclusion from the boundary colimit to `W.obj t`.

For flow modules of cochain complexes of modules over a commutative ring, with `IsZero` as the
predicate `empty`, a flow module is cofibrant [Pardon2016, §7.4] when every object is projective
in each degree, and in each degree every boundary inclusion is a monomorphism, that is an
injective linear map, with projective cokernel.

## Main definitions and results

* `FlowModule.boundaryStrata W empty t`: the strata of `W` at `t` other than the top stratum;
  `FlowModule.boundaryStrata_eq_empty_of_notMem`: there are none at a triple outside the support.
* `FlowModule.boundaryDiagram W empty t`: the functor `s ↦ W.totalObj s` on the boundary strata,
  the restriction of `FlowModule.totalObjFunctor W t`.
* `FlowModule.boundaryColimit W empty t`: its colimit, with the extensionality lemma
  `FlowModule.boundaryColimit.hom_ext` for maps out of it.
* `FlowModule.boundaryInclusion W empty t : W.boundaryColimit empty t ⟶ W.obj t`, induced by the
  total maps; `FlowModule.ι_boundaryInclusion` says that it restricts to `FlowModule.totalMap`
  on every boundary stratum.
* `FlowModule.prod_eq_ι_comp_boundaryInclusion`, `FlowModule.face_eq_ι_comp_boundaryInclusion`:
  a product map or a face map of `W` whose sources lie in the support factors through the
  boundary inclusion, by the colimit injection at the boundary stratum
  `FlowModule.prod_top_mem_boundaryStrata` or `FlowModule.face_top_mem_boundaryStrata` gives.
* `FlowModule.IsCofibrant W`: the cofibrant flow modules of cochain complexes of modules, and
  `FlowModule.isCofibrant_of_isZero`: a flow module whose objects are all zero is cofibrant.

## Implementation notes

The boundary colimit is taken under a `HasColimit` hypothesis on its diagram, which is indexed
by a type in the universe of the generators. Mathlib's monoidal structure on cochain complexes of
modules (`HomologicalComplex.monoidalCategory`) asks for modules in the universe of the ring, so
these colimits exist whenever that universe contains the one of the generators; the example at
the end of the file takes both the same. `FlowModule.IsCofibrant` takes the hypothesis for every
triple.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) (t : Triple P)

/-! ### The boundary colimit -/

/-- The boundary strata of a flow module `W` at a triple `t`: the strata of `W` at `t`, those
whose factors lie in the support of `W`, other than the top stratum of `t`. -/
def boundaryStrata : Set (Stratum t) :=
  {s | s ∈ W.strata empty t ∧ s ≠ Stratum.top t}

variable {W empty t} in
/-- A stratum is a boundary stratum of `W` when it is a stratum of `W` other than the top one. -/
lemma mem_boundaryStrata_iff {s : Stratum t} :
    s ∈ W.boundaryStrata empty t ↔ s ∈ W.strata empty t ∧ s ≠ Stratum.top t := Iff.rfl

variable {W empty t} in
/-- A flow module has no boundary strata at a triple outside its support. -/
theorem boundaryStrata_eq_empty_of_notMem (ht : t ∉ W.support empty) :
    W.boundaryStrata empty t = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs ↦ by
    simpa [strata_eq_empty_iff.2 ht] using (mem_boundaryStrata_iff.1 hs).1

/-- The objects of a flow module `W` along its boundary strata at `t`: the restriction of
`FlowModule.totalObjFunctor W t` to the poset `FlowModule.boundaryStrata W empty t`. -/
@[expose, simps!]
noncomputable def boundaryDiagram : W.boundaryStrata empty t ⥤ C :=
  (Subtype.val_monotone _).functor ⋙ W.totalObjFunctor t

/-- The boundary colimit of a flow module `W` at a triple `t` [Pardon2016, §7.4]: the colimit of
the objects `W.totalObj s` over the strata `s` of `W` at `t` other than the top stratum. -/
noncomputable abbrev boundaryColimit [HasColimit (W.boundaryDiagram empty t)] : C :=
  colimit (W.boundaryDiagram empty t)

variable {W empty t} in
/-- Two maps out of the boundary colimit are equal when they agree on every boundary stratum. -/
@[ext]
theorem boundaryColimit.hom_ext [HasColimit (W.boundaryDiagram empty t)] {X : C}
    {f g : W.boundaryColimit empty t ⟶ X}
    (h : ∀ s, colimit.ι (W.boundaryDiagram empty t) s ≫ f =
      colimit.ι (W.boundaryDiagram empty t) s ≫ g) : f = g :=
  colimit.hom_ext h

/-- The boundary inclusion of a flow module `W` at a triple `t`: the map from the boundary colimit
to `W.obj t` that restricts to the total map `FlowModule.totalMap W s` on every boundary stratum
`s`. -/
noncomputable def boundaryInclusion [HasColimit (W.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W.obj t :=
  colimit.desc _
    { pt := W.obj t
      ι :=
        { app s := W.totalMap s.val
          naturality _ _ f := by
            simp only [boundaryDiagram_map, Functor.const_obj_map]
            exact (W.stratumMap_comp_totalMap (leOfHom f)).trans (Category.comp_id _).symm } }

/-- The boundary inclusion restricts to the total map on every boundary stratum. -/
@[reassoc (attr := simp)]
theorem ι_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ W.boundaryInclusion empty t = W.totalMap s.val :=
  colimit.ι_desc _ _

/-! ### The product and face maps through the boundary inclusion -/

section ProdFace

variable {W empty t} {t₁ t₂ t' : Triple P} {k : ℕ}

/-- For a product map `h : t.IsProd t₁ t₂` with `t₁` and `t₂` in the support of `W`, the
product of the top strata of `t₁` and `t₂` is a boundary stratum of `W` at `t`. -/
theorem prod_top_mem_boundaryStrata (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    Stratum.prod h (Stratum.top t₁) (Stratum.top t₂) ∈ W.boundaryStrata empty t := by
  refine ⟨W.prod_mem_strata h (top_mem_strata_iff.2 h₁) (top_mem_strata_iff.2 h₂),
    fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp [Stratum.codim_prod] at this

/-- For a face map `h : t.IsFace k t'` with `t'` in the support of `W`, the face of the top
stratum of `t'` is a boundary stratum of `W` at `t`. -/
theorem face_top_mem_boundaryStrata (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    (Stratum.top t').face h ∈ W.boundaryStrata empty t := by
  refine ⟨W.face_mem_strata h (top_mem_strata_iff.2 h'), fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp at this

/-- The product map of `h : t.IsProd t₁ t₂`, for `t₁` and `t₂` in the support of `W`, factors
through the boundary inclusion at `t`: it is the colimit injection at the boundary stratum
`Stratum.prod h (top t₁) (top t₂)`, followed by the boundary inclusion, after the
identification of `W.obj t₁ ⊗ W.obj t₂` with the object along that stratum. -/
theorem prod_eq_ι_comp_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty) (h₂ : t₂ ∈ W.support empty) :
    W.prod h = (W.obj t₁ ◁ (ρ_ (W.obj t₂)).inv) ≫
      eqToHom ((W.totalObj_prod_top h).symm.trans
        (W.boundaryDiagram_obj empty t ⟨_, prod_top_mem_boundaryStrata h h₁ h₂⟩).symm) ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, prod_top_mem_boundaryStrata h h₁ h₂⟩ ≫
        W.boundaryInclusion empty t := by
  have key : colimit.ι (W.boundaryDiagram empty t) ⟨_, prod_top_mem_boundaryStrata h h₁ h₂⟩ ≫
      W.boundaryInclusion empty t = eqToHom ((boundaryDiagram_obj ..).trans
        (W.totalObj_prod_top h)) ≫ (W.obj t₁ ◁ (ρ_ (W.obj t₂)).hom) ≫ W.prod h :=
    -- the two equations meet up to unfolding the exposed `boundaryDiagram` on objects
    (W.ι_boundaryInclusion empty t _).trans (W.totalMap_prod_top h)
  rw [key]
  simp

/-- The face map of `h : t.IsFace k t'`, for `t'` in the support of `W`, factors through the
boundary inclusion at `t`: it is the colimit injection at the boundary stratum
`(top t').face h`, followed by the boundary inclusion, after the identification of `W.obj t'`
with the object along that stratum. -/
theorem face_eq_ι_comp_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    W.face h = (W.totalObjTopIso t').inv ≫
      eqToHom ((W.totalObj_face h (Stratum.top t')).symm.trans
        (W.boundaryDiagram_obj empty t ⟨_, face_top_mem_boundaryStrata h h'⟩).symm) ≫
      colimit.ι (W.boundaryDiagram empty t) ⟨_, face_top_mem_boundaryStrata h h'⟩ ≫
        W.boundaryInclusion empty t := by
  have key : colimit.ι (W.boundaryDiagram empty t) ⟨_, face_top_mem_boundaryStrata h h'⟩ ≫
      W.boundaryInclusion empty t = eqToHom ((boundaryDiagram_obj ..).trans
        (W.totalObj_face h (Stratum.top t'))) ≫ (W.totalObjTopIso t').hom ≫ W.face h :=
    -- the two equations meet up to unfolding the exposed `boundaryDiagram` on objects
    (W.ι_boundaryInclusion empty t _).trans (W.totalMap_face_top h)
  rw [key]
  simp

end ProdFace

/-! ### Cofibrant flow modules -/

section Cofibrant

open ZeroObject

variable {R : Type w} [CommRing R] (W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ))

/-- A flow module of cochain complexes of modules is cofibrant [Pardon2016, §7.4] when, in each
degree, every object `W.obj t` is projective, and the boundary inclusion at every triple `t` is a
monomorphism (an injective linear map) with projective cokernel. The boundary colimits are taken
over the strata of `W` for the support with respect to `IsZero`. -/
structure IsCofibrant [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)] : Prop where
  /-- Every object is projective in each degree. -/
  projective_obj (t : Triple P) (n : ℤ) : Projective ((W.obj t).X n)
  /-- Every boundary inclusion is a monomorphism in each degree. -/
  mono_boundaryInclusion (t : Triple P) (n : ℤ) : Mono ((W.boundaryInclusion IsZero t).f n)
  /-- Every boundary inclusion has projective cokernel in each degree. -/
  projective_cokernel (t : Triple P) (n : ℤ) :
    Projective (cokernel ((W.boundaryInclusion IsZero t).f n))

variable {W}

/-- A flow module of cochain complexes of modules whose objects are all zero is cofibrant. -/
theorem isCofibrant_of_isZero [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)]
    (h : ∀ t, IsZero (W.obj t)) : W.IsCofibrant := by
  have hX (t : Triple P) (n : ℤ) : IsZero ((W.obj t).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero (h t)
  have hB (t : Triple P) (n : ℤ) : IsZero ((W.boundaryColimit IsZero t).X n) := by
    refine (HomologicalComplex.eval _ _ n).map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    have ht : t ∉ W.support IsZero := by simp [(W.support_eq_empty_iff IsZero).2 h]
    refine boundaryColimit.hom_ext fun s ↦ ?_
    exact absurd s.property (by simp [boundaryStrata_eq_empty_of_notMem ht])
  exact
    { projective_obj t n := (hX t n).projective
      mono_boundaryInclusion t n := (hB t n).mono _
      projective_cokernel t n := ((hX t n).of_epi (cokernel.π _)).projective }

/-- The flow module of complexes of modules whose objects are all zero is cofibrant. -/
example {R : Type v} [CommRing R] :
    IsCofibrant (P := P) (R := R)
      { obj _ := 0
        prod _ := 0
        face _ := 0
        prod_assoc _ _ _ _ := by simp
        face_face _ _ _ _ _ := by simp
        prod_face_left _ _ _ _ := by simp
        prod_face_right _ _ _ _ := by simp } :=
  isCofibrant_of_isZero (P := P) fun _ ↦ isZero_zero _

end Cofibrant

end FlowModule

end SymplecticGeometry

end

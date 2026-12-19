/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf

/-!
# Transport of orientation sheaves along homeomorphisms that preserve the interior

Let `M` and `N` be Hausdorff spaces charted with corners on the same finite-dimensional real
normed space `E`, with models `I` and `I'`, and let `f : M → N` be a homeomorphism with
`x ∈ M°` if and only if `f x ∈ N°`, the interiors being taken for `I` and `I'`.
`SymplecticGeometry.orientationSheafPushforwardIsoOfInterior` identifies the pushforward along `f`
of `orientationSheaf k M I` with `orientationSheaf k N I'`.

Both orientation sheaves are pushforwards from the interiors (`orientationSheaf_def`), and `f`
restricts to a homeomorphism `M° → N°` (`Homeomorph.subtype`), which commutes with the
inclusions of the interiors. So the pushforward along `f` of `orientationSheaf k M I` is the
pushforward along `N° → N` of the pushforward along `M° → N°` of the sheaf of the orientation
K-sheaf of `M°`, and `orientationSheafPushforwardIso` for the restriction identifies that with
the sheaf of the orientation K-sheaf of `N°`.

`orientationSheafPushforwardIsoOfInterior_hom_comp` and
`orientationSheafPushforwardIsoOfInterior_hom_id` say that the transport respects composition and
the identity; they follow from `orientationSheafPushforwardIso_hom_comp` and
`orientationSheafPushforwardIso_hom_id`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Manifold

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' N]

/-- The restriction `M° → N°` of a continuous map `f : M → N` that maps the interior of `M` into
that of `N`. -/
def ContinuousMap.restrictInterior (f : C(M, N)) (hfI : ∀ x ∈ I.interior M, f x ∈ I'.interior N) :
    C(I.interior M, I'.interior N) :=
  ⟨fun x => ⟨f x, hfI x x.property⟩, (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

namespace ContinuousMap

@[simp]
theorem coe_restrictInterior_apply (f : C(M, N)) (hfI : ∀ x ∈ I.interior M, f x ∈ I'.interior N)
    (x : I.interior M) : (f.restrictInterior I I' hfI x : N) = f x :=
  (rfl)

theorem restrictInterior_comp {P : Type w} [TopologicalSpace P] {H'' : Type*}
    [TopologicalSpace H''] (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N))
    (hfI : ∀ x ∈ I.interior M, f x ∈ I'.interior N) (g : C(N, P))
    (hgI : ∀ y ∈ I'.interior N, g y ∈ I''.interior P) :
    (g.comp f).restrictInterior I I'' (fun x hx => hgI _ (hfI x hx)) =
      (g.restrictInterior I' I'' hgI).comp (f.restrictInterior I I' hfI) :=
  (rfl)

@[simp]
theorem restrictInterior_id (h : ∀ x ∈ I.interior M, ContinuousMap.id M x ∈ I.interior M) :
    (ContinuousMap.id M).restrictInterior I I h = ContinuousMap.id _ :=
  (rfl)

/-- The inclusions of the interiors intertwine `f` and its restriction to the interiors. -/
theorem ofHom_subtypeVal_comp_ofHom (f : C(M, N))
    (hfI : ∀ x ∈ I.interior M, f x ∈ I'.interior N) :
    TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)) ≫ TopCat.ofHom f =
      TopCat.ofHom (f.restrictInterior I I' hfI) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)) :=
  (rfl)

/-- A homeomorphism `f : M → N` with `x ∈ M°` if and only if `f x ∈ N°` restricts to a
homeomorphism `M° → N°`. -/
theorem isHomeomorph_restrictInterior (f : C(M, N)) (hf : IsHomeomorph f)
    (hfI : ∀ x, x ∈ I.interior M ↔ f x ∈ I'.interior N) :
    IsHomeomorph (f.restrictInterior I I' fun x => (hfI x).1) :=
  -- `exact`: the restriction is `Homeomorph.subtype` of `f`, up to unfolding
  by exact ((hf.homeomorph f).subtype hfI).isHomeomorph

/-- For `f : M → N` that maps `M°` into `N°`, the pushforward along `f` of a pushforward from
`M°` is the pushforward along `N° → N` of the pushforward along the restriction `M° → N°`. -/
theorem pushforward_obj_pushforward_obj_restrictInterior {C : Type*} [Category C]
    (f : C(M, N)) (hfI : ∀ x ∈ I.interior M, f x ∈ I'.interior N)
    (F : TopCat.Sheaf C (TopCat.of (I.interior M))) :
    (TopCat.Sheaf.pushforward C (TopCat.ofHom f)).obj
        ((TopCat.Sheaf.pushforward C (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
          F) =
      (TopCat.Sheaf.pushforward C
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).obj
        ((TopCat.Sheaf.pushforward C (TopCat.ofHom (f.restrictInterior I I' hfI))).obj F) := by
  -- `exact`: the pushforward along a composite is the composite of the pushforwards by definition
  exact congrArg (fun φ => (TopCat.Sheaf.pushforward C φ).obj F)
    (f.ofHom_subtypeVal_comp_ofHom I I' hfI)

end ContinuousMap

namespace SymplecticGeometry

variable [T2Space M] [T2Space N]

variable [FiniteDimensional ℝ E]

/-- The orientation sheaf of `M` is the pushforward along the inclusion `M° → M` of the sheaf of
the orientation K-sheaf of the interior `M°`. This is `orientationSheaf_def`, with the inclusion
written as `ContinuousMap.subtypeVal` from `TopCat.of M°`. -/
theorem orientationSheaf_eq_pushforward_subtypeVal :
    orientationSheaf k M I =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) := by
  -- `exact`: `Opens.inclusion'` of the interior is `ContinuousMap.subtypeVal` up to unfolding
  exact orientationSheaf_def k M I

/-- For a homeomorphism `f : M → N` with `x ∈ M°` if and only if `f x ∈ N°`, the pushforward
along `f` of the orientation sheaf of `M` is isomorphic to the orientation sheaf of `N`, through
`orientationSheafPushforwardIso` for the homeomorphism `M° → N°` that `f` restricts to. -/
def orientationSheafPushforwardIsoOfInterior (f : C(M, N)) (hf : IsHomeomorph f)
    (hfI : ∀ x, x ∈ I.interior M ↔ f x ∈ I'.interior N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).obj (orientationSheaf k M I) ≅
      orientationSheaf k N I' :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
  (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
      (eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I)) ≪≫
    eqToIso (f.pushforward_obj_pushforward_obj_restrictInterior I I' _ _) ≪≫
    (TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
      (orientationSheafPushforwardIso k (f.restrictInterior I I' fun x => (hfI x).1)
        (f.isHomeomorph_restrictInterior I I' hf hfI)) ≪≫
    eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I').symm

/-- The isomorphism `orientationSheafPushforwardIsoOfInterior` writes both orientation sheaves as
pushforwards from the interiors, and applies the pushforward along `N° → N` of
`orientationSheafPushforwardIso` for the restriction `M° → N°` of `f`. -/
theorem orientationSheafPushforwardIsoOfInterior_def (f : C(M, N)) (hf : IsHomeomorph f)
    (hfI : ∀ x, x ∈ I.interior M ↔ f x ∈ I'.interior N) :
    orientationSheafPushforwardIsoOfInterior k I I' f hf hfI =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
          (eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I)) ≪≫
        eqToIso (f.pushforward_obj_pushforward_obj_restrictInterior I I' _ _) ≪≫
        (TopCat.Sheaf.pushforward _
            (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
          (orientationSheafPushforwardIso k (f.restrictInterior I I' fun x => (hfI x).1)
            (f.isHomeomorph_restrictInterior I I' hf hfI)) ≪≫
        eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I').symm :=
  (rfl)

/-- `orientationSheafPushforwardIso` depends on the homeomorphism only, not on the proof that it
is one, and can be transported along an equality of homeomorphisms. -/
theorem orientationSheafPushforwardIso_congr {M N : Type w} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E M] [ChartedSpace E N] {f g : C(M, N)}
    (h : f = g) (hf : IsHomeomorph f) (hg : IsHomeomorph g) :
    orientationSheafPushforwardIso k (E := E) f hf =
      eqToIso (by rw [h]) ≪≫ orientationSheafPushforwardIso k g hg := by
  subst h
  simp

/-- **The transport respects composition.** For homeomorphisms `f : M → N` and `g : N → P` that
preserve the interiors, the isomorphism for `g ∘ f` is the pushforward along `g` of the
isomorphism for `f` followed by the isomorphism for `g`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfInterior_hom_comp {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (hf : IsHomeomorph f)
    (hfI : ∀ x, x ∈ I.interior M ↔ f x ∈ I'.interior N) (g : C(N, P)) (hg : IsHomeomorph g)
    (hgI : ∀ y, y ∈ I'.interior N ↔ g y ∈ I''.interior P) :
    (orientationSheafPushforwardIsoOfInterior k I I'' (g.comp f) (hg.comp hf)
        fun x => (hfI x).trans (hgI (f x))).hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIsoOfInterior k I I' f hf hfI).hom ≫
        (orientationSheafPushforwardIsoOfInterior k I' I'' g hg hgI).hom := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have := ChartedSpace.locallyCompactSpace E (I''.interior P)
  -- the pushforward along `N° → N` followed by the one along `g` is the pushforward along the
  -- restriction `N° → P°` followed by the one along `P° → P`
  have hF : TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))) ⋙
          TopCat.Sheaf.pushforward _ (TopCat.ofHom g) =
      TopCat.Sheaf.pushforward _ (TopCat.ofHom (g.restrictInterior I' I'' fun y => (hgI y).1)) ⋙
        TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I''.interior P))) := by
    -- `exact`: the pushforward along a composite is the composite of the pushforwards
    exact congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k))
      (g.ofHom_subtypeVal_comp_ofHom I' I'' fun y => (hgI y).1)
  have key := Functor.congr_hom hF
    (orientationSheafPushforwardIso k (E := E) (f.restrictInterior I I' fun x => (hfI x).1)
      (f.isHomeomorph_restrictInterior I I' hf hfI)).hom
  simp only [Functor.comp_map] at key
  rw [orientationSheafPushforwardIsoOfInterior_def, orientationSheafPushforwardIsoOfInterior_def,
    orientationSheafPushforwardIsoOfInterior_def]
  erw [orientationSheafPushforwardIso_congr k
    (ContinuousMap.restrictInterior_comp I I' I'' f _ g fun y => (hgI y).1) _
    ((g.isHomeomorph_restrictInterior I' I'' hg hgI).comp
      (f.isHomeomorph_restrictInterior I I' hf hfI))]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc]
  rw [orientationSheafPushforwardIso_hom_comp k _ (f.isHomeomorph_restrictInterior I I' hf hfI) _
    (g.isHomeomorph_restrictInterior I' I'' hg hgI), key]
  erw [Functor.map_comp]
  simp
  rfl

/-- **The transport respects the identity.** The isomorphism for the identity of `M` is the
identity. -/
@[simp]
theorem orientationSheafPushforwardIsoOfInterior_hom_id
    (hid : IsHomeomorph (ContinuousMap.id M))
    (hI : ∀ x, x ∈ I.interior M ↔ ContinuousMap.id M x ∈ I.interior M) :
    (orientationSheafPushforwardIsoOfInterior k I I (ContinuousMap.id M) hid hI).hom = 𝟙 _ := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  erw [orientationSheafPushforwardIsoOfInterior_def,
    orientationSheafPushforwardIso_congr k (ContinuousMap.restrictInterior_id I _) _
      IsHomeomorph.id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc]
  erw [orientationSheafPushforwardIso_hom_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [eqToHom_trans, eqToHom_refl]

end SymplecticGeometry

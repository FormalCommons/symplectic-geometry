/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# Pullbacks of sheaves along commutative prisms of continuous maps

For sheaves on topological spaces with values in a concrete category, this file compares
composites of the canonical identifications of iterated pullbacks
`TopCat.Sheaf.pullbackCompIsoOfEq` and `TopCat.Sheaf.pullbackCompIsoOfComm` along commutative
prisms of continuous maps. For sheaves of modules, it deduces how a compatibility of morphisms
of twisted sheaves on two spaces, up to an integer factor, passes to subspaces:

* `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm` and
  `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm'`: two identifications of the same iterated
  pullbacks, built along different faces of a prism of commutative squares, agree;
* `TopCat.Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_comp`: for maps
  `Z₀ → Z₁ → Z₂` lying over maps `X₀ → X₁ → X₂`, the restriction to `Z₀` of a composite of
  isomorphisms `φ₀^* F₁ ≅ F₀` and `φ₁^* F₂ ≅ F₁` is the composite of their restrictions, and
  `TopCat.Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso`: the
  restriction of `(𝟙 X)^* F ≅ F` to `Z` is `(𝟙 Z)^* (i^* F) ≅ i^* F`, with its form with morphisms
  `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_comp_pullback_map_pullbackIdIso_hom_app`;
* `TopCat.Sheaf.pullbackCompIsoOfComm_inv_app_comp_pullback_map_pullbackIdIso_hom_app`: for a
  square `a ≫ 𝟙 R = b ≫ c` with `b ≫ c = a`, the inverse identification along it, followed by
  `a^*` of `(𝟙 R)^* F ⟶ F`, is the identification `b^* c^* F ⟶ a^* F` of
  `TopCat.Sheaf.pullbackCompIsoOfEq`;
* `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm_of_eq`: a chain of identifications of
  iterated pullbacks around two commutative squares, with an equality of sheaves and its inverse
  inside, is the identification of `TopCat.Sheaf.pullbackCompIsoOfComm` for the outer square;
  `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm` is the same without the equality;
* `TopCat.Sheaf.map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq`: under two functors, an
  equality of sheaves carried through identifications of iterated pullbacks meets its inverse;
* `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hexagon`: for a diagram of continuous maps whose
  two outer paths agree, two chains of identifications of iterated pullbacks along it agree;
* `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_chain_eq`: two longer such chains, one of them
  passing through `TopCat.Sheaf.pullbackIdIso`, agree; they are compared on stalks;
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_chain_comp_eq` is the same followed by a morphism;
* `TopCat.Sheaf.pullback_map_comp_pullbackCompIsoOfEq_of_comm`: a morphism `ψ` of pullbacks,
  given with a reading of `φ^* ψ` in terms of a morphism `ω`, carried around a diagram of
  identifications of iterated pullbacks, where it becomes `ω`;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`: let `Φ` and `Φ'` be
  morphisms `Hom(Λ, i^* F) ⟶ ψ^* G` and `Hom(Λ', i'^* F') ⟶ ψ'^* G'` of sheaves on spaces `C`
  and `C'`, compatible up to a factor `n : ℤ` along a map `C' → C` with given morphisms from
  pullbacks of `F`, `G` to `F'`, `G'` and with a map `Λ' → Λ`. Restricted along maps `W → C`,
  `W' → C'` that fit into commutative squares, they are compatible in the same way, with the same
  factor, along a map `W' → W`;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`: the case of a single
  module `Λ = Λ'` and the identity map `Λ → Λ`, where neither the hypothesis nor the conclusion
  has a change of twisting line.

The prism lemmas are instances of the coherence of the identifications of triple pullbacks, and
follow by `simp` from the lemmas about `TopCat.Sheaf.pullbackCompCompIsoOfEq` in
`SymplecticGeometry.Topology.Sheaves.Pullback.Comp`. So does the composition law of restrictions,
once `TopCat.Sheaf.pullbackCompIsoOfComm_inv_naturality` has moved `Φ₁` past the
identifications, and its identity law follows from the unit laws of
`TopCat.Sheaf.pullbackCompIsoOfEq`. The compatibility of twisted morphisms first absorbs the
precomposition with `M` into `Φ'`; it then moves the morphisms of `G` and of `F` past the
identifications, which the prism lemmas compare, and moves the twist past them by
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app`. Its
case `M = 𝟙 Λ` follows, where `MonoidalClosed.pre_id` and `sheafCompose_id` remove the
precomposition with `M`.
-/

public section

open CategoryTheory MonoidalClosed

universe w u

namespace TopCat.Sheaf

variable {W' W C' C Z' Z X' Y : TopCat.{w}} {eW : W' ⟶ W} {r : W ⟶ C} {r' : W' ⟶ C'}
  {w : W ⟶ Z} {z : Z ⟶ Y} {w' : W' ⟶ Z'} {z' : Z' ⟶ X'} {eZ : Z' ⟶ Z} {φ : X' ⟶ Y}
  {i : C ⟶ Y} {i' : C' ⟶ X'} {φC : C' ⟶ C}

section Prism

variable {A : Type u} [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- Let `w ≫ z = r ≫ i`, `w' ≫ z' = r' ≫ i'`, `z' ≫ φ = eZ ≫ z`, `eW ≫ w = w' ≫ eZ`,
`eW ≫ r = r' ≫ φC` and `φC ≫ i = i' ≫ φ` be commutative squares of continuous maps. For a sheaf
`F` on `Y`, the two identifications `eW^* w^* z^* F ≅ r'^* i'^* φ^* F` built from
`TopCat.Sheaf.pullbackCompIsoOfEq` agree: one passes through `eW^* r^* i^* F` and
`r'^* φC^* i^* F`, the other through `w'^* eZ^* z^* F` and `w'^* z'^* φ^* F`. -/
theorem pullbackCompIsoOfEq_prism_of_comm (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (F : Y.Sheaf A) :
    (pullback _ eW).map ((pullbackCompIsoOfEq _ hWC).hom.app F ≫
        (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app F) ≫
      (pullbackCompIsoOfEq _ sqr).hom.app ((pullback _ i).obj F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := φC) rfl).inv.app ((pullback _ i).obj F) ≫
      (pullback _ r').map ((pullbackCompIsoOfEq _ sqC).hom.app F ≫
        (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app F) =
    (pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj F) ≫
      (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app F) ≫
      (pullbackCompIsoOfEq _ hWC').hom.app ((pullback _ φ).obj F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app ((pullback _ φ).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := r') (g := i') (h := φ) rfl).hom.app F)]
  simp

/-- `pullbackCompIsoOfEq_prism_of_comm` rearranged, for the same six commutative squares: for a
sheaf `F` on `Y`, the two identifications `r'^* i'^* φ^* F ≅ w'^* z'^* φ^* F` built from
`TopCat.Sheaf.pullbackCompIsoOfEq` agree: one passes through `r'^* φC^* i^* F`,
`eW^* r^* i^* F`, `eW^* w^* z^* F` and `w'^* eZ^* z^* F`, the other through
`(r' ≫ i')^* φ^* F`. -/
theorem pullbackCompIsoOfEq_prism_of_comm' (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (F : Y.Sheaf A) :
    (pullback _ r').map ((pullbackCompIsoOfComm _ sqC).inv.app F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := φC) rfl).hom.app ((pullback _ i).obj F) ≫
      (pullbackCompIsoOfEq _ sqr).inv.app ((pullback _ i).obj F) ≫
      (pullback _ eW).map ((pullbackCompIsoOfEq _ (f := r) (g := i) rfl).hom.app F ≫
        (pullbackCompIsoOfEq _ hWC).inv.app F) ≫
      (pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj F) ≫
      (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app F) =
    (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).hom.app ((pullback _ φ).obj F) ≫
      (pullbackCompIsoOfEq _ hWC').inv.app ((pullback _ φ).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := w') (g := z') (h := φ) rfl).hom.app F)]
  simp

/-- **Restricting a composite of comparisons along a composite of maps to subspaces.** Let
`i₀ : Z₀ ⟶ X₀`, `i₁ : Z₁ ⟶ X₁` and `i₂ : Z₂ ⟶ X₂` be continuous maps, and `φ₀ : X₀ ⟶ X₁`,
`φ₁ : X₁ ⟶ X₂`, `χ : X₀ ⟶ X₂` and `ψ₀ : Z₀ ⟶ Z₁`, `ψ₁ : Z₁ ⟶ Z₂`, `ψχ : Z₀ ⟶ Z₂` maps over them
(`h₀`, `h₁`, `hχ`) with `φ₀ ≫ φ₁ = χ` and `ψ₀ ≫ ψ₁ = ψχ`. For isomorphisms
`Φ₀ : φ₀^* F₁ ≅ F₀` and `Φ₁ : φ₁^* F₂ ≅ F₁`, two isomorphisms `ψχ^* i₂^* F₂ ≅ i₀^* F₀` agree:

* the identification `ψχ^* i₂^* ≅ i₀^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by
  `i₀^*` of the composite `χ^* F₂ ≅ φ₀^* φ₁^* F₂ ≅ φ₀^* F₁ ≅ F₀`;
* the identification `ψχ^* ≅ ψ₀^* ψ₁^*`, then `ψ₀^*` of the restriction of `Φ₁` to `Z₁`
  (`ψ₁^* i₂^* F₂ ≅ i₁^* φ₁^* F₂ ≅ i₁^* F₁`), then the restriction of `Φ₀` to `Z₀`. -/
theorem pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_comp
    {Z₀ Z₁ Z₂ X₀ X₁ X₂ : TopCat.{w}} {i₀ : Z₀ ⟶ X₀} {i₁ : Z₁ ⟶ X₁} {i₂ : Z₂ ⟶ X₂}
    {φ₀ : X₀ ⟶ X₁} {φ₁ : X₁ ⟶ X₂} {χ : X₀ ⟶ X₂} {ψ₀ : Z₀ ⟶ Z₁} {ψ₁ : Z₁ ⟶ Z₂}
    {ψχ : Z₀ ⟶ Z₂} (h₀ : i₀ ≫ φ₀ = ψ₀ ≫ i₁) (h₁ : i₁ ≫ φ₁ = ψ₁ ≫ i₂)
    (hχ : i₀ ≫ χ = ψχ ≫ i₂) (e : φ₀ ≫ φ₁ = χ) (eψ : ψ₀ ≫ ψ₁ = ψχ) {F₀ : X₀.Sheaf A}
    {F₁ : X₁.Sheaf A} {F₂ : X₂.Sheaf A} (Φ₀ : (pullback A φ₀).obj F₁ ≅ F₀)
    (Φ₁ : (pullback A φ₁).obj F₂ ≅ F₁) :
    (pullbackCompIsoOfComm A hχ).symm.app F₂ ≪≫
        (pullback A i₀).mapIso ((pullbackCompIsoOfEq A e).symm.app F₂ ≪≫
          (pullback A φ₀).mapIso Φ₁ ≪≫ Φ₀) =
      (pullbackCompIsoOfEq A eψ).symm.app ((pullback A i₂).obj F₂) ≪≫
        (pullback A ψ₀).mapIso ((pullbackCompIsoOfComm A h₁).symm.app F₂ ≪≫
          (pullback A i₁).mapIso Φ₁) ≪≫
        (pullbackCompIsoOfComm A h₀).symm.app F₁ ≪≫ (pullback A i₀).mapIso Φ₀ := by
  -- the identifications of the iterated pullbacks of `F₂` agree
  have hC : (pullbackCompIsoOfComm A hχ).inv.app F₂ ≫
        (pullback A i₀).map ((pullbackCompIsoOfEq A e).inv.app F₂) =
      (pullbackCompIsoOfEq A eψ).inv.app ((pullback A i₂).obj F₂) ≫
        (pullback A ψ₀).map ((pullbackCompIsoOfComm A h₁).inv.app F₂) ≫
        (pullbackCompIsoOfComm A h₀).inv.app ((pullback A φ₁).obj F₂) := by
    subst e eψ
    rw [← cancel_mono ((pullbackCompCompIsoOfEq A (f := i₀) (g := φ₀) (h := φ₁) hχ).hom.app F₂)]
    simp
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% hC, pullbackCompIsoOfComm_inv_naturality_assoc h₀ Φ₁.hom]

/-- **Restricting the identification of the pullback along the identity to a subspace.** For a
continuous map `i : Z ⟶ X` and the square `i ≫ 𝟙 X = 𝟙 Z ≫ i`, the identification
`(𝟙 Z)^* i^* F ≅ i^* (𝟙 X)^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by `i^*` of the
isomorphism `(𝟙 X)^* F ≅ F` of `TopCat.Sheaf.pullbackIdIso`, is that isomorphism at `i^* F`. -/
theorem pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso {Z X : TopCat.{w}}
    {i : Z ⟶ X} (h : i ≫ 𝟙 X = 𝟙 Z ≫ i) (F : X.Sheaf A) :
    (pullbackCompIsoOfComm A h).symm.app F ≪≫ (pullback A i).mapIso ((pullbackIdIso A X).app F) =
      (pullbackIdIso A Z).app ((pullback A i).obj F) := by
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    pullbackCompIsoOfComm_inv_app, Category.assoc]
  rw [← pullbackCompIsoOfEq_hom_app_comp_id (Category.comp_id i),
    ← pullbackCompIsoOfEq_hom_app_id_comp (Category.id_comp i),
    pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq h (Category.comp_id i) rfl
      (Category.id_comp i), Iso.hom_inv_id_app_assoc]

/-- The form of `pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso` with
morphisms: for a continuous map `i : Z ⟶ X` and the square `𝟙 Z ≫ i = i ≫ 𝟙 X`, the
identification `(𝟙 Z)^* i^* F ⟶ i^* (𝟙 X)^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed
by `i^*` of `(𝟙 X)^* F ⟶ F` of `TopCat.Sheaf.pullbackIdIso`, is `(𝟙 Z)^* (i^* F) ⟶ i^* F`. -/
@[reassoc]
theorem pullbackCompIsoOfComm_hom_app_comp_pullback_map_pullbackIdIso_hom_app {Z X : TopCat.{w}}
    {i : Z ⟶ X} (h : 𝟙 Z ≫ i = i ≫ 𝟙 X) (F : X.Sheaf A) :
    (pullbackCompIsoOfComm A h).hom.app F ≫ (pullback A i).map ((pullbackIdIso A X).hom.app F) =
      (pullbackIdIso A Z).hom.app ((pullback A i).obj F) := by
  simpa only [Iso.trans_hom, pullbackCompIsoOfComm_symm_app, Iso.app_hom, Functor.mapIso_hom]
    using congrArg Iso.hom (pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso
      h.symm F)

/-- For continuous maps with `a ≫ 𝟙 R = b ≫ c` and `b ≫ c = a`, the inverse of the
identification `a^* (𝟙 R)^* F ≅ b^* c^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by
`a^*` of the isomorphism `(𝟙 R)^* F ≅ F` of `TopCat.Sheaf.pullbackIdIso`, is the identification
`b^* c^* F ≅ a^* F` of `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
@[reassoc]
theorem pullbackCompIsoOfComm_inv_app_comp_pullback_map_pullbackIdIso_hom_app
    {P Q R : TopCat.{w}} {a : P ⟶ R} {b : P ⟶ Q} {c : Q ⟶ R} (h : a ≫ 𝟙 R = b ≫ c)
    (hb : b ≫ c = a) (F : R.Sheaf A) :
    (pullbackCompIsoOfComm A h).inv.app F ≫ (pullback A a).map ((pullbackIdIso A R).hom.app F) =
      (pullbackCompIsoOfEq A hb).hom.app F := by
  rw [pullbackCompIsoOfComm_inv_app, ← pullbackCompIsoOfEq_hom_app_comp_id (Category.comp_id a),
    Category.assoc, pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq h (Category.comp_id a) rfl hb,
    Iso.hom_inv_id_app_assoc]

/-- Let `a ≫ b = g`, `v ≫ i = m` and `g ≫ c = f ≫ m` be continuous maps, with `b ≫ c = h` and
`d ≫ i = h` two factorizations of a map `h` and `a ≫ d = f ≫ v` a commutative square. For an
equality `e : F = G` of sheaves on the common target, the chain `g^* c^* F ≅ f^* m^* F` that
passes through `g^* c^* G`, `a^* b^* c^* G`, `a^* h^* G`, `a^* d^* i^* G`, `f^* v^* i^* G` and
`f^* v^* i^* F`, built from `eqToHom e`, its inverse and the identifications
`TopCat.Sheaf.pullbackCompIsoOfEq` and `TopCat.Sheaf.pullbackCompIsoOfComm`, is the
identification `g^* c^* F ≅ f^* m^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`. -/
@[reassoc]
theorem pullbackCompIsoOfComm_hom_app_of_comm_of_eq {W Y Z P Q R : TopCat.{w}}
    {a : W ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ P} {d : Y ⟶ Q} {i : Q ⟶ P} {f : W ⟶ R} {v : R ⟶ Q}
    {g : W ⟶ Z} {m : R ⟶ P} {h : Y ⟶ P} (hg : a ≫ b = g) (w : b ≫ c = h) (w' : d ≫ i = h)
    (sq : a ≫ d = f ≫ v) (hm : v ≫ i = m) (H : g ≫ c = f ≫ m) {F G : P.Sheaf A} (e : F = G) :
    (pullback A g).map ((pullback A c).map (eqToHom e)) ≫
      (pullbackCompIsoOfEq A hg).inv.app ((pullback A c).obj G) ≫
      (pullback A a).map ((pullbackCompIsoOfEq A w).hom.app G) ≫
      (pullback A a).map ((pullbackCompIsoOfEq A w').inv.app G) ≫
      (pullbackCompIsoOfComm A sq).hom.app ((pullback A i).obj G) ≫
      (pullback A f).map ((pullback A v).map ((pullback A i).map (eqToHom e.symm))) ≫
      (pullback A f).map ((pullbackCompIsoOfEq A hm).hom.app F) =
    (pullbackCompIsoOfComm A H).hom.app F := by
  subst e hg hm
  rw [← cancel_mono ((pullbackCompIsoOfEq A (f := f) (g := v ≫ i) rfl).hom.app F)]
  simp

/-- `pullbackCompIsoOfComm_hom_app_of_comm_of_eq` without the equality of sheaves: a chain of
identifications of iterated pullbacks around two commutative squares is the identification of
`TopCat.Sheaf.pullbackCompIsoOfComm` for the outer square. -/
@[reassoc]
theorem pullbackCompIsoOfComm_hom_app_of_comm {W Y Z P Q R : TopCat.{w}}
    {a : W ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ P} {d : Y ⟶ Q} {i : Q ⟶ P} {f : W ⟶ R} {v : R ⟶ Q}
    {g : W ⟶ Z} {m : R ⟶ P} {h : Y ⟶ P} (hg : a ≫ b = g) (w : b ≫ c = h) (w' : d ≫ i = h)
    (sq : a ≫ d = f ≫ v) (hm : v ≫ i = m) (H : g ≫ c = f ≫ m) (F : P.Sheaf A) :
    (pullbackCompIsoOfEq A hg).inv.app ((pullback A c).obj F) ≫
      (pullback A a).map ((pullbackCompIsoOfEq A w).hom.app F) ≫
      (pullback A a).map ((pullbackCompIsoOfEq A w').inv.app F) ≫
      (pullbackCompIsoOfComm A sq).hom.app ((pullback A i).obj F) ≫
      (pullback A f).map ((pullbackCompIsoOfEq A hm).hom.app F) =
    (pullbackCompIsoOfComm A H).hom.app F := by
  simpa using pullbackCompIsoOfComm_hom_app_of_comm_of_eq hg w w' sq hm H (rfl : F = F)

/-- **Two chains of identifications of iterated pullbacks agree.** Let `f : S ⟶ D`,
`g₁ : D ⟶ C`, `h₁ : C ⟶ Y`, `g₂ : D ⟶ B`, `h₂ : B ⟶ Y`, `f' : S ⟶ P`, `g₃ : P ⟶ B`, `k₃ : P ⟶ Y`,
`β : S ⟶ N`, `j : N ⟶ C` and `d : N ⟶ P` be continuous maps with `g₁ ≫ h₁ = g₂ ≫ h₂`,
`f ≫ g₂ = f' ≫ g₃`, `g₃ ≫ h₂ = k₃`, `f ≫ g₁ = β ≫ j`, `j ≫ h₁ = d ≫ k₃` and `β ≫ d = f'`. For a
sheaf `F` on `Y`, two isomorphisms `f^* g₁^* h₁^* F ≅ f'^* k₃^* F` agree: the one through
`f^* g₂^* h₂^* F` and `f'^* g₃^* h₂^* F`, and the one through `β^* j^* h₁^* F` and
`β^* d^* k₃^* F`. -/
theorem pullbackCompIsoOfComm_hom_app_hexagon {S D C B Y P N : TopCat.{w}} (f : S ⟶ D)
    (g₁ : D ⟶ C) (h₁ : C ⟶ Y) (g₂ : D ⟶ B) (h₂ : B ⟶ Y) (f' : S ⟶ P) (g₃ : P ⟶ B) (k₃ : P ⟶ Y)
    (β : S ⟶ N) (j : N ⟶ C) (d : N ⟶ P) (w₁ : g₁ ≫ h₁ = g₂ ≫ h₂) (wm : f ≫ g₂ = f' ≫ g₃)
    (w₃ : g₃ ≫ h₂ = k₃) (w₀ : f ≫ g₁ = β ≫ j) (w₄ : j ≫ h₁ = d ≫ k₃) (w₅ : β ≫ d = f')
    (F : Y.Sheaf A) :
    (pullback A f).map ((pullbackCompIsoOfComm A w₁).hom.app F) ≫
      (pullbackCompIsoOfComm A wm).hom.app ((pullback A h₂).obj F) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A w₃).hom.app F) =
    (pullbackCompIsoOfComm A w₀).hom.app ((pullback A h₁).obj F) ≫
      (pullback A β).map ((pullbackCompIsoOfComm A w₄).hom.app F) ≫
      (pullbackCompIsoOfEq A w₅).hom.app ((pullback A k₃).obj F) := by
  subst w₃ w₅
  -- compose both sides with the identification `(β ≫ d)^* (g₃ ≫ h₂)^* ≅ (β ≫ d ≫ g₃ ≫ h₂)^*`;
  -- then both are the identification of a triple pullback with the pullback along the composite
  rw [← cancel_mono ((pullbackCompIsoOfEq A (f := β ≫ d) (g := g₃ ≫ h₂) rfl).hom.app F)]
  simp [pullbackCompIsoOfComm_hom_app]

/-- **Two chains of identifications of iterated pullbacks agree.** Let `j : W ⟶ D`, `a : D ⟶ Y`,
`i : Y ⟶ Z`, `f : W ⟶ P`, `p : P ⟶ Q`, `q : Q ⟶ Y`, `f' : W ⟶ P'`, `e : P' ⟶ P`,
`p' : P' ⟶ Q`, `ι : D ⟶ D'`, `a' : D' ⟶ Z` and `m : Q ⟶ Z` be continuous maps with
`j ≫ a = (f ≫ p) ≫ q`, `f' ≫ e = f`, `q ≫ i = m`, `e ≫ p = p'` and `ι ≫ a' = a ≫ i`. For a sheaf
`O` on `Z`, two isomorphisms `j^* a^* i^* O ≅ f'^* p'^* m^* O` agree: the one through
`f^* p^* q^* i^* O`, `f'^* e^* p^* m^* O` and `f'^* p'^* (𝟙 Q)^* m^* O`, which ends with
`TopCat.Sheaf.pullbackIdIso`, and the one through `j^* ι^* a'^* O` and `(f' ≫ p')^* m^* O`. The
two are compared on stalks, where each is an identification of stalks of `O` at equal points. -/
theorem pullbackCompIsoOfEq_hom_app_chain_eq {W D Y Z P P' Q D' : TopCat.{w}} (j : W ⟶ D)
    (a : D ⟶ Y) (i : Y ⟶ Z) (f : W ⟶ P) (p : P ⟶ Q) (q : Q ⟶ Y) (f' : W ⟶ P') (e : P' ⟶ P)
    (p' : P' ⟶ Q) (ι : D ⟶ D') (a' : D' ⟶ Z) (m : Q ⟶ Z) (hj : j ≫ a = (f ≫ p) ≫ q)
    (hf : f' ≫ e = f) (hm : q ≫ i = m) (hp : e ≫ p = p') (hι : ι ≫ a' = a ≫ i) (O : Z.Sheaf A) :
    (pullbackCompIsoOfEq A hj).hom.app ((pullback A i).obj O) ≫
      (pullbackCompIsoOfEq A (f := f ≫ p) (g := q) rfl).inv.app ((pullback A i).obj O) ≫
      (pullbackCompIsoOfEq A (f := f) (g := p) rfl).inv.app
        ((pullback A q).obj ((pullback A i).obj O)) ≫
      (pullbackCompIsoOfEq A hf).inv.app ((pullback A p).obj ((pullback A q).obj
        ((pullback A i).obj O))) ≫
      (pullback A f').map ((pullback A e).map ((pullback A p).map
        ((pullbackCompIsoOfEq A hm).hom.app O))) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A hp).hom.app ((pullback A m).obj O)) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A (Category.comp_id p')).inv.app
        ((pullback A m).obj O)) ≫
      (pullback A f').map ((pullback A p').map ((pullbackIdIso A Q).hom.app
        ((pullback A m).obj O))) =
    (pullback A j).map ((pullbackCompIsoOfEq A (f := a) (g := i) rfl).hom.app O) ≫
      (pullback A j).map ((pullbackCompIsoOfEq A hι).inv.app O) ≫
      (pullbackCompIsoOfEq A (f := j) (g := ι) rfl).hom.app ((pullback A a').obj O) ≫
      (pullbackCompIsoOfEq A (f := j ≫ ι) (g := a') (h := (f' ≫ p') ≫ m)
        (by rw [Category.assoc, hι, ← Category.assoc, hj, ← hf, ← hp, ← hm]; simp)).hom.app O ≫
      (pullbackCompIsoOfEq A (f := f' ≫ p') (g := m) rfl).inv.app O ≫
      (pullbackCompIsoOfEq A (f := f') (g := p') rfl).inv.app ((pullback A m).obj O) := by
  subst hm hf hp
  rw [pullbackCompIsoOfEq_inv_app_comp_id]
  simp only [← Functor.map_comp, Iso.inv_hom_id_app]
  have e₁ : ∀ y, a (j y) = q (p (e (f' y))) := fun y ↦ by
    simpa using ConcreteCategory.congr_hom hj y
  have e₂ : ∀ y, a' (ι y) = i (a y) := fun y ↦ by simpa using ConcreteCategory.congr_hom hι y
  refine hom_ext_of_stalkFunctor_map fun x ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [← cancel_epi (stalkPullbackIso _ _ _ _).hom, ← cancel_epi (stalkPullbackIso _ _ _ _).hom,
    ← cancel_epi (stalkPullbackIso _ _ _ _).hom]
  -- push the stalk isomorphisms to the right; the identifications of stalks at equal points
  -- that this leaves become maps along specializations, which merge
  simp (disch := simp [e₁, e₂]) only [← stalkPullbackIso_hom_naturality_assoc,
    ← stalkPullbackIso_hom_naturality,
    stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    Functor.id_obj, Functor.comp_obj, Presheaf.eqToHom_congrArg_stalk,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Category.comp_id,
    Presheaf.stalkSpecializes_comp_assoc, stalkPullbackIso_hom_comp_stalkSpecializes_assoc]

/-- `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_chain_eq` followed by a morphism
`ψ : m^* O ⟶ G` of sheaves on `Q`: the first chain with `f'^* e^* p^* ψ` inserted after its fifth
factor, and continued on `G`, is the second chain followed by `f'^* p'^* ψ`. -/
theorem pullbackCompIsoOfEq_hom_app_chain_comp_eq {W D Y Z P P' Q D' : TopCat.{w}} (j : W ⟶ D)
    (a : D ⟶ Y) (i : Y ⟶ Z) (f : W ⟶ P) (p : P ⟶ Q) (q : Q ⟶ Y) (f' : W ⟶ P') (e : P' ⟶ P)
    (p' : P' ⟶ Q) (ι : D ⟶ D') (a' : D' ⟶ Z) (m : Q ⟶ Z) (hj : j ≫ a = (f ≫ p) ≫ q)
    (hf : f' ≫ e = f) (hm : q ≫ i = m) (hp : e ≫ p = p') (hι : ι ≫ a' = a ≫ i) (O : Z.Sheaf A)
    {G : Q.Sheaf A} (ψ : (pullback A m).obj O ⟶ G) :
    (pullbackCompIsoOfEq A hj).hom.app ((pullback A i).obj O) ≫
      (pullbackCompIsoOfEq A (f := f ≫ p) (g := q) rfl).inv.app ((pullback A i).obj O) ≫
      (pullbackCompIsoOfEq A (f := f) (g := p) rfl).inv.app
        ((pullback A q).obj ((pullback A i).obj O)) ≫
      (pullbackCompIsoOfEq A hf).inv.app ((pullback A p).obj ((pullback A q).obj
        ((pullback A i).obj O))) ≫
      (pullback A f').map ((pullback A e).map ((pullback A p).map
        ((pullbackCompIsoOfEq A hm).hom.app O))) ≫
      (pullback A f').map ((pullback A e).map ((pullback A p).map ψ)) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A hp).hom.app G) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A (Category.comp_id p')).inv.app G) ≫
      (pullback A f').map ((pullback A p').map ((pullbackIdIso A Q).hom.app G)) =
    (pullback A j).map ((pullbackCompIsoOfEq A (f := a) (g := i) rfl).hom.app O) ≫
      (pullback A j).map ((pullbackCompIsoOfEq A hι).inv.app O) ≫
      (pullbackCompIsoOfEq A (f := j) (g := ι) rfl).hom.app ((pullback A a').obj O) ≫
      (pullbackCompIsoOfEq A (f := j ≫ ι) (g := a') (h := (f' ≫ p') ≫ m)
        (by rw [Category.assoc, hι, ← Category.assoc, hj, ← hf, ← hp, ← hm]; simp)).hom.app O ≫
      (pullbackCompIsoOfEq A (f := f' ≫ p') (g := m) rfl).inv.app O ≫
      (pullbackCompIsoOfEq A (f := f') (g := p') rfl).inv.app ((pullback A m).obj O) ≫
      (pullback A f').map ((pullback A p').map ψ) := by
  rw [← reassoc_of% (pullbackCompIsoOfEq_hom_app_chain_eq j a i f p q f' e p' ι a' m hj hf hm hp
    hι O)]
  simp only [← Functor.map_comp]
  rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality_assoc,
    ← Functor.map_comp, (pullbackIdIso A Q).hom.naturality ψ, Functor.id_map]

/-- **Moving a morphism of pullbacks around a diagram of identifications.** Let
`φC : S ⟶ D`, `ι : D ⟶ C`, `iC : C ⟶ Y`, `iD : D ⟶ B`, `iB : B ⟶ Y`, `β : S ⟶ N`, `j : N ⟶ C`,
`i' : S ⟶ P`, `iT : P ⟶ Y` and `φ : P ⟶ B` be continuous maps with `ι ≫ iC = iD ≫ iB`,
`φC ≫ ι = β ≫ j`, `φC ≫ iD = i' ≫ φ` and `φ ≫ iB = iT`, so that `(β ≫ j) ≫ iC = i' ≫ iT`. Let
`e : O ⟶ O'` be a morphism of sheaves on `Y`, and `ψ : iB^* O ⟶ P'`, `χ : φ^* P' ⟶ Q` and
`ω : iT^* O' ⟶ Q` morphisms with `φ^* ψ ≫ χ = (φ^* iB^* O ≅ iT^* O) ≫ iT^* e ≫ ω`. Then two
morphisms `(β ≫ j)^* iC^* O ⟶ i'^* Q` agree: the one through `φC^* iD^* iB^* O`, `φC^* iD^* ψ`,
`i'^* φ^* P'` and `i'^* χ`, and `(β ≫ j)^* iC^* e` followed by the identification
`(β ≫ j)^* iC^* O' ≅ i'^* iT^* O'` and `i'^* ω`. -/
theorem pullback_map_comp_pullbackCompIsoOfEq_of_comm {S D C Y B N P : TopCat.{w}}
    {φC : S ⟶ D} {ι : D ⟶ C} {iC : C ⟶ Y} {iD : D ⟶ B} {iB : B ⟶ Y} {β : S ⟶ N} {j : N ⟶ C}
    {i' : S ⟶ P} {iT : P ⟶ Y} {φ : P ⟶ B} (w₁ : ι ≫ iC = iD ≫ iB) (w₂ : φC ≫ ι = β ≫ j)
    (w₃ : φC ≫ iD = i' ≫ φ) (w₄ : φ ≫ iB = iT)
    {O O' : Y.Sheaf A} {P' : B.Sheaf A} {Q : P.Sheaf A} (e : O ⟶ O')
    (ψ : (pullback A iB).obj O ⟶ P') (χ : (pullback A φ).obj P' ⟶ Q)
    (ω : (pullback A iT).obj O' ⟶ Q)
    (hω : (pullback A φ).map ψ ≫ χ =
      (pullbackCompIsoOfEq A w₄).hom.app O ≫ (pullback A iT).map e ≫ ω) :
    (pullbackCompIsoOfEq A w₂).inv.app ((pullback A iC).obj O) ≫
      (pullback A φC).map ((pullbackCompIsoOfEq A w₁).hom.app O ≫
        (pullbackCompIsoOfEq A (f := iD) (g := iB) rfl).inv.app O) ≫
      (pullback A φC).map ((pullback A iD).map ψ) ≫
      (pullbackCompIsoOfEq A w₃).hom.app P' ≫
      (pullbackCompIsoOfEq A (f := i') (g := φ) rfl).inv.app P' ≫
      (pullback A i').map χ =
    (pullback A (β ≫ j)).map ((pullback A iC).map e) ≫
      ((pullbackCompIsoOfEq A (f := β ≫ j) (g := iC) (h := i' ≫ iT)
          (by rw [← w₂, Category.assoc, w₁, ← Category.assoc, w₃, Category.assoc, w₄])).hom.app
          O' ≫
        (pullbackCompIsoOfEq A (f := i') (g := iT) rfl).inv.app O') ≫
      (pullback A i').map ω := by
  rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality_assoc,
    ← Functor.map_comp, hω, Category.assoc, pullbackCompIsoOfEq_hom_naturality_assoc,
    pullbackCompIsoOfEq_inv_naturality_assoc]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  simp only [Category.assoc]
  subst w₄
  rw [← cancel_mono ((pullbackCompIsoOfEq A (f := i') (g := φ ≫ iB) rfl).hom.app O)]
  simp

/-- Under two functors `G₁` and `G₂`, for `a ≫ b = h₀`, `c ≫ r = h₀` and `r = 𝟙 Z`, an equality
`e : F = G` of sheaves on `Z`, carried through the identifications of iterated pullbacks
`a^* b^* ≅ h₀^* ≅ c^* r^*` and `r^* ≅ 𝟙` (`TopCat.Sheaf.pullbackIdIso`), meets its inverse and
cancels. -/
@[reassoc]
theorem map_map_pullback_map_eqToHom_comp_pullbackCompIsoOfEq {C D : Type*} [Category C]
    [Category D] {V B Z : TopCat.{w}} (G₁ : V.Sheaf A ⥤ C) (G₂ : C ⥤ D)
    (a : V ⟶ B) (b : B ⟶ Z) (c : V ⟶ Z) {r : Z ⟶ Z} {h₀ : V ⟶ Z} (hab : a ≫ b = h₀)
    (hcr : c ≫ r = h₀) (hr : r = 𝟙 Z) {F G : Z.Sheaf A} (e : F = G) :
    G₂.map (G₁.map ((pullback _ a).map ((pullback _ b).map (eqToHom e)))) ≫
      G₂.map (G₁.map ((pullbackCompIsoOfEq _ hab).hom.app G)) ≫
      G₂.map (G₁.map ((pullbackCompIsoOfEq _ hcr).inv.app G)) ≫
      G₂.map (G₁.map ((pullback _ c).map
        (eqToHom (congrArg (fun g ↦ (pullback _ g).obj G) hr) ≫
          (pullbackIdIso _ Z).hom.app G ≫ eqToHom e.symm))) =
    G₂.map (G₁.map ((pullbackCompIsoOfEq _ hab).hom.app F)) ≫
      G₂.map (G₁.map ((pullbackCompIsoOfEq _ (hr ▸ hcr : c ≫ 𝟙 Z = h₀)).inv.app F)) ≫
      G₂.map (G₁.map ((pullback _ c).map ((pullbackIdIso _ Z).hom.app F))) := by
  subst e
  simp only [← Functor.map_comp]
  congr 2
  simp [pullbackCompIsoOfEq_inv_app_comp_pullback_map_eqToHom_assoc hcr hr]

end Prism

variable {k : Type w} [CommRing k]

/-- **Restricting a compatibility of twisted sheaves to subspaces.** On spaces `C` and `C'`, let
`Φ : Hom(Λ, i^* oJ) ⟶ ψC^* oI` and `Φ' : Hom(Λ', i'^* oJ') ⟶ ψC'^* oI'` be morphisms of sheaves
of `k`-modules, where `Hom(Λ, -)` is `sheafCompose _ (ihom Λ)`. Suppose (`hC`) that `φC^* Φ`,
followed by `ψC'^*` of `RI : χ^* oI ⟶ oI'`, is `n` times `Φ'` preceded by `i'^*` of
`RJ : φ^* oJ ⟶ oJ'` inside the twist and by the precomposition with `M : Λ' ⟶ Λ`, the iterated
pullbacks being identified along `φC ≫ i = i' ≫ φ` and `φC ≫ ψC = ψC' ≫ χ`.

Restrict `Φ` along `r : W ⟶ C` to a morphism `Hom(Λ, w^* z^* oJ) ⟶ ψ^* zI^* oI`, through
the squares `w ≫ z = r ≫ i` and `ψ ≫ zI = r ≫ ψC`, and `Φ'` along `r' : W' ⟶ C'` in the same
way, and let `RJ` and `RI` induce `eZ^* z^* oJ ⟶ z'^* oJ'` and `eI^* zI^* oI ⟶ zI'^* oI'`
through the squares `z' ≫ φ = eZ ≫ z` and `zI' ≫ χ = eI ≫ zI`. Then the restrictions satisfy
the same compatibility, with the same factor `n`, along `eW : W' ⟶ W`, for the squares
`eW ≫ w = w' ≫ eZ`, `eW ≫ ψ = ψ' ≫ eI` and `eW ≫ r = r' ≫ φC`. -/
theorem pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm {ZI' ZI XI' XI : TopCat.{w}}
    {ψC : C ⟶ XI} {ψC' : C' ⟶ XI'}
    {χ : XI' ⟶ XI} {ψ : W ⟶ ZI} {zI : ZI ⟶ XI} {ψ' : W' ⟶ ZI'} {zI' : ZI' ⟶ XI'}
    {eI : ZI' ⟶ ZI} (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (hψ : ψ ≫ zI = r ≫ ψC) (hψ' : ψ' ≫ zI' = r' ≫ ψC')
    (sqI : zI' ≫ χ = eI ≫ zI) (sqWψ : eW ≫ ψ = ψ' ≫ eI) (sqCψ : φC ≫ ψC = ψC' ≫ χ)
    (Λ Λ' : ModuleCat.{w} k) [Limits.PreservesFilteredColimits (ihom Λ)]
    [Limits.PreservesFilteredColimits (ihom Λ')] (M : Λ' ⟶ Λ)
    (oJ : Y.Sheaf (ModuleCat.{w} k)) (oJ' : X'.Sheaf (ModuleCat.{w} k))
    (oI : XI.Sheaf (ModuleCat.{w} k)) (oI' : XI'.Sheaf (ModuleCat.{w} k))
    (RJ : (pullback _ φ).obj oJ ⟶ oJ') (RI : (pullback _ χ).obj oI ⟶ oI')
    (Φ : (sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ) ⟶ (pullback _ ψC).obj oI)
    (Φ' : (sheafCompose _ (ihom Λ')).obj ((pullback _ i').obj oJ') ⟶ (pullback _ ψC').obj oI')
    (n : ℤ)
    (hC : (pullback _ φC).map Φ ≫ (pullbackCompIsoOfComm _ sqCψ).hom.app oI ≫
        (pullback _ ψC').map RI =
      n • ((pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ) ≫
        (sheafCompose_map _ (pre M)).app ((pullback _ i').obj oJ') ≫ Φ')) :
    (pullback _ eW).map ((sheafCompose _ (ihom Λ)).map
          ((pullbackCompIsoOfEq _ hWC).hom.app oJ ≫
            (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app oJ) ≫
        (pullbackSheafComposeIso (ihom Λ) r).inv.app ((pullback _ i).obj oJ) ≫
        (pullback _ r).map Φ ≫
        (pullbackCompIsoOfEq _ (f := r) (g := ψC) rfl).hom.app oI ≫
        (pullbackCompIsoOfEq _ hψ).inv.app oI) ≫
      (pullbackCompIsoOfComm _ sqWψ).hom.app ((pullback _ zI).obj oI) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm _ sqI).inv.app oI ≫ (pullback _ zI').map RI) =
    n • ((pullbackSheafComposeIso (ihom Λ) eW).hom.app
        ((pullback _ w).obj ((pullback _ z).obj oJ)) ≫
      (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj oJ) ≫
        (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app oJ ≫ (pullback _ z').map RJ)) ≫
      (sheafCompose_map _ (pre M)).app ((pullback _ w').obj ((pullback _ z').obj oJ')) ≫
      (sheafCompose _ (ihom Λ')).map
          ((pullbackCompIsoOfEq _ hWC').hom.app oJ' ≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app oJ') ≫
        (pullbackSheafComposeIso (ihom Λ') r').inv.app ((pullback _ i').obj oJ') ≫
        (pullback _ r').map Φ' ≫
        (pullbackCompIsoOfEq _ (f := r') (g := ψC') rfl).hom.app oI' ≫
        (pullbackCompIsoOfEq _ hψ').inv.app oI') := by
  -- absorb the precomposition with `M` into `Φ'`
  rw [← (sheafCompose_map _ (pre M)).naturality_assoc]
  simp only [Functor.comp_obj]
  rw [← pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  simp only [← Functor.map_comp_assoc (pullback _ r')]
  generalize (sheafCompose_map _ (pre M)).app ((pullback _ i').obj oJ') ≫ Φ' = Φ'' at hC ⊢
  -- the footprint side: move `RI` to the front and compare the identifications
  have hF : (pullbackCompIsoOfComm _ sqr).inv.app ((pullback _ ψC).obj oI) ≫
      (pullback _ eW).map ((pullbackCompIsoOfEq _ (f := r) (g := ψC) rfl).hom.app oI ≫
        (pullbackCompIsoOfEq _ hψ).inv.app oI) ≫
      (pullbackCompIsoOfComm _ sqWψ).hom.app ((pullback _ zI).obj oI) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm _ sqI).inv.app oI ≫ (pullback _ zI').map RI) =
      (pullback _ r').map ((pullbackCompIsoOfComm _ sqCψ).hom.app oI ≫
        (pullback _ ψC').map RI) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := ψC') rfl).hom.app oI' ≫
        (pullbackCompIsoOfEq _ hψ').inv.app oI' := by
    have := (Iso.inv_comp_eq ((pullback _ r').mapIso ((pullbackCompIsoOfComm _ sqCψ).app oI))).1
      (pullbackCompIsoOfEq_prism_of_comm' hψ hψ' sqI sqWψ sqr sqCψ oI)
    simp only [Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc,
      pullbackCompIsoOfComm_inv_app] at this ⊢
    rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality,
      ← reassoc_of% this]
  -- the twist side: move `RJ` to the end and compare the identifications
  have hT : (pullback _ eW).map ((sheafCompose _ (ihom Λ)).map
          ((pullbackCompIsoOfEq _ hWC).hom.app oJ ≫
            (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app oJ)) ≫
        (pullback _ eW).map ((pullbackSheafComposeIso (ihom Λ) r).inv.app ((pullback _ i).obj oJ)) ≫
        (pullbackCompIsoOfComm _ sqr).hom.app
          ((sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ)) ≫
        (pullback _ r').map ((pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ) ≫
          (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
            (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫
            (pullback _ i').map RJ)) =
      (pullbackSheafComposeIso (ihom Λ) eW).hom.app ((pullback _ w).obj ((pullback _ z).obj oJ)) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqW).hom.app
            ((pullback _ z).obj oJ) ≫
          (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app oJ ≫
            (pullback _ z').map RJ)) ≫
        (sheafCompose _ (ihom Λ)).map
          ((pullbackCompIsoOfEq _ hWC').hom.app oJ' ≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app oJ') ≫
        (pullbackSheafComposeIso (ihom Λ) r').inv.app ((pullback _ i').obj oJ') := by
    -- the identifications of pullbacks of `oJ`, with `RJ` moved to the end
    have hI : (pullback _ eW).map ((pullbackCompIsoOfEq _ hWC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app oJ) ≫
        (pullbackCompIsoOfComm _ sqr).hom.app ((pullback _ i).obj oJ) ≫
        (pullback _ r').map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ) =
        (pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj oJ) ≫
          (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app oJ ≫
            (pullback _ z').map RJ) ≫
          (pullbackCompIsoOfEq _ hWC').hom.app oJ' ≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app oJ' := by
      have := pullbackCompIsoOfEq_prism_of_comm hWC hWC' sqZ sqW sqr sqC oJ
      simp only [pullbackCompIsoOfComm_hom_app, Functor.map_comp, Category.assoc] at this ⊢
      rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality,
        ← reassoc_of% this]
    -- moving `ihom Λ` past the identification of the square `sqr`
    have h1 : (pullback _ eW).map ((pullbackSheafComposeIso (ihom Λ) r).inv.app
          ((pullback _ i).obj oJ)) ≫
        (pullbackCompIsoOfComm _ sqr).hom.app
          ((sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ)) ≫
        (pullback _ r').map
          ((pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ)) =
      (pullbackSheafComposeIso (ihom Λ) eW).hom.app _ ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqr).hom.app _) ≫
        (pullbackSheafComposeIso (ihom Λ) r').inv.app _ := by
      rw [← pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Functor.comp_obj,
        Category.comp_id]
    have hI' := congrArg (sheafCompose (Opens.grothendieckTopology W') (ihom Λ)).map hI
    simp only [Functor.map_comp, Category.assoc] at hI' ⊢
    rw [reassoc_of% h1]
    simp only [pullbackSheafComposeIso_inv_naturality_assoc,
      pullbackSheafComposeIso_inv_naturality]
    -- `erw`: the naturality square of `pullbackSheafComposeIso (ihom Λ) eW` is stated for the
    -- composite functors, which `rw` does not match against the applied form of the goal
    erw [(pullbackSheafComposeIso (ihom Λ) eW).hom.naturality_assoc,
      (pullbackSheafComposeIso (ihom Λ) eW).hom.naturality_assoc]
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [reassoc_of% hI']
  have hH := congrArg (pullback _ r').map hC
  have hN : (pullback _ eW).map ((pullback _ r).map Φ) =
      (pullbackCompIsoOfComm _ sqr).hom.app _ ≫ (pullback _ r').map ((pullback _ φC).map Φ) ≫
        (pullbackCompIsoOfComm _ sqr).inv.app _ :=
    (NatIso.naturality_2 (pullbackCompIsoOfComm _ sqr) Φ).symm
  simp only [Functor.map_comp, Functor.map_zsmul, Category.assoc] at hF hT hH ⊢
  rw [hN]
  simp only [Category.assoc]
  rw [hF, reassoc_of% hH]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
  rw [reassoc_of% hT]

/-- `pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm` for a single twisting line: `Φ` and `Φ'`
are both twisted by `Hom(Λ, -)` and `M = 𝟙 Λ`. If `φC^* Φ`, followed by `ψC'^*` of `RI`, is `n`
times `Φ'` preceded by `i'^*` of `RJ` inside the twist (`hC`), then the restrictions of `Φ` along
`r` and of `Φ'` along `r'` satisfy the same compatibility along `eW`, again with no change of
twisting line. -/
theorem pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id {ZI' ZI XI' XI : TopCat.{w}}
    {ψC : C ⟶ XI} {ψC' : C' ⟶ XI'}
    {χ : XI' ⟶ XI} {ψ : W ⟶ ZI} {zI : ZI ⟶ XI} {ψ' : W' ⟶ ZI'} {zI' : ZI' ⟶ XI'}
    {eI : ZI' ⟶ ZI} (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (hψ : ψ ≫ zI = r ≫ ψC) (hψ' : ψ' ≫ zI' = r' ≫ ψC')
    (sqI : zI' ≫ χ = eI ≫ zI) (sqWψ : eW ≫ ψ = ψ' ≫ eI) (sqCψ : φC ≫ ψC = ψC' ≫ χ)
    (Λ : ModuleCat.{w} k) [Limits.PreservesFilteredColimits (ihom Λ)]
    (oJ : Y.Sheaf (ModuleCat.{w} k)) (oJ' : X'.Sheaf (ModuleCat.{w} k))
    (oI : XI.Sheaf (ModuleCat.{w} k)) (oI' : XI'.Sheaf (ModuleCat.{w} k))
    (RJ : (pullback _ φ).obj oJ ⟶ oJ') (RI : (pullback _ χ).obj oI ⟶ oI')
    (Φ : (sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ) ⟶ (pullback _ ψC).obj oI)
    (Φ' : (sheafCompose _ (ihom Λ)).obj ((pullback _ i').obj oJ') ⟶ (pullback _ ψC').obj oI')
    (n : ℤ)
    (hC : (pullback _ φC).map Φ ≫ (pullbackCompIsoOfComm _ sqCψ).hom.app oI ≫
        (pullback _ ψC').map RI =
      n • ((pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ) ≫
        Φ')) :
    (pullback _ eW).map ((sheafCompose _ (ihom Λ)).map
          ((pullbackCompIsoOfEq _ hWC).hom.app oJ ≫
            (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app oJ) ≫
        (pullbackSheafComposeIso (ihom Λ) r).inv.app ((pullback _ i).obj oJ) ≫
        (pullback _ r).map Φ ≫
        (pullbackCompIsoOfEq _ (f := r) (g := ψC) rfl).hom.app oI ≫
        (pullbackCompIsoOfEq _ hψ).inv.app oI) ≫
      (pullbackCompIsoOfComm _ sqWψ).hom.app ((pullback _ zI).obj oI) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm _ sqI).inv.app oI ≫ (pullback _ zI').map RI) =
    n • ((pullbackSheafComposeIso (ihom Λ) eW).hom.app
        ((pullback _ w).obj ((pullback _ z).obj oJ)) ≫
      (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj oJ) ≫
        (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app oJ ≫ (pullback _ z').map RJ)) ≫
      (sheafCompose _ (ihom Λ)).map
          ((pullbackCompIsoOfEq _ hWC').hom.app oJ' ≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app oJ') ≫
        (pullbackSheafComposeIso (ihom Λ) r').inv.app ((pullback _ i').obj oJ') ≫
        (pullback _ r').map Φ' ≫
        (pullbackCompIsoOfEq _ (f := r') (g := ψC') rfl).hom.app oI' ≫
        (pullbackCompIsoOfEq _ hψ').inv.app oI') := by
  have key := pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm hWC hWC' sqZ sqW sqr sqC hψ hψ'
    sqI sqWψ sqCψ Λ Λ (𝟙 Λ) oJ oJ' oI oI' RJ RI Φ Φ' n
    (by rwa [pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp])
  rwa [pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] at key

end TopCat.Sheaf

end

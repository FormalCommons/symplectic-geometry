/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.CompHaus
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# Flow category diagrams

A flow category diagram over a semisimplicial set `Z` [Pardon2016, §7.1] is a set of generators
over the vertices of `Z` together with a flow module of compact Hausdorff spaces, the flow
spaces, which is stratified by its strata: each flow space `X t` maps to the strata of `X` at `t`,
compatibly with the product and face maps, so that the product of the flow spaces of the factors
of a stratum `s` is identified with the closed subspace `X t ^≤ s`; and two finiteness conditions
hold for the action of the generators.

## Main definitions

* `FlowCategoryDiagram Z`: a flow category diagram over `Z`, with the flow module `X` in
  `CompHaus` (with the cartesian product), its stratification `stratum`, the identification
  of the products of factors with the closed strata (`isClosedEmbedding_totalMap`,
  `range_totalMap`), and the two finiteness conditions `finite_lt_action` and
  `bddBelow_action`.
* `FlowCategoryDiagram.strata D t`: the strata of the flow module of `D` at `t`, ordered as
  strata are.
* `FlowCategoryDiagram.totalHomeomorph`: the product of the flow spaces of the factors of a
  stratum `s` is homeomorphic to the closed stratum `X t ^≤ s`.
* `Triple.translate`, `Stratum.translate`: the triple `(σ, h + p, h + q)`, and the stratum with
  translated generators, for maps `h + ·` of the generators that add `a h` to their action.
* `FlowCategoryDiagram.IsEquivariant D H`: an action of an additive group `H` on the generators,
  free and compatible with the grading and the action through homomorphisms `gr : H →+ ℤ` and
  `a : H →+ ℝ`, together with isomorphisms of flow spaces `X t ≅ X (h + t)` that obey the laws
  of an action and commute with the product and face maps and with the stratification.
* `FlowCategoryDiagram.empty Z`: the diagram with no generators, an example of a flow category
  diagram, equivariant for every group (`FlowCategoryDiagram.isEquivariantEmpty`).

## Implementation notes

The group `H` is written additively and acts on the left, as in
`design/flow-category-diagrams.md`. The flow spaces live in `CompHaus`, so their isomorphisms are
homeomorphisms. The laws of the action on the flow spaces compare spaces of triples that are
equal but not syntactically so (`0 + t` and `t`); they are stated with `eqToHom` along any proof
of that equality. The translates of the sources of a product or face map are the sources of the
translated map (`Triple.IsProd.translate`, `Triple.IsFace.translate`), and a stratum translates
to a stratum (`Stratum.translate`), so that the compatibility of the action with the product and
face maps and with the stratification needs no further transport.

The stratification is Tau Ceti's `TauCeti.IsStratification`, whose closed strata `X t ^≤ s` are
closed; as the strata are finite, the sets `X t ^≥ s` are then open
(`FlowCategoryDiagram.isOpen_stratum_preimage_Ici`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe w v u

namespace SymplecticGeometry

open SemiSSet

/-! ### Flow category diagrams -/

/-- A flow category diagram over a semisimplicial set `Z` [Pardon2016, Definition 7.2.1]:
generators `P` and a flow module `X` of compact Hausdorff spaces such that

* every triple has finitely many strata of `X` (`finite_strata`);
* every flow space `X t` is stratified by the strata of `X` at `t` (`stratum`,
  `isStratification_stratum`), compatibly with the product and face maps (`stratum_prod`,
  `stratum_face`), and for every stratum `s` the product of the flow spaces of the factors of `s`
  maps homeomorphically onto the closed stratum `X t ^≤ s` (`isClosedEmbedding_totalMap`,
  `range_totalMap`);
* for every simplex `σ`, generator `p` and bound `M`, there are finitely many `q` with `X (σ, p, q)`
  nonempty and `a q < a p + M` (`finite_lt_action`);
* for every simplex `σ`, the differences `a q - a p` over the nonempty `X (σ, p, q)` are bounded
  below (`bddBelow_action`).

Milestone: *Flow category diagram* (`21FF4`, `C7JTZ@1`), the diagrams without symmetries. -/
structure FlowCategoryDiagram (Z : SemiSSet.{u}) where
  /-- The generators. -/
  P : Generators.{v, u} Z
  /-- The flow module of compact Hausdorff spaces, the flow spaces. -/
  X : FlowModule P CompHaus.{w}
  /-- Every triple has finitely many strata. -/
  finite_strata (t : Triple P) : (X.strata (fun K ↦ IsEmpty K) t).Finite
  /-- The stratification of the flow space of a triple by its strata. -/
  stratum (t : Triple P) : X.obj t → X.strata (fun K ↦ IsEmpty K) t
  /-- `stratum t` is a stratification: its closed strata are closed. -/
  isStratification_stratum (t : Triple P) : TauCeti.IsStratification (stratum t)
  /-- The stratum of the image of a product map is the product of the strata. -/
  stratum_prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (x : ↑(X.obj t₁ ⊗ X.obj t₂)) :
    (stratum t (X.prod h x)).val = Stratum.prod h (stratum t₁ x.1).val (stratum t₂ x.2).val
  /-- The stratum of the image of a face map is the face of the stratum. -/
  stratum_face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (x : X.obj t') :
    (stratum t (X.face h x)).val = (stratum t' x).val.face h
  /-- The product of the flow spaces of the factors of a stratum embeds as a closed subspace. -/
  isClosedEmbedding_totalMap {t : Triple P} (s : X.strata (fun K ↦ IsEmpty K) t) :
    IsClosedEmbedding (X.totalMap s.val)
  /-- The image of the product of the flow spaces of the factors of `s` is the closed stratum
  `X t ^≤ s`. -/
  range_totalMap {t : Triple P} (s : X.strata (fun K ↦ IsEmpty K) t) :
    Set.range (X.totalMap s.val) = stratum t ⁻¹' Set.Iic s
  /-- For a simplex `σ`, a generator `p` and a bound `M`, finitely many `q` have `X (σ, p, q)`
  nonempty and `a q < a p + M`. -/
  finite_lt_action {n : ℕ} (σ : Z.obj (op ⦋n⦌ₛ)) (p : P.P (vertex σ 0)) (M : ℝ) :
    {q : P.P (vertex σ (Fin.last n)) | ∃ lt : n = 0 → P.a p < P.a q,
      Nonempty (X.obj ⟨n, σ, p, q, lt⟩) ∧ P.a q < P.a p + M}.Finite
  /-- For a simplex `σ`, the differences `a q - a p` over the nonempty flow spaces `X (σ, p, q)`
  are bounded below. -/
  bddBelow_action {n : ℕ} (σ : Z.obj (op ⦋n⦌ₛ)) :
    BddBelow {r : ℝ | ∃ (p : P.P (vertex σ 0)) (q : P.P (vertex σ (Fin.last n)))
      (lt : n = 0 → P.a p < P.a q), Nonempty (X.obj ⟨n, σ, p, q, lt⟩) ∧ P.a q - P.a p = r}

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{u}} (D : FlowCategoryDiagram.{w, v, u} Z)

/-- The strata of a flow category diagram at a triple `t`: the strata of `t` whose factors lie
in the support of the flow module, the triples with a nonempty flow space and those built from
them by product and face maps. They are ordered as strata of `t`. -/
noncomputable abbrev strata (t : Triple D.P) : Set (Stratum t) :=
  D.X.strata (fun K ↦ IsEmpty K) t

lemma strata_def (t : Triple D.P) : D.strata t = D.X.strata (fun K ↦ IsEmpty K) t := (rfl)

instance (t : Triple D.P) : Finite (D.strata t) := (D.finite_strata t).to_subtype

/-- The closed strata `X t ^≤ s` are closed. -/
lemma isClosed_stratum_preimage_Iic {t : Triple D.P} (s : D.strata t) :
    IsClosed (D.stratum t ⁻¹' Set.Iic s) :=
  TauCeti.isStratification_iff.1 (D.isStratification_stratum t) s

/-- The open strata `X t ^≥ s` are open. -/
lemma isOpen_stratum_preimage_Ici {t : Triple D.P} (s : D.strata t) :
    IsOpen (D.stratum t ⁻¹' Set.Ici s) :=
  (D.isStratification_stratum t).isOpen_preimage (IsUpperSet.Ici s)

/-- The product of the flow spaces of the factors of a stratum `s` of `t` is homeomorphic,
through the total map of the flow module, to the closed stratum `X t ^≤ s`. -/
noncomputable def totalHomeomorph {t : Triple D.P} (s : D.strata t) :
    D.X.totalObj s.val ≃ₜ (D.stratum t ⁻¹' Set.Iic s) :=
  (D.isClosedEmbedding_totalMap s).toHomeomorph.trans (Homeomorph.setCongr (D.range_totalMap s))

@[simp]
lemma coe_totalHomeomorph_apply {t : Triple D.P} (s : D.strata t) (x : D.X.totalObj s.val) :
    (D.totalHomeomorph s x : D.X.obj t) = D.X.totalMap s.val x := (rfl)

end FlowCategoryDiagram

/-! ### Translating triples -/

/-- A family of maps of the generators over each vertex sends heterogeneously equal generators
over equal vertices to heterogeneously equal generators. -/
lemma Generators.heq_apply_of_heq {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}
    (f : ∀ z, P.P z → P.P z) {z z' : Z.obj (op ⦋0⦌ₛ)} (hz : z = z') {x : P.P z} {y : P.P z'}
    (hxy : x ≍ y) : f z x ≍ f z' y := by
  subst hz; rw [eq_of_heq hxy]

namespace Triple

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*}

/-- The translate `(σ, h + p, h + q)` of a triple `t = (σ, p, q)` by `h`, for a family of maps
`vadd z h` on the generators over each vertex `z` that shift the action by `a h`. -/
@[expose] def translate (vadd : ∀ z, H → P.P z → P.P z) (a : H → ℝ)
    (a_vadd : ∀ z h p, P.a (vadd z h p) = a h + P.a p) (h : H) (t : Triple P) : Triple P where
  n := t.n
  σ := t.σ
  p := vadd _ h t.p
  q := vadd _ h t.q
  lt hn := by rw [a_vadd, a_vadd]; exact add_lt_add_right (t.lt hn) _

variable (vadd : ∀ z, H → P.P z → P.P z) (a : H → ℝ)
  (a_vadd : ∀ z h p, P.a (vadd z h p) = a h + P.a p) (h : H) (t : Triple P)

@[simp]
lemma n_translate : (t.translate vadd a a_vadd h).n = t.n := (rfl)

@[simp]
lemma σ_translate : (t.translate vadd a a_vadd h).σ = t.σ := (rfl)

@[simp]
lemma p_translate : (t.translate vadd a a_vadd h).p = vadd _ h t.p := (rfl)

@[simp]
lemma q_translate : (t.translate vadd a a_vadd h).q = vadd _ h t.q := (rfl)

/-- Translating commutes with restricting a triple to a face of its simplex. -/
lemma translate_restrict {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1)) {i j : Fin (t.n + 1)}
    (hi : e 0 = i) (hj : e (Fin.last m) = j) (p : P.P (vertex t.σ i)) (q : P.P (vertex t.σ j))
    (hpq : m = 0 → P.a p < P.a q) :
    (t.restrict e hi hj p q hpq).translate vadd a a_vadd h =
      (t.translate vadd a a_vadd h).restrict e hi hj (vadd _ h p) (vadd _ h q)
        (fun hm ↦ (a_vadd _ h p).trans_lt ((add_lt_add_right (hpq hm) (a h)).trans_eq
          (a_vadd _ h q).symm)) := by
  have hpq' : m = 0 → P.a (vadd _ h p) < P.a (vadd _ h q) := fun hm ↦
    (a_vadd _ h p).trans_lt ((add_lt_add_right (hpq hm) (a h)).trans_eq (a_vadd _ h q).symm)
  refine Triple.ext rfl HEq.rfl ?_ ?_
  · exact (Generators.heq_apply_of_heq (fun z ↦ vadd z h)
      ((vertex_face _ _ _).trans (congrArg _ hi)) (p_restrict_heq ..)).trans
      (p_restrict_heq _ e hi hj _ _ hpq').symm
  · exact (Generators.heq_apply_of_heq (fun z ↦ vadd z h)
      ((vertex_face _ _ _).trans (congrArg _ hj)) (q_restrict_heq ..)).trans
      (q_restrict_heq _ e hi hj _ _ hpq').symm

/-- The translates of the sources of a product map are the sources of a product map into the
translate of its target. -/
lemma IsProd.translate {t₁ t₂ : Triple P} (hp : t.IsProd t₁ t₂) :
    (t.translate vadd a a_vadd h).IsProd (t₁.translate vadd a a_vadd h)
      (t₂.translate vadd a a_vadd h) := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := (isProd_iff ..).1 hp
  exact (isProd_iff ..).2 ⟨k, hk, vadd _ h q,
    fun hk ↦ (a_vadd _ h t.p).trans_lt ((add_lt_add_right (hl hk) (a h)).trans_eq
      (a_vadd _ h q).symm),
    fun hk ↦ (a_vadd _ h q).trans_lt ((add_lt_add_right (hr hk) (a h)).trans_eq
      (a_vadd _ h t.q).symm),
    translate_restrict .., translate_restrict ..⟩

/-- The translate of the source of a face map is the source of the face map of the
translate. -/
lemma IsFace.translate {t' : Triple P} {k : ℕ} (hf : t.IsFace k t') :
    (t.translate vadd a a_vadd h).IsFace k (t'.translate vadd a a_vadd h) := by
  obtain ⟨h₀, h₁, rfl⟩ := (isFace_iff ..).1 hf
  exact (isFace_iff ..).2 ⟨h₀, h₁, translate_restrict ..⟩

end Triple

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*}
  (vadd : ∀ z, H → P.P z → P.P z) (a : H → ℝ)
  (a_vadd : ∀ z h p, P.a (vadd z h p) = a h + P.a p) (h : H) {t : Triple P}

/-- The translate of a stratum of `t` by `h`: the stratum of the translate of `t` with the same
vertices and cut points, and the translates of its generators. -/
@[expose] def translate (s : Stratum t) : Stratum (t.translate vadd a a_vadd h) where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := vadd _ h (s.p i)
  p_zero := Generators.heq_apply_of_heq (fun z ↦ vadd z h)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_zero).trans s.j_zero)) s.p_zero
  p_last := Generators.heq_apply_of_heq (fun z ↦ vadd z h)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_last).trans s.j_last)) s.p_last
  lt i hi := (a_vadd _ h _).trans_lt ((add_lt_add_right (s.lt i hi) (a h)).trans_eq
    (a_vadd _ h _).symm)

variable (s : Stratum t)

@[simp]
lemma ℓ_translate : (s.translate vadd a a_vadd h).ℓ = s.ℓ := (rfl)

@[simp]
lemma j_translate : (s.translate vadd a a_vadd h).j = s.j := (rfl)

@[simp]
lemma m_translate : (s.translate vadd a a_vadd h).m = s.m := (rfl)

@[simp]
lemma a_translate : (s.translate vadd a a_vadd h).a = s.a := (rfl)

@[simp]
lemma p_translate (i : Fin (s.m + 1)) : (s.translate vadd a a_vadd h).p i = vadd _ h (s.p i) :=
  (rfl)

end Stratum

/-! ### Symmetries -/

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{u}}

/-- A flow category diagram is equivariant under an additive group `H`, with homomorphisms
`gr : H →+ ℤ` and `a : H →+ ℝ` [Pardon2016, Definition 7.2.1], when `H` acts freely on
the generators over each vertex, adding `gr h` to the grading and `a h` to the action, and acts on
the flow spaces by isomorphisms (homeomorphisms) `X t ≅ X (h + t)` such that

* `0` acts as the identity and `h₁ + h₂` as `h₂` followed by `h₁` (`iso_zero`, `iso_add`);
* the isomorphisms commute with the product and face maps (`iso_prod`, `iso_face`);
* they carry the stratification of `X t` to that of `X (h + t)`: the stratum of the image of `x`
  is the translate of the stratum of `x` (`stratum_iso`).

Milestone: *Flow category diagram* (`21FF4`, `C7JTZ@1`), the symmetries. -/
structure IsEquivariant (D : FlowCategoryDiagram.{w, v, u} Z) (H : Type*) [AddGroup H] where
  /-- The grading of the group. -/
  gr : H →+ ℤ
  /-- The action of the group. -/
  a : H →+ ℝ
  /-- The action of `H` on the generators over each vertex. -/
  vadd (z : Z.obj (op ⦋0⦌ₛ)) : H → D.P.P z → D.P.P z
  /-- `0` acts as the identity on the generators. -/
  zero_vadd (z : Z.obj (op ⦋0⦌ₛ)) (p : D.P.P z) : vadd z 0 p = p
  /-- `h₁ + h₂` acts as `h₂` followed by `h₁` on the generators. -/
  add_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h₁ h₂ : H) (p : D.P.P z) :
    vadd z (h₁ + h₂) p = vadd z h₁ (vadd z h₂ p)
  /-- The action on the generators is free. -/
  eq_zero_of_vadd_eq (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : vadd z h p = p → h = 0
  /-- The action adds `gr h` to the grading. -/
  gr_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.gr (vadd z h p) = gr h + D.P.gr p
  /-- The action adds `a h` to the action. -/
  a_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.a (vadd z h p) = a h + D.P.a p
  /-- The isomorphism of flow spaces from a triple to its translate. -/
  iso (h : H) (t : Triple D.P) : D.X.obj t ≅ D.X.obj (t.translate vadd a a_vadd h)
  /-- `0` acts as the identity on the flow spaces. -/
  iso_zero (t : Triple D.P) (e : t.translate vadd a a_vadd 0 = t) :
    (iso 0 t).hom ≫ eqToHom (congrArg D.X.obj e) = 𝟙 _
  /-- `h₁ + h₂` acts as `h₂` followed by `h₁` on the flow spaces. -/
  iso_add (h₁ h₂ : H) (t : Triple D.P)
    (e : (t.translate vadd a a_vadd h₂).translate vadd a a_vadd h₁ =
      t.translate vadd a a_vadd (h₁ + h₂)) :
    (iso h₂ t).hom ≫ (iso h₁ _).hom ≫ eqToHom (congrArg D.X.obj e) = (iso (h₁ + h₂) t).hom
  /-- The isomorphisms commute with the product maps. -/
  iso_prod (h : H) {t t₁ t₂ : Triple D.P} (hp : t.IsProd t₁ t₂) :
    D.X.prod hp ≫ (iso h t).hom =
      ((iso h t₁).hom ⊗ₘ (iso h t₂).hom) ≫ D.X.prod (hp.translate vadd a a_vadd h)
  /-- The isomorphisms commute with the face maps. -/
  iso_face (h : H) {t t' : Triple D.P} {k : ℕ} (hf : t.IsFace k t') :
    D.X.face hf ≫ (iso h t).hom = (iso h t').hom ≫ D.X.face (hf.translate vadd a a_vadd h)
  /-- The isomorphisms carry the stratification to the stratification: the stratum of the image
  of `x` is the translate of the stratum of `x`. -/
  stratum_iso (h : H) (t : Triple D.P) (x : D.X.obj t) :
    (D.stratum _ ((iso h t).hom x)).val = (D.stratum t x).val.translate vadd a a_vadd h

namespace IsEquivariant

variable {D : FlowCategoryDiagram.{w, v, u} Z} {H : Type*} [AddGroup H] (E : D.IsEquivariant H)

/-- The translate of a triple by an element of the group. -/
abbrev translate (h : H) (t : Triple D.P) : Triple D.P :=
  t.translate E.vadd E.a E.a_vadd h

/-- The action of an equivariant diagram's group on the generators over a vertex. -/
@[implicit_reducible]
def addAction (z : Z.obj (op ⦋0⦌ₛ)) : AddAction H (D.P.P z) where
  vadd := E.vadd z
  zero_vadd := E.zero_vadd z
  add_vadd := E.add_vadd z

/-- Translating by `0` is the identity on triples. -/
lemma translate_zero (t : Triple D.P) : E.translate 0 t = t := by
  ext
  · exact Triple.n_translate ..
  · exact heq_of_eq (Triple.σ_translate ..)
  · exact heq_of_eq ((Triple.p_translate ..).trans (E.zero_vadd _ _))
  · exact heq_of_eq ((Triple.q_translate ..).trans (E.zero_vadd _ _))

/-- Translating by `h₂` and then by `h₁` is translating by `h₁ + h₂`. -/
lemma translate_translate (h₁ h₂ : H) (t : Triple D.P) :
    E.translate h₁ (E.translate h₂ t) = E.translate (h₁ + h₂) t := by
  ext
  · exact Triple.n_translate ..
  · exact heq_of_eq (Triple.σ_translate ..)
  · exact heq_of_eq ((Triple.p_translate ..).trans (E.add_vadd _ _ _ _).symm)
  · exact heq_of_eq ((Triple.q_translate ..).trans (E.add_vadd _ _ _ _).symm)

/-- The action on the generators is free. -/
lemma vadd_eq_self_iff (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) :
    E.vadd z h p = p ↔ h = 0 :=
  ⟨E.eq_zero_of_vadd_eq z h p, by rintro rfl; exact E.zero_vadd z p⟩

/-- The isomorphism of flow spaces for `0` is the identity, up to the equality `0 + t = t`. -/
lemma iso_zero_hom (t : Triple D.P) :
    (E.iso 0 t).hom = eqToHom (congrArg D.X.obj (E.translate_zero t).symm) := by
  rw [← cancel_mono (eqToHom (congrArg D.X.obj (E.translate_zero t))), E.iso_zero t,
    eqToHom_trans, eqToHom_refl]
  exact E.translate_zero t

end IsEquivariant

/-! ### The empty diagram -/

/-- The generators with no generator over any vertex. -/
@[expose, simps]
def _root_.SymplecticGeometry.Generators.empty (Z : SemiSSet.{u}) : Generators.{v, u} Z where
  P _ := PEmpty
  gr p := p.elim
  a p := p.elim

/-- The empty flow category diagram over `Z`: no generators, hence no triples. -/
@[expose]
noncomputable def empty (Z : SemiSSet.{u}) : FlowCategoryDiagram.{w, v, u} Z where
  P := Generators.empty Z
  X := FlowModule.trivial _ _
  finite_strata t := t.p.elim
  stratum t := t.p.elim
  isStratification_stratum t := t.p.elim
  stratum_prod {t} := t.p.elim
  stratum_face {t} := t.p.elim
  isClosedEmbedding_totalMap {t} := t.p.elim
  range_totalMap {t} := t.p.elim
  finite_lt_action _ p := p.elim
  bddBelow_action _ := ⟨0, by rintro _ ⟨p, -⟩; exact p.elim⟩

/-- The empty flow category diagram is equivariant for every group, acting trivially. -/
noncomputable def isEquivariantEmpty (Z : SemiSSet.{u}) (H : Type*) [AddGroup H] :
    (empty.{w, v, u} Z).IsEquivariant H where
  gr := 0
  a := 0
  vadd _ _ p := p
  zero_vadd _ _ := rfl
  add_vadd _ _ _ _ := rfl
  eq_zero_of_vadd_eq _ _ p := p.elim
  gr_vadd _ _ p := p.elim
  a_vadd _ _ p := p.elim
  iso _ t := t.p.elim
  iso_zero t := t.p.elim
  iso_add _ _ t := t.p.elim
  iso_prod _ {t} := t.p.elim
  iso_face _ {t} := t.p.elim
  stratum_iso _ t := t.p.elim

end FlowCategoryDiagram

end SymplecticGeometry

end

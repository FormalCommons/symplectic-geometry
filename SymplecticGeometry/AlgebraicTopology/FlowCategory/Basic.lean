/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.CompHaus
public import SymplecticGeometry.Logic.Basic
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Refine
import SymplecticGeometry.Order.WellFoundedSet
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
* `FlowCategoryDiagram.factorLT`, `FlowCategoryDiagram.wellFounded_factorLT`: the order on triples
  in which `t'` precedes `t` when it is a factor of a stratum of `D` at `t` other than the top
  one, and its well-foundedness: it is a strict order (transitive by
  `FlowModule.exists_le_factors_eq_mem_strata`, irreflexive since a factor is smaller in the
  lexicographic order of dimension and `a q - a p`), and every triple has finitely many
  predecessors, as it has finitely many strata (`finite_strata`).
* `FlowCategoryDiagram.totalHomeomorph`: the product of the flow spaces of the factors of a
  stratum `s` is homeomorphic to the closed stratum `X t ^≤ s`.
* `Triple.translate`, `Stratum.translate`: the triple `(σ, h +ᵥ p, h +ᵥ q)`, and the stratum with
  translated generators, for maps `h +ᵥ ·` of the generators that add `a h` to their action.
  For an action, translating by `0` and by a sum obeys the laws of an action
  (`Triple.translate_zero`, `Triple.translate_translate`).
* `FlowCategoryDiagram.EquivariantStructure D H`: the data that make `D` equivariant under a
  free action of an additive group `H` on the generators (`AddAction`, `IsCancelVAdd`): its
  compatibility with the grading and the action through homomorphisms `gr : H →+ ℤ` and
  `a : H →+ ℝ`, together with isomorphisms of flow spaces `X t ≅ X (h +ᵥ t)` that obey the laws
  of an action and commute with the product and face maps and with the stratification.
* `FlowCategoryDiagram.empty Z`: the diagram with no generators, an example of a flow category
  diagram, with an equivariant structure for every group
  (`FlowCategoryDiagram.equivariantStructureEmpty`).

## Implementation notes

The group `H` is written additively and acts on the left, as in
`design/flow-category-diagrams.md`. The flow spaces live in `CompHaus`, so their isomorphisms are
homeomorphisms. The laws of the action on the flow spaces compare spaces of triples that are
equal but not syntactically so (`0 +ᵥ t` and `t`); they are stated with `eqToHom` along any proof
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

/-! ### The order of factors -/

/-- The order on triples by factors: `t'` precedes `t` when `t'` is a factor of a stratum of `D`
at `t` other than the top stratum. -/
def factorLT (t' t : Triple D.P) : Prop :=
  ∃ s ∈ D.strata t, s ≠ Stratum.top t ∧ t' ∈ s.factors

lemma factorLT_def (t' t : Triple D.P) :
    D.factorLT t' t ↔ ∃ s ∈ D.strata t, s ≠ Stratum.top t ∧ t' ∈ s.factors := Iff.rfl

/-- Each factor of a stratum of `D` at `t` other than the top stratum precedes `t`. -/
lemma factorLT_factor {t : Triple D.P} {s : Stratum t} (hs : s ∈ D.strata t)
    (hst : s ≠ Stratum.top t) (i : Fin s.m) : D.factorLT (s.factor i) t :=
  ⟨s, hs, hst, s.mem_factors.2 ⟨i, rfl⟩⟩

/-- A triple that precedes `t` is smaller in the lexicographic order on the dimension of the
simplex and then the difference `a q - a p` of the actions. -/
lemma toLex_lt_of_factorLT {t' t : Triple D.P} (h : D.factorLT t' t) :
    toLex (t'.n, D.P.a t'.q - D.P.a t'.p) < toLex (t.n, D.P.a t.q - D.P.a t.p) := by
  obtain ⟨s, -, hs, ht'⟩ := h
  obtain ⟨i, rfl⟩ := s.mem_factors.1 ht'
  exact s.toLex_factor_lt hs i

/-- No triple precedes itself in the order by factors. -/
lemma factorLT_irrefl (t : Triple D.P) : ¬D.factorLT t t :=
  fun h ↦ lt_irrefl _ (D.toLex_lt_of_factorLT h)

/-- The order by factors is transitive: refining a stratum of `t` at a factor `t'` by a stratum
of `t'` gives a stratum of `t` that has the factors of both. -/
lemma factorLT_trans {t'' t' t : Triple D.P} (h₁ : D.factorLT t'' t') (h₂ : D.factorLT t' t) :
    D.factorLT t'' t := by
  obtain ⟨s', hs', -, ht''⟩ := h₁
  obtain ⟨s, hs, hst, ht'⟩ := h₂
  obtain ⟨i, rfl⟩ := s.mem_factors.1 ht'
  obtain ⟨r, hr, hr', hrD⟩ := FlowModule.exists_le_factors_eq_mem_strata hs i hs'
  refine ⟨r, hrD, fun h ↦ hst (top_le_iff.1 (h.symm.trans_le hr)), ?_⟩
  rw [hr']
  exact List.mem_append_left _ (List.mem_append_right _ ht'')

instance : IsStrictOrder (Triple D.P) D.factorLT where
  irrefl := D.factorLT_irrefl
  trans _ _ _ := D.factorLT_trans

/-- A triple has finitely many predecessors in the order by factors: it has finitely many strata,
each with finitely many factors. -/
lemma finite_setOf_factorLT (t : Triple D.P) : {t' | D.factorLT t' t}.Finite := by
  refine ((D.finite_strata t).biUnion fun s _ ↦ s.factors.finite_toSet).subset ?_
  rintro t' ⟨s, hs, -, ht'⟩
  exact Set.mem_biUnion hs ht'

/-- The order on triples by factors is well-founded: it is a strict order in which every triple
has finitely many predecessors. -/
theorem wellFounded_factorLT : WellFounded D.factorLT :=
  .of_finite_setOf_rel D.finite_setOf_factorLT

end FlowCategoryDiagram

/-! ### Translating triples -/

namespace Generators

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*} [∀ z, VAdd H (P.P z)]

/-- Maps `h +ᵥ ·` of the generators that add `a h` to the action preserve the strict order of
the action. -/
lemma a_vadd_lt_a_vadd {a : H → ℝ} (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p)
    (h : H) {z z' : Z.obj (op ⦋0⦌ₛ)} {p : P.P z} {q : P.P z'} (hpq : P.a p < P.a q) :
    P.a (h +ᵥ p) < P.a (h +ᵥ q) := by
  rw [a_vadd, a_vadd]
  exact add_lt_add_right hpq _

end Generators

namespace Triple

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*}

section VAdd

variable [∀ z, VAdd H (P.P z)]

/-- The translate `(σ, h +ᵥ p, h +ᵥ q)` of a triple `t = (σ, p, q)` by `h`, for maps `h +ᵥ ·` of
the generators over each vertex that add `a h` to the action. -/
@[expose] def translate (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p)
    (h : H) (t : Triple P) : Triple P where
  n := t.n
  σ := t.σ
  p := h +ᵥ t.p
  q := h +ᵥ t.q
  lt hn := Generators.a_vadd_lt_a_vadd a_vadd h (t.lt hn)

variable (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H)
  (t : Triple P)

@[simp]
lemma n_translate : (t.translate a a_vadd h).n = t.n := (rfl)

@[simp]
lemma σ_translate : (t.translate a a_vadd h).σ = t.σ := (rfl)

@[simp]
lemma p_translate : (t.translate a a_vadd h).p = h +ᵥ t.p := (rfl)

@[simp]
lemma q_translate : (t.translate a a_vadd h).q = h +ᵥ t.q := (rfl)

/-- Translating commutes with restricting a triple to a face of its simplex. -/
lemma translate_restrict {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1)) {i j : Fin (t.n + 1)}
    (hi : e 0 = i) (hj : e (Fin.last m) = j) (p : P.P (vertex t.σ i)) (q : P.P (vertex t.σ j))
    (hpq : m = 0 → P.a p < P.a q) :
    (t.restrict e hi hj p q hpq).translate a a_vadd h =
      (t.translate a a_vadd h).restrict e hi hj (h +ᵥ p) (h +ᵥ q)
        (fun hm ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hpq hm)) := by
  have hpq' : m = 0 → P.a (h +ᵥ p) < P.a (h +ᵥ q) := fun hm ↦
    Generators.a_vadd_lt_a_vadd a_vadd h (hpq hm)
  refine Triple.ext rfl HEq.rfl ?_ ?_
  · exact (congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      ((vertex_face _ _ _).trans (congrArg _ hi)) (p_restrict_heq ..)).trans
      (p_restrict_heq _ e hi hj _ _ hpq').symm
  · exact (congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      ((vertex_face _ _ _).trans (congrArg _ hj)) (q_restrict_heq ..)).trans
      (q_restrict_heq _ e hi hj _ _ hpq').symm

/-- The translates of the sources of a product map are the sources of a product map into the
translate of its target. -/
lemma IsProd.translate {t₁ t₂ : Triple P} (hp : t.IsProd t₁ t₂) :
    (t.translate a a_vadd h).IsProd (t₁.translate a a_vadd h) (t₂.translate a a_vadd h) := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := (isProd_iff ..).1 hp
  exact (isProd_iff ..).2 ⟨k, hk, h +ᵥ q,
    fun hk ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hl hk),
    fun hk ↦ Generators.a_vadd_lt_a_vadd a_vadd h (hr hk),
    translate_restrict .., translate_restrict ..⟩

/-- The translate of the source of a face map is the source of the face map of the
translate. -/
lemma IsFace.translate {t' : Triple P} {k : ℕ} (hf : t.IsFace k t') :
    (t.translate a a_vadd h).IsFace k (t'.translate a a_vadd h) := by
  obtain ⟨h₀, h₁, rfl⟩ := (isFace_iff ..).1 hf
  exact (isFace_iff ..).2 ⟨h₀, h₁, translate_restrict ..⟩

end VAdd

section AddAction

variable [AddMonoid H] [∀ z, AddAction H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (t : Triple P)

/-- Translating by `0` is the identity on triples. -/
@[simp]
lemma translate_zero : t.translate a a_vadd 0 = t := by
  ext
  · exact n_translate ..
  · exact heq_of_eq (σ_translate ..)
  · exact heq_of_eq ((p_translate ..).trans (zero_vadd _ _))
  · exact heq_of_eq ((q_translate ..).trans (zero_vadd _ _))

/-- Translating by `h₂` and then by `h₁` is translating by `h₁ + h₂`. -/
@[simp]
lemma translate_translate (h₁ h₂ : H) :
    (t.translate a a_vadd h₂).translate a a_vadd h₁ = t.translate a a_vadd (h₁ + h₂) := by
  ext
  · exact n_translate ..
  · exact heq_of_eq (σ_translate ..)
  · exact heq_of_eq ((p_translate ..).trans (add_vadd _ _ _).symm)
  · exact heq_of_eq ((q_translate ..).trans (add_vadd _ _ _).symm)

end AddAction

end Triple

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*} [∀ z, VAdd H (P.P z)]
  (a : H → ℝ) (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t : Triple P}

/-- The translate of a stratum of `t` by `h`: the stratum of the translate of `t` with the same
vertices and cut points, and the translates of its generators. -/
@[expose] def translate (s : Stratum t) : Stratum (t.translate a a_vadd h) where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := h +ᵥ s.p i
  p_zero := congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_zero).trans s.j_zero)) s.p_zero
  p_last := congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
    (congrArg (vertex t.σ) ((congrArg s.j s.a_last).trans s.j_last)) s.p_last
  lt i hi := Generators.a_vadd_lt_a_vadd a_vadd h (s.lt i hi)

variable (s : Stratum t)

@[simp]
lemma ℓ_translate : (s.translate a a_vadd h).ℓ = s.ℓ := (rfl)

@[simp]
lemma j_translate : (s.translate a a_vadd h).j = s.j := (rfl)

@[simp]
lemma m_translate : (s.translate a a_vadd h).m = s.m := (rfl)

@[simp]
lemma a_translate : (s.translate a a_vadd h).a = s.a := (rfl)

@[simp]
lemma p_translate (i : Fin (s.m + 1)) : (s.translate a a_vadd h).p i = h +ᵥ s.p i := (rfl)

end Stratum

/-! ### Symmetries -/

namespace FlowCategoryDiagram

variable {Z : SemiSSet.{u}}

/-- An equivariant structure on a flow category diagram, for an additive group `H` acting freely
on the generators over each vertex (`AddAction`, `IsCancelVAdd`) [Pardon2016, Definition 7.2.1]:
homomorphisms `gr : H →+ ℤ` and `a : H →+ ℝ` such that `h` adds `gr h` to the grading and `a h`
to the action of every generator, and an action of `H` on the flow spaces by isomorphisms
(homeomorphisms) `X t ≅ X (h +ᵥ t)` such that

* `0` acts as the identity and `h₁ + h₂` as `h₂` followed by `h₁` (`iso_zero`, `iso_add`);
* the isomorphisms commute with the product and face maps (`iso_prod`, `iso_face`);
* they carry the stratification of `X t` to that of `X (h +ᵥ t)`: the stratum of the image of
  `x` is the translate of the stratum of `x` (`stratum_iso`).

Milestone: *Flow category diagram* (`21FF4`, `C7JTZ@1`), the symmetries. -/
structure EquivariantStructure (D : FlowCategoryDiagram.{w, v, u} Z) (H : Type*) [AddGroup H]
    [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)] where
  /-- The shift of the grading: `h` adds `gr h` to the grading of every generator. -/
  gr : H →+ ℤ
  /-- The shift of the action: `h` adds `a h` to the action of every generator. -/
  a : H →+ ℝ
  /-- The action of `H` adds `gr h` to the grading. -/
  gr_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.gr (h +ᵥ p) = gr h + D.P.gr p
  /-- The action of `H` adds `a h` to the action. -/
  a_vadd (z : Z.obj (op ⦋0⦌ₛ)) (h : H) (p : D.P.P z) : D.P.a (h +ᵥ p) = a h + D.P.a p
  /-- The isomorphism of flow spaces from a triple to its translate. -/
  iso (h : H) (t : Triple D.P) : D.X.obj t ≅ D.X.obj (t.translate a a_vadd h)
  /-- `0` acts as the identity on the flow spaces. -/
  iso_zero (t : Triple D.P) (e : t.translate a a_vadd 0 = t) :
    (iso 0 t).hom ≫ eqToHom (congrArg D.X.obj e) = 𝟙 _
  /-- `h₁ + h₂` acts as `h₂` followed by `h₁` on the flow spaces. -/
  iso_add (h₁ h₂ : H) (t : Triple D.P)
    (e : (t.translate a a_vadd h₂).translate a a_vadd h₁ = t.translate a a_vadd (h₁ + h₂)) :
    (iso h₂ t).hom ≫ (iso h₁ _).hom ≫ eqToHom (congrArg D.X.obj e) = (iso (h₁ + h₂) t).hom
  /-- The isomorphisms commute with the product maps. -/
  iso_prod (h : H) {t t₁ t₂ : Triple D.P} (hp : t.IsProd t₁ t₂) :
    D.X.prod hp ≫ (iso h t).hom =
      ((iso h t₁).hom ⊗ₘ (iso h t₂).hom) ≫ D.X.prod (hp.translate a a_vadd h)
  /-- The isomorphisms commute with the face maps. -/
  iso_face (h : H) {t t' : Triple D.P} {k : ℕ} (hf : t.IsFace k t') :
    D.X.face hf ≫ (iso h t).hom = (iso h t').hom ≫ D.X.face (hf.translate a a_vadd h)
  /-- The isomorphisms carry the stratification to the stratification: the stratum of the image
  of `x` is the translate of the stratum of `x`. -/
  stratum_iso (h : H) (t : Triple D.P) (x : D.X.obj t) :
    (D.stratum _ ((iso h t).hom x)).val = (D.stratum t x).val.translate a a_vadd h

namespace EquivariantStructure

variable {D : FlowCategoryDiagram.{w, v, u} Z} {H : Type*} [AddGroup H]
  [∀ z, AddAction H (D.P.P z)] [∀ z, IsCancelVAdd H (D.P.P z)] (E : D.EquivariantStructure H)

/-- The translate of a triple by an element of the group. -/
abbrev translate (h : H) (t : Triple D.P) : Triple D.P :=
  t.translate E.a E.a_vadd h

/-- The isomorphism of flow spaces for `0` is the identity, up to the equality `0 +ᵥ t = t`. -/
lemma iso_zero_hom (t : Triple D.P) :
    (E.iso 0 t).hom = eqToHom (congrArg D.X.obj (Triple.translate_zero ..).symm) := by
  rw [← cancel_mono (eqToHom (congrArg D.X.obj (Triple.translate_zero _ E.a_vadd t))),
    E.iso_zero t, eqToHom_trans, eqToHom_refl]
  exact Triple.translate_zero ..

end EquivariantStructure

/-! ### The empty diagram -/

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

/-- A monoid acts on the generators of the empty diagram, of which there are none. -/
instance (H : Type*) [AddMonoid H] (z : Z.obj (op ⦋0⦌ₛ)) :
    AddAction H ((empty.{w, v, u} Z).P.P z) where
  vadd _ p := p
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- The action of a monoid on the (empty) generators of the empty diagram is free. -/
instance (H : Type*) [AddMonoid H] (z : Z.obj (op ⦋0⦌ₛ)) :
    IsCancelVAdd H ((empty.{w, v, u} Z).P.P z) where
  left_cancel' _ p := p.elim
  right_cancel' _ _ p := p.elim

/-- An equivariant structure on the empty flow category diagram, for any group, with `gr` and
`a` zero. -/
noncomputable def equivariantStructureEmpty (Z : SemiSSet.{u}) (H : Type*) [AddGroup H] :
    (empty.{w, v, u} Z).EquivariantStructure H where
  gr := 0
  a := 0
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

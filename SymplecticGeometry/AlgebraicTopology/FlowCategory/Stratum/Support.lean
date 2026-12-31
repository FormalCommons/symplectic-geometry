/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order

/-!
# The strata of a flow module and its support

For a flow module `W` and a predicate `empty` on the objects of its category, the strata of `W`
at a triple `t` [Pardon2016, §7.1] are the strata of `t` all of whose factors lie in the support
`W.support empty`. This file shows that they form an upper set of the strata of `t`, closed
under the products and faces of strata, and describes the support through them: a triple is in
the support exactly when one of its strata has factors whose objects are all not `empty`.

## Main definitions and results

* `FlowModule.strata W empty t`: the strata of `t` whose factors lie in the support of `W`, with
  `FlowModule.mem_strata_iff`; whether a stratum is one depends only on its factors
  (`FlowModule.mem_strata_iff_of_factors_eq`).
* `FlowModule.isUpperSet_strata`: a stratum above a stratum of `W` is a stratum of `W`, since a
  merge applies a product map and an added vertex a face map to factors in the support
  (`Stratum.Step.mem_strata`); hence `FlowModule.top_mem_strata_iff` and
  `FlowModule.nonempty_strata_iff`: `W` has a stratum at `t` exactly when `t` is in the support,
  and `FlowModule.strata_eq_empty_iff`: it has none exactly when `t` is not.
* `FlowModule.prod_mem_strata`, `FlowModule.face_mem_strata`: the product of strata of `W` along
  a product of triples, and the face of a stratum of `W`, are strata of `W`;
  `FlowModule.prod_mem_strata_iff`, `FlowModule.face_mem_strata_iff`: such a product is a stratum
  of `W` exactly when both factors are, and such a face exactly when the stratum it comes from
  is.
* `FlowModule.strata_subset_of_support_subset`: a flow module with a smaller support has fewer
  strata.
* `FlowModule.mem_support_iff_exists_stratum`: a triple is in the support of `W` exactly when
  one of its strata has no factor whose object is `empty`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop)

/-- The strata of a flow module `W` at a triple `t`, for a predicate `empty` on the objects of
`C`: the strata of `t` all of whose factors lie in the support `W.support empty`. -/
def strata (t : Triple P) : Set (Stratum t) :=
  {s | ∀ t' ∈ s.factors, t' ∈ W.support empty}

variable {W empty} {t : Triple P}

/-- A stratum is a stratum of `W` when all of its factors lie in the support of `W`. -/
lemma mem_strata_iff {s : Stratum t} :
    s ∈ W.strata empty t ↔ ∀ t' ∈ s.factors, t' ∈ W.support empty := Iff.rfl

/-- Each factor of a stratum of `W` is in the support of `W`. -/
lemma mem_support_of_mem_factors {s : Stratum t} (hs : s ∈ W.strata empty t) {u : Triple P}
    (hu : u ∈ s.factors) : u ∈ W.support empty :=
  mem_strata_iff.1 hs u hu

/-- The single factor of a stratum of `W` is in the support of `W`. -/
lemma mem_support_of_factors_eq_singleton {s : Stratum t} (hs : s ∈ W.strata empty t)
    {u : Triple P} (e : s.factors = [u]) : u ∈ W.support empty :=
  mem_support_of_mem_factors hs (by simp [e])

/-- Two strata, possibly of different triples, with the same factors are both strata of `W` or
both not. -/
lemma mem_strata_iff_of_factors_eq {t' : Triple P} {s : Stratum t} {s' : Stratum t'}
    (e : s.factors = s'.factors) : s ∈ W.strata empty t ↔ s' ∈ W.strata empty t' := by
  rw [mem_strata_iff, mem_strata_iff, e]

/-- One step of the order on strata, a merge or an added vertex, keeps the strata of `W`: the
new factor is the target of a product map or of a face map from factors in the support. -/
lemma _root_.SymplecticGeometry.Stratum.Step.mem_strata {s s' : Stratum t} (h : s.Step s')
    (hs : s ∈ W.strata empty t) : s' ∈ W.strata empty t := by
  have hf (c) : s.factor c ∈ W.support empty := hs _ (s.mem_factors.2 ⟨c, rfl⟩)
  cases h with
  | merge i h₀ h₁ =>
    intro t' ht'
    rw [Stratum.factors_merge, List.mem_append, List.mem_cons] at ht'
    rcases ht' with ht' | rfl | ht'
    · exact hs _ (List.mem_of_mem_take ht')
    · exact W.prod_mem_support empty (s.isProd_factor_merge i h₀ h₁) (hf _) (hf _)
    · exact hs _ (List.mem_of_mem_drop ht')
  | addVertex hv =>
    intro t' ht'
    rw [Stratum.factors_addVertex, List.mem_append, List.mem_cons] at ht'
    rcases ht' with ht' | rfl | ht'
    · exact hs _ (List.mem_of_mem_take ht')
    · exact W.face_mem_support empty (s.isFace_factor_addVertex hv) (hf _)
    · exact hs _ (List.mem_of_mem_drop ht')

/-- The strata of a flow module form an upper set of the strata of `t`. -/
theorem isUpperSet_strata : IsUpperSet (W.strata empty t) := by
  intro s s' h hs
  rw [Stratum.le_def] at h
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.mem_strata ih

/-- The top stratum of `t` is a stratum of `W` exactly when `t` is in the support. -/
@[simp]
theorem top_mem_strata_iff : Stratum.top t ∈ W.strata empty t ↔ t ∈ W.support empty := by
  simp [mem_strata_iff, Stratum.factors_top]

/-- A flow module has a stratum at `t` exactly when `t` is in its support. -/
theorem nonempty_strata_iff : (W.strata empty t).Nonempty ↔ t ∈ W.support empty :=
  ⟨fun ⟨s, hs⟩ ↦ top_mem_strata_iff.1 (isUpperSet_strata (Stratum.le_top s) hs),
    fun h ↦ ⟨_, top_mem_strata_iff.2 h⟩⟩

/-- A flow module has no stratum at `t` exactly when `t` is not in its support. -/
theorem strata_eq_empty_iff : W.strata empty t = ∅ ↔ t ∉ W.support empty := by
  rw [← nonempty_strata_iff, Set.not_nonempty_iff_eq_empty]

variable {W' : FlowModule P C} in
/-- A flow module whose support lies in the support of another has fewer strata. -/
theorem strata_subset_of_support_subset (h : W.support empty ⊆ W'.support empty) :
    W.strata empty t ⊆ W'.strata empty t :=
  fun _ hs t' ht' ↦ h (hs t' ht')

variable {t₁ t₂ t' : Triple P} {k : ℕ}

/-- The product of strata of `W` along a product of triples is a stratum of `W`. -/
theorem prod_mem_strata (h : t.IsProd t₁ t₂) {s₁ : Stratum t₁} {s₂ : Stratum t₂}
    (hs₁ : s₁ ∈ W.strata empty t₁) (hs₂ : s₂ ∈ W.strata empty t₂) :
    Stratum.prod h s₁ s₂ ∈ W.strata empty t := by
  intro u hu
  rw [Stratum.factors_prod, List.mem_append] at hu
  exact hu.elim (hs₁ u) (hs₂ u)

/-- The product of two strata along a product of triples is a stratum of `W` exactly when both
of them are: its factors are those of the first followed by those of the second. -/
@[simp]
theorem prod_mem_strata_iff (h : t.IsProd t₁ t₂) {s₁ : Stratum t₁} {s₂ : Stratum t₂} :
    Stratum.prod h s₁ s₂ ∈ W.strata empty t ↔
      s₁ ∈ W.strata empty t₁ ∧ s₂ ∈ W.strata empty t₂ := by
  simp only [mem_strata_iff, Stratum.factors_prod, List.mem_append, or_imp, forall_and]

/-- The face of a stratum of `W` along a face of triples is a stratum of `W`. -/
theorem face_mem_strata (h : t.IsFace k t') {s : Stratum t'} (hs : s ∈ W.strata empty t') :
    s.face h ∈ W.strata empty t := by
  rwa [mem_strata_iff, Stratum.factors_face]

/-- The face of a stratum along a face of triples is a stratum of `W` exactly when the stratum is
one: the two have the same factors. -/
@[simp]
theorem face_mem_strata_iff (h : t.IsFace k t') {s : Stratum t'} :
    s.face h ∈ W.strata empty t ↔ s ∈ W.strata empty t' := by
  rw [mem_strata_iff, mem_strata_iff, Stratum.factors_face]

/-- A triple is in the support of a flow module exactly when it has a stratum none of whose
factors has an `empty` object [Pardon2016, §7.1]. -/
theorem mem_support_iff_exists_stratum :
    t ∈ W.support empty ↔ ∃ s : Stratum t, ∀ t' ∈ s.factors, ¬ empty (W.obj t') := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ nonempty_strata_iff.1
    ⟨s, fun t' ht' ↦ W.subset_support empty (hs t' ht')⟩⟩
  rw [W.mem_support_iff empty] at h
  induction h with
  | of_not_empty h => exact ⟨Stratum.top _, by simpa [Stratum.factors_top]⟩
  | prod h _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    refine ⟨Stratum.prod h s₁ s₂, fun u hu ↦ ?_⟩
    rw [Stratum.factors_prod, List.mem_append] at hu
    exact hu.elim (hs₁ u) (hs₂ u)
  | face h _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s.face h, by rwa [Stratum.factors_face]⟩

end FlowModule

end SymplecticGeometry

end

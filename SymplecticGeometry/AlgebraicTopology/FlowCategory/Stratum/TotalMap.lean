/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Confluence

/-!
# The total map of a flow module along a stratum

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`, every chain of
merges and added vertices from `s` to the top stratum of `t` gives a map from `W.totalObj s`, the
product of the objects of the factors of `s`, to `W.totalObj (Stratum.top t)`, which is `W.obj t`
up to `FlowModule.totalObjTopIso`. Such a chain composes `m - 1` product maps and `n - ℓ` face
maps of `W`, in some order, where `s` has `m` factors and keeps `ℓ + 1` of the `n + 1` vertices
of `t.σ`. This file shows that the map does not depend on the chain:
this is the full coherence of a flow module, which [Pardon2016, Definition 7.1.4] states as a
consequence of the basic commutation identities `FlowModule.prod_assoc`,
`FlowModule.face_face`, `FlowModule.prod_face_left` and `FlowModule.prod_face_right`.

## Main definitions and results

* `FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t`: the map along a chosen chain from `s` to
  the top stratum, followed by `FlowModule.totalObjTopIso`.
* `FlowModule.totalMap_eq`: the map along every chain from `s` to the top stratum, followed by
  `FlowModule.totalObjTopIso`, is `totalMap W s`.
* `FlowModule.chainMap_comp_totalMap`: the map along a chain from `s` to `s'`, followed by
  `totalMap W s'`, is `totalMap W s`.
* `FlowModule.mergeMap_comp_totalMap`, `FlowModule.addVertexMap_comp_totalMap`: the same for
  the chains of one step, so that `simp` uses it after `FlowModule.chainMap_merge` and
  `FlowModule.chainMap_addVertex` have unfolded a chain.
* `FlowModule.totalMap_top`: on the top stratum, `totalMap` is `FlowModule.totalObjTopIso`.

## Implementation notes

The independence of the chain is proved by strong induction on `Stratum.codim`, from the local
confluence `FlowModule.exists_chainMap_comp_eq`, as in the proof of Newman's lemma
[Newman1942]: the top stratum is the only stratum that no step leaves, and every stratum has a
chain to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"*, Ann. of Math.
  43 (1942), 223–243][Newman1942]
-/

public section

open CategoryTheory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

open Stratum

variable {t : Triple P}

/-- A chain between two different strata starts with one step: it is a chain that lowers the
codimension by one followed by a chain to its end. -/
private lemma exists_chainMap_eq_comp_of_ne {s s' : Stratum t} (c : Chain s s') (h : s ≠ s') :
    ∃ (s₁ : Stratum t) (c₁ : Chain s s₁) (c' : Chain s₁ s'),
      s₁.codim + 1 = s.codim ∧ W.chainMap c = W.chainMap c₁ ≫ W.chainMap c' := by
  cases c with
  | nil => exact absurd rfl h
  | merge i h₀ h₁ c => exact ⟨_, .merge i h₀ h₁ (.nil _), c, s.codim_merge i h₀ h₁, by simp⟩
  | addVertex hv c => exact ⟨_, .addVertex hv (.nil _), c, s.codim_addVertex hv, by simp⟩

/-- Any two chains from a stratum to the top stratum have the same map. -/
private lemma chainMap_eq_chainMap_of_top {s : Stratum t} (c d : Chain s (top t)) :
    W.chainMap c = W.chainMap d := by
  induction hn : s.codim using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases eq_or_ne s (top t) with rfl | hs
  · simp
  obtain ⟨s₁, c₁, c', hc₁, hc⟩ := W.exists_chainMap_eq_comp_of_ne c hs
  obtain ⟨s₂, d₁, d', hd₁, hd⟩ := W.exists_chainMap_eq_comp_of_ne d hs
  obtain ⟨s₃, e₁, e₂, H⟩ := W.exists_chainMap_comp_eq c₁ d₁ hc₁ hd₁
  obtain ⟨f⟩ := nonempty_chain_iff_le.2 s₃.le_top
  rw [hc, hd, ih _ (by omega) c' (e₁.append f) rfl, ih _ (by omega) d' (e₂.append f) rfl,
    chainMap_append, chainMap_append, reassoc_of% H]

/-- The total map of a flow module `W` along a stratum `s` of `t`: the map of `W` along a chain
of merges and added vertices from `s` to the top stratum, followed by the identification
`FlowModule.totalObjTopIso` of the object along the top stratum with `W.obj t`. It does not depend
on the chain (`FlowModule.totalMap_eq`). -/
noncomputable def totalMap (s : Stratum t) : W.totalObj s ⟶ W.obj t :=
  W.chainMap (Classical.choice (nonempty_chain_iff_le.2 s.le_top)) ≫ (W.totalObjTopIso t).hom

/-- The full coherence of a flow module: for every chain `c` from a stratum `s` to the top
stratum, the map of `W` along `c`, followed by `FlowModule.totalObjTopIso`, is the total map
along `s`. Such a chain composes, in some order, the `m - 1` product maps that merge the `m`
factors of `s` into one and the `n - ℓ` face maps that add the vertices of `t` that `s` lacks;
so all these composites agree [Pardon2016, Definition 7.1.4]. -/
@[reassoc (attr := simp)]
theorem totalMap_eq {s : Stratum t} (c : Chain s (top t)) :
    W.chainMap c ≫ (W.totalObjTopIso t).hom = W.totalMap s := by
  rw [totalMap, W.chainMap_eq_chainMap_of_top c]

/-- The map of `W` along a chain from `s` to `s'`, followed by the total map along `s'`, is the
total map along `s`. -/
@[reassoc (attr := simp)]
theorem chainMap_comp_totalMap {s s' : Stratum t} (c : Chain s s') :
    W.chainMap c ≫ W.totalMap s' = W.totalMap s := by
  obtain ⟨f⟩ := nonempty_chain_iff_le.2 s'.le_top
  rw [← W.totalMap_eq f, ← W.totalMap_eq (c.append f), chainMap_append, Category.assoc]

/-- The product map of `W` that merges the factors `i - 1` and `i` of `s`, followed by the
total map along the merged stratum, is the total map along `s`. -/
@[reassoc (attr := simp)]
theorem mergeMap_comp_totalMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap s i h₀ h₁ ≫ W.totalMap (s.merge i h₀ h₁) = W.totalMap s := by
  simpa only [chainMap_merge, chainMap_nil, Category.comp_id] using
    W.chainMap_comp_totalMap (.merge i h₀ h₁ (.nil _))

/-- The face map of `W` that adds the vertex `v` to `s`, followed by the total map along the
enlarged stratum, is the total map along `s`. -/
@[reassoc (attr := simp)]
theorem addVertexMap_comp_totalMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.addVertexMap s hv ≫ W.totalMap (s.addVertex hv) = W.totalMap s := by
  simpa only [chainMap_addVertex, chainMap_nil, Category.comp_id] using
    W.chainMap_comp_totalMap (.addVertex hv (.nil _))

/-- On the top stratum, the total map is the identification `FlowModule.totalObjTopIso` of the
object along the top stratum with `W.obj t`. -/
@[simp]
theorem totalMap_top : W.totalMap (top t) = (W.totalObjTopIso t).hom := by
  rw [← W.totalMap_eq (.nil _), chainMap_nil, Category.id_comp]

end FlowModule

end SymplecticGeometry

end

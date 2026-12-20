/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order

/-!
# Strata along a map of semisimplicial sets

For a map `f : Y ⟶ Z` of semisimplicial sets and a triple `t` over the pulled-back generators
`P.pullback f`, the triple `t.map f` over `P` has the same dimension, and its generators over a
vertex are those of `t` there. So a stratum of `t` [Pardon2016, §7.1] and a stratum of
`t.map f` are given by the same data: the vertices `j`, the cut points `a`, and generators `p`
that differ only by a transport along `SemiSSet.map_vertex`.

## Main definitions and results

* `Stratum.map f s`: the stratum of `t.map f` with the same vertices and cut points as the
  stratum `s` of `t`, and the same generators.
* `Stratum.mapEquiv f`: the bijection `Stratum t ≃ Stratum (t.map f)`, with inverse
  `Stratum.comap f`.
* `Stratum.vertices_map`, `Stratum.cuts_map`: the vertices of `s.map f` are those of `s`, and its
  cut pairs are those of `s` with their generators transported, a vertex of `t.σ` read as one of
  `(t.map f).σ` through `Triple.mapVertexOrderIso`, so that both sides are well typed without
  unfolding `(t.map f).n` to `t.n`; `Stratum.j_map`, `Stratum.a_map`, `Stratum.p_map` say the
  same of each vertex, cut point and generator of `s.map f` at any index, which they read as an
  index of `s` through `Fin.cast` along `Stratum.ℓ_map` or `Stratum.m_map`, and
  `Stratum.j_comap`, `Stratum.a_comap`, `Stratum.p_comap` say the same of `s.comap f`.
* `Stratum.mapOrderIso f`: `Stratum.map f` as an order isomorphism, by `Stratum.le_iff`.
* `Stratum.factor_map`, `Stratum.factors_map`: the factors of `s.map f` are the images under
  `Triple.map f` of those of `s`; `Stratum.codim_map` and `Stratum.map_top`.
* `Stratum.map_merge`, `Stratum.map_addVertex`: `Stratum.map f` commutes with merging two
  adjacent factors and with adding a vertex; `Stratum.indexAbove_map`,
  `Stratum.addVertexIndex_map`: for an added vertex, the index of the first kept vertex above it
  and that of the factor that receives it are unchanged, read through `Fin.cast`.
* `Stratum.Chain.map f`: the image of a chain of strata of `t` under `Stratum.map f`, a chain of
  strata of `t.map f` with the same steps; `Stratum.Chain.map_append`: it takes a concatenation
  of chains to the concatenation of their images.
* `Stratum.map_face`, `Stratum.map_prod`: `Stratum.map f` commutes with the strata given by a
  face map and by a product map, taken along `Triple.IsFace.map` and `Triple.IsProd.map`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Opposite Simplicial

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} (f : Y ⟶ Z)

namespace Stratum

variable {t : Triple (P.pullback f)}

/-- The stratum of `t.map f` with the same vertices, cut points and generators as a stratum `s`
of `t`, the generators transported along `SemiSSet.map_vertex`. -/
@[expose] def map (s : Stratum t) : Stratum (t.map f) where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := P.cast (map_vertex f t.σ _) (s.p i)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans (Triple.p_map_heq f t).symm)
  p_last := (Generators.cast_heq _ _).trans (s.p_last.trans (Triple.q_map_heq f t).symm)
  lt i h := (Generators.a_cast (P := P) _ _).trans_lt
    ((s.lt i h).trans_eq (Generators.a_cast (P := P) _ _).symm)

/-- The stratum of `t` with the same vertices, cut points and generators as a stratum `s` of
`t.map f`: the inverse of `Stratum.map f`. -/
@[expose] def comap (s : Stratum (t.map f)) : Stratum t where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := P.cast (map_vertex f t.σ _).symm (s.p i)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans (Triple.p_map_heq f t))
  p_last := (Generators.cast_heq _ _).trans (s.p_last.trans (Triple.q_map_heq f t))
  lt i h := (Generators.a_cast (P := P) _ _).trans_lt
    ((s.lt i h).trans_eq (Generators.a_cast (P := P) _ _).symm)

variable {f} (s : Stratum t)

@[simp]
lemma ℓ_map : (s.map f).ℓ = s.ℓ := (rfl)

/-- The `k`-th vertex of `s.map f` is the vertex of `s` at the same index, read through
`Fin.cast` along `ℓ_map`, and read as a vertex of `(t.map f).σ` through
`Triple.mapVertexOrderIso`. -/
@[simp]
lemma j_map (k : Fin ((s.map f).ℓ + 1)) :
    (s.map f).j k = Triple.mapVertexOrderIso f t (s.j (Fin.cast (congrArg (· + 1) (ℓ_map s)) k)) :=
  -- `Stratum.map` keeps `j`, and `Fin.cast` and `Triple.mapVertexOrderIso` keep the value
  (rfl)

@[simp]
lemma m_map : (s.map f).m = s.m := (rfl)

/-- The `i`-th cut point of `s.map f` is the cut point of `s` at the same index, read through
`Fin.cast` along `m_map`, and read as an index of `s.map f` through `Fin.cast` along `ℓ_map`. -/
@[simp]
lemma a_map (i : Fin ((s.map f).m + 1)) :
    (s.map f).a i = Fin.cast (congrArg (· + 1) (ℓ_map s).symm)
      (s.a (Fin.cast (congrArg (· + 1) (m_map s)) i)) :=
  -- `Stratum.map` keeps `a`, and `Fin.cast` keeps the value
  (rfl)

/-- The generator of `s.map f` at the `i`-th cut point is that of `s` at the same index, read
through `Fin.cast` along `m_map`, as a heterogeneous equality. -/
lemma p_map_heq (i : Fin ((s.map f).m + 1)) :
    (s.map f).p i ≍ s.p (Fin.cast (congrArg (· + 1) (m_map s)) i) :=
  -- `Stratum.map` transports the generators of `s`, and `Fin.cast` keeps the value
  Generators.cast_heq _ _

/-- The generator of `s.map f` at the `i`-th cut point is that of `s` at the same index, read
through `Fin.cast` along `m_map`, transported along `Triple.vertex_map`. -/
lemma p_map (i : Fin ((s.map f).m + 1)) :
    (s.map f).p i = P.cast (by rw [a_map, j_map, Fin.cast_cast, Fin.cast_eq_self,
      Triple.vertex_map]) (s.p (Fin.cast (congrArg (· + 1) (m_map s)) i)) :=
  eq_of_heq ((s.p_map_heq i).trans (Generators.cast_heq (P := P) _ _).symm)

/-- The generator of `s.map f` at the `i`-th cut point has the action of that of `s` at the same
index, read through `Fin.cast` along `m_map`. -/
@[simp]
lemma a_p_map (i : Fin ((s.map f).m + 1)) :
    P.a ((s.map f).p i) =
      P.a (z := f.app _ (vertex t.σ (s.j (s.a (Fin.cast (congrArg (· + 1) (m_map s)) i)))))
        (s.p (Fin.cast (congrArg (· + 1) (m_map s)) i)) :=
  Generators.a_cast (map_vertex f t.σ _) _

/-- The generator of `s.map f` at the `i`-th cut point has the grading of that of `s` at the same
index, read through `Fin.cast` along `m_map`. -/
@[simp]
lemma gr_p_map (i : Fin ((s.map f).m + 1)) :
    P.gr ((s.map f).p i) =
      P.gr (z := f.app _ (vertex t.σ (s.j (s.a (Fin.cast (congrArg (· + 1) (m_map s)) i)))))
        (s.p (Fin.cast (congrArg (· + 1) (m_map s)) i)) :=
  Generators.gr_cast (map_vertex f t.σ _) _

@[simp]
lemma ℓ_comap (s : Stratum (t.map f)) : (s.comap f).ℓ = s.ℓ := (rfl)

/-- The `k`-th vertex of `s.comap f` is the vertex of `s` at the same index, read through
`Fin.cast` along `ℓ_comap`, and read as a vertex of `t.σ` through the inverse of
`Triple.mapVertexOrderIso`. -/
@[simp]
lemma j_comap (s : Stratum (t.map f)) (k : Fin ((s.comap f).ℓ + 1)) :
    (s.comap f).j k =
      (Triple.mapVertexOrderIso f t).symm (s.j (Fin.cast (congrArg (· + 1) (ℓ_comap s)) k)) :=
  -- `Stratum.comap` keeps `j`, and `Fin.cast` and `Triple.mapVertexOrderIso` keep the value
  (rfl)

@[simp]
lemma m_comap (s : Stratum (t.map f)) : (s.comap f).m = s.m := (rfl)

/-- The `i`-th cut point of `s.comap f` is the cut point of `s` at the same index, read
through `Fin.cast` along `m_comap`, and read as an index of `s.comap f` through `Fin.cast`
along `ℓ_comap`. -/
@[simp]
lemma a_comap (s : Stratum (t.map f)) (i : Fin ((s.comap f).m + 1)) :
    (s.comap f).a i = Fin.cast (congrArg (· + 1) (ℓ_comap s).symm)
      (s.a (Fin.cast (congrArg (· + 1) (m_comap s)) i)) :=
  -- `Stratum.comap` keeps `a`, and `Fin.cast` keeps the value
  (rfl)

/-- The generator of `s.comap f` at the `i`-th cut point is that of `s` at the same index,
read through `Fin.cast` along `m_comap`, as a heterogeneous equality. -/
lemma p_comap_heq (s : Stratum (t.map f)) (i : Fin ((s.comap f).m + 1)) :
    (s.comap f).p i ≍ s.p (Fin.cast (congrArg (· + 1) (m_comap s)) i) :=
  -- `Stratum.comap` transports the generators of `s`, and `Fin.cast` keeps the value
  Generators.cast_heq _ _

/-- The generator of `s.comap f` at the `i`-th cut point is that of `s` at the same index,
read through `Fin.cast` along `m_comap`, transported back along `Triple.vertex_map`. -/
lemma p_comap (s : Stratum (t.map f)) (i : Fin ((s.comap f).m + 1)) :
    (s.comap f).p i = P.cast (by rw [a_comap, j_comap, Fin.cast_cast, Fin.cast_eq_self,
      ← Triple.vertex_map, OrderIso.apply_symm_apply])
      (s.p (Fin.cast (congrArg (· + 1) (m_comap s)) i)) :=
  eq_of_heq ((s.p_comap_heq i).trans (Generators.cast_heq (P := P) _ _).symm)

@[simp]
lemma comap_map : (s.map f).comap f = s := by
  ext <;> try rfl
  exact heq_of_eq (funext fun i ↦ (Generators.cast_cast _ _ _).trans (Generators.cast_rfl _))

@[simp]
lemma map_comap (s : Stratum (t.map f)) : (s.comap f).map f = s := by
  ext <;> try rfl
  exact heq_of_eq (funext fun i ↦ (Generators.cast_cast _ _ _).trans (Generators.cast_rfl _))

variable (f t) in
/-- The strata of `t` and those of `t.map f` correspond under `Stratum.map f`. -/
@[expose, simps]
def mapEquiv : Stratum t ≃ Stratum (t.map f) where
  toFun := map f
  invFun := comap f
  left_inv := comap_map
  right_inv := map_comap

lemma map_injective : Function.Injective (map f : Stratum t → Stratum (t.map f)) :=
  (mapEquiv f t).injective

lemma map_surjective : Function.Surjective (map f : Stratum t → Stratum (t.map f)) :=
  (mapEquiv f t).surjective

/-! ### Vertices, cut pairs and the order -/

/-- The vertices of `s.map f` are those of `s`, read as vertices of `(t.map f).σ` through
`Triple.mapVertexOrderIso`. -/
lemma vertices_map : (s.map f).vertices = Triple.mapVertexOrderIso f t '' s.vertices := by
  rw [vertices_def, vertices_def, ← Set.range_comp,
    ← (finCongr (congrArg (· + 1) (ℓ_map s))).surjective.range_comp]
  refine congrArg Set.range (funext fun k ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, finCongr_apply, j_map]

/-- A vertex of `t.σ`, read as one of `(t.map f).σ`, is a vertex of `s.map f` exactly when it is
one of `s`. -/
lemma mapVertexOrderIso_mem_vertices_map_iff {v : Fin (t.n + 1)} :
    Triple.mapVertexOrderIso f t v ∈ (s.map f).vertices ↔ v ∈ s.vertices := by
  rw [vertices_map]
  exact (Triple.mapVertexOrderIso f t).injective.mem_set_image

/-- The cut pair of `s.map f` at a cut point of `s` is that of `s`, its vertex read as one of
`(t.map f).σ` and its generator transported along `Triple.vertex_map`. -/
lemma cut_map (i : Fin (s.m + 1)) :
    (s.map f).cut (Fin.cast (congrArg (· + 1) (m_map s).symm) i) =
      Sigma.map (β₂ := fun v ↦ P.P (vertex (t.map f).σ v))
        (Triple.mapVertexOrderIso f t)
        (fun v ↦ P.cast (Triple.vertex_map f t v).symm) (s.cut i) :=
  -- both sides are `⟨s.j (s.a i), P.cast _ (s.p i)⟩` by the definition of `Stratum.map`, up to
  -- casts that change no value
  ((s.map f).cut_def _).trans (congrArg (Sigma.map (β₂ := fun v ↦ P.P (vertex (t.map f).σ v))
    (Triple.mapVertexOrderIso f t)
    fun v ↦ P.cast (Triple.vertex_map f t v).symm) (s.cut_def i)).symm

/-- The cut pairs of `s.map f` are those of `s`, their vertices read as vertices of
`(t.map f).σ` and their generators transported along `Triple.vertex_map`. -/
lemma cuts_map :
    (s.map f).cuts = Sigma.map (β₂ := fun v ↦ P.P (vertex (t.map f).σ v))
      (Triple.mapVertexOrderIso f t)
      (fun v ↦ P.cast (Triple.vertex_map f t v).symm) '' s.cuts := by
  rw [cuts_def, cuts_def, ← (finCongr (congrArg (· + 1) (m_map s).symm)).surjective.range_comp]
  exact (congrArg Set.range (funext s.cut_map)).trans (Set.range_comp
    (Sigma.map (β₂ := fun v ↦ P.P (vertex (t.map f).σ v))
      (Triple.mapVertexOrderIso f t)
      (fun v ↦ P.cast (Triple.vertex_map f t v).symm)) s.cut)

@[simp]
lemma map_le_map_iff {s s' : Stratum t} : s.map f ≤ s'.map f ↔ s ≤ s' := by
  rw [le_iff, le_iff, vertices_map, vertices_map, cuts_map, cuts_map,
    Set.image_subset_image_iff (Triple.mapVertexOrderIso f t).injective]
  exact and_congr_right' (Set.image_subset_image_iff
    (Generators.sigma_map_cast_injective (Triple.mapVertexOrderIso f t).injective _))

variable (f t) in
/-- `Stratum.map f` as an order isomorphism between the strata of `t` and those of `t.map f`. -/
@[expose]
def mapOrderIso : Stratum t ≃o Stratum (t.map f) where
  toEquiv := mapEquiv f t
  map_rel_iff' := map_le_map_iff

@[simp]
lemma mapOrderIso_apply : mapOrderIso f t s = s.map f := (rfl)

@[simp]
lemma mapOrderIso_symm_apply (s : Stratum (t.map f)) : (mapOrderIso f t).symm s = s.comap f :=
  (rfl)

lemma map_monotone : Monotone (map f : Stratum t → Stratum (t.map f)) :=
  (mapOrderIso f t).monotone

lemma map_strictMono : StrictMono (map f : Stratum t → Stratum (t.map f)) :=
  (mapOrderIso f t).strictMono

/-! ### Factors, codimension and the top stratum -/

/-- The `i`-th factor of `s.map f` is the image under `Triple.map f` of that of `s`. -/
lemma factor_map (i : Fin s.m) : (s.map f).factor i = (s.factor i).map f :=
  (s.map f).factor_eq_of_σ_heq_face i rfl rfl (s.factorEmb i)
    (heq_of_eq ((congrArg (f.app _) (s.σ_factor i)).trans (map_face f t.σ (s.factorEmb i))))
    (fun _ _ ↦ ((s.map f).factorEmb_apply i _).trans (s.factorEmb_apply i _).symm)
    ((s.p_map_heq _).trans ((s.p_factor_heq i).symm.trans (Triple.p_map_heq f _).symm))
    ((s.p_map_heq _).trans ((s.q_factor_heq i).symm.trans (Triple.q_map_heq f _).symm))

/-- The factors of `s.map f` are the images under `Triple.map f` of those of `s`. -/
@[simp]
lemma factors_map : (s.map f).factors = s.factors.map (Triple.map f) := by
  rw [factors_def, factors_def, List.map_ofFn]
  exact List.ofFn_inj.2 (funext s.factor_map)

/-- A stratum and its image under `Stratum.map f` have the same codimension. -/
@[simp]
lemma codim_map : (s.map f).codim = s.codim := by
  rw [codim_def, codim_def, m_map, ℓ_map, Triple.n_map]

variable (f t) in
/-- `Stratum.map f` takes the top stratum of `t` to that of `t.map f`. -/
@[simp]
lemma map_top : (top t).map f = top (t.map f) :=
  eq_top_of_m_eq_one_of_ℓ_eq _ (m_top (t := t)) (ℓ_top (t := t))

@[simp]
lemma comap_top : (top (t.map f)).comap f = top t := by
  rw [← map_top f t, comap_map]

/-! ### Merges, added vertices and chains -/

/-- `Stratum.map f` commutes with merging two adjacent factors. -/
lemma map_merge (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    (s.merge i h₀ h₁).map f = (s.map f).merge i h₀ h₁ := (rfl)

/-- `Stratum.map f` commutes with adding a vertex `v`, read as a vertex of `(t.map f).σ` through
`Triple.mapVertexOrderIso`. -/
lemma map_addVertex {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    (s.addVertex hv).map f =
      (s.map f).addVertex (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv) :=
  ext_of_vertices_cuts
    (by rw [vertices_map, vertices_addVertex, vertices_addVertex, vertices_map,
      Set.image_insert_eq])
    (by rw [cuts_map, cuts_addVertex, cuts_addVertex, cuts_map])

/-- For a vertex `v` that `s` does not keep, the index of the first kept vertex above `v` is the
same for `s.map f` as for `s`, read through `Fin.cast` along `ℓ_map`. -/
lemma indexAbove_map {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    (s.map f).indexAbove (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv) =
      Fin.cast (congrArg (· + 1) (ℓ_map s).symm) (s.indexAbove hv) := by
  refine ((s.map f).indexAbove_eq_iff _ _).2 fun k ↦ ?_
  obtain ⟨k, rfl⟩ := (finCongr (congrArg (· + 1) (ℓ_map s).symm)).surjective k
  rw [finCongr_apply, j_map, Fin.cast_cast, Fin.cast_eq_self, OrderIso.lt_iff_lt, Fin.cast_lt_cast]
  exact s.j_lt_iff_lt_indexAbove hv k

/-- The factor of `s.map f` that receives an added vertex `v` has the same index as the factor of
`s` that receives it, read through `Fin.cast` along `m_map`. -/
lemma addVertexIndex_map {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    (s.map f).addVertexIndex (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv) =
      Fin.cast (m_map s).symm (s.addVertexIndex hv) :=
  ((s.map f).addVertexIndex_eq_iff _ _).2 (by
    rw [indexAbove_map _ hv, a_map, a_map, Fin.cast_lt_cast, Fin.cast_le_cast, Fin.cast_castSucc,
      Fin.cast_succ_eq, Fin.cast_cast, Fin.cast_eq_self]
    exact ⟨s.a_addVertexIndex_lt_indexAbove hv, s.indexAbove_le_a_addVertexIndex hv⟩)

namespace Chain

variable (f) in
/-- The image of a chain of strata of `t` under `Stratum.map f`: the chain of strata of
`t.map f` with the same merges and added vertices. -/
def map : {s s' : Stratum t} → Chain s s' → Chain (s.map f) (s'.map f)
  | _, _, nil s => nil (s.map f)
  -- `(s.merge i h₀ h₁).map f` and `(s.map f).merge i h₀ h₁` agree by `rfl` (`map_merge`)
  | _, _, merge i h₀ h₁ c => .merge i h₀ h₁ c.map
  | s, s', addVertex hv c =>
    .addVertex (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv)
      (cast (congrArg (Chain · (s'.map f)) (s.map_addVertex hv)) c.map)

@[simp]
lemma map_nil (s : Stratum t) : (Chain.nil s).map f = .nil (s.map f) := (rfl)

@[simp]
lemma map_merge {s s' : Stratum t} (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)
    (c : Chain (s.merge i h₀ h₁) s') :
    (Chain.merge i h₀ h₁ c).map f = .merge i h₀ h₁ (c.map f) := (rfl)

@[simp]
lemma map_addVertex {s s' : Stratum t} {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
    (c : Chain (s.addVertex hv) s') :
    (Chain.addVertex hv c).map f = .addVertex (s.mapVertexOrderIso_mem_vertices_map_iff.not.2 hv)
      (cast (congrArg (Chain · (s'.map f)) (s.map_addVertex hv)) (c.map f)) :=
  (rfl)

/-- `Stratum.Chain.map f` takes the concatenation of two chains to the concatenation of their
images. -/
@[simp]
lemma map_append {s s' s'' : Stratum t} (c : Chain s s') (c' : Chain s' s'') :
    (c.append c').map f = (c.map f).append (c'.map f) := by
  induction c with
  | nil => rw [nil_append, map_nil, nil_append]
  | merge i h₀ h₁ c ih =>
    rw [merge_append, map_merge, map_merge, ih]
    -- not `rw`: the bound `h₁` is stated for `s.m`, which is `(s.map f).m` only by `m_map`
    exact (merge_append _ _ _ _ _).symm
  | addVertex hv c ih =>
    rw [addVertex_append, map_addVertex, map_addVertex]
    exact (congrArg (Chain.addVertex _) ((congrArg (cast _) (ih c')).trans
      (Chain.cast_append (Stratum.map_addVertex _ hv) _ _))).trans (addVertex_append _ _ _).symm

end Chain

/-! ### Face maps and product maps -/

/-- `Stratum.map f` commutes with the stratum given by a face map: the image of `s.face h` is the
stratum given by the image `h.map f` of the face map and the image of `s`. -/
lemma map_face {t' : Triple (P.pullback f)} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') :
    (s.face h).map f = (s.map f).face (h.map f) := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_map, vertices_face, Set.image_image, Triple.IsFace.emb_map f h]
  · rw [cuts_map, cuts_face, cuts_face, cuts_map]
    exact Set.image_comm (Generators.sigma_map_cast_sigma_map_pullback_cast f _ _ _ _
      fun i ↦ (Triple.IsFace.emb_map f h i).symm)

/-- `Stratum.map f` commutes with the stratum given by a product map: the image of
`Stratum.prod h s₁ s₂` is the stratum given by the image `h.map f` of the product map and the
images of `s₁` and `s₂`. -/
lemma map_prod {t₁ t₂ : Triple (P.pullback f)} (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁)
    (s₂ : Stratum t₂) : (prod h s₁ s₂).map f = prod (h.map f) (s₁.map f) (s₂.map f) := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_map, vertices_prod, Set.image_union, Set.image_image,
      Triple.IsProd.embLeft_map f h, Triple.IsProd.embRight_map f h]
  · rw [cuts_map, cuts_prod, cuts_prod, cuts_map, cuts_map]
    exact (Set.image_union _ _ _).trans (congrArg₂ (α := Set _) (β := Set _) (· ∪ ·)
      (Set.image_comm (Generators.sigma_map_cast_sigma_map_pullback_cast f _ _ _ _
        fun i ↦ (Triple.IsProd.embLeft_map f h i).symm))
      (Set.image_comm (Generators.sigma_map_cast_sigma_map_pullback_cast f _ _ _ _
        fun i ↦ (Triple.IsProd.embRight_map f h i).symm)))

end Stratum

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic

/-!
# The factors of a product of strata

For a product map with sources `t₁` and `t₂` into a triple `t` (`h : t.IsProd t₁ t₂`), the
stratum `Stratum.prod h s₁ s₂` of `t` glues strata `s₁` of `t₁` and `s₂` of `t₂` at the vertex
`t₁.n` [Pardon2016, §7.1]. This file shows that `s₁` and `s₂` can be read off from the product,
so that `Stratum.prod h` is injective.

## Main definitions and results

* `Triple.IsProd.cut`: the cut pair of a product map, the vertex `t₁.n` of `t.σ` with the
  generator at which `t₁` ends and `t₂` starts; it is the cut pair `s₁.m` of `Stratum.prod h s₁ s₂`
  (`Stratum.cut_prod_m`).
* `Stratum.preimage_embLeft_vertices_prod`, `Stratum.preimage_embRight_vertices_prod`: the
  vertices of `s₁` and `s₂` are the preimages of those of the product.
* `Stratum.preimage_map_embLeft_cuts_prod`, `Stratum.preimage_map_embRight_cuts_prod`: the cut
  pairs of `s₁` are the preimages of those cut pairs of the product that are at most the cut pair
  of `h` in the lexicographic order of vertex and action, and those of `s₂` the preimages of
  those that are at least it. Both `s₁` and `s₂` may have several cut pairs at the vertex `t₁.n`,
  so the bound is needed.
* `Stratum.prod_inj`, `Stratum.prod_injective2`: `Stratum.prod h` is injective in both arguments.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t₁ t₂ : Triple P}

namespace Triple.IsProd

variable (h : t.IsProd t₁ t₂)

/-- The cut pair of a product map into `t`: the vertex `t₁.n` of `t.σ`, where the two sources
meet, with the last generator `t₁.q` of the first source. -/
def cut : Σ v : Fin (t.n + 1), P.P (vertex t.σ v) :=
  Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⟨Fin.last t₁.n, t₁.q⟩

lemma cut_def :
    h.cut = Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⟨Fin.last t₁.n, t₁.q⟩ :=
  (rfl)

/-- The cut pair of a product map is also the first vertex of the second source, with its first
generator `t₂.p`, carried into `t.σ`. -/
lemma cut_eq_map_embRight :
    h.cut = Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) ⟨0, t₂.p⟩ := by
  rw [cut_def]
  refine Sigma.ext (Fin.ext (by simp)) ?_
  rw [Sigma.snd_map, Sigma.snd_map]
  exact (Generators.cast_heq _ _).trans (h.q_heq_p.trans (Generators.cast_heq _ _).symm)

/-- Carrying the pairs of a vertex and a generator of `t₁.σ` into `t.σ` is injective. -/
lemma map_embLeft_injective :
    Function.Injective (Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) :
      (Σ v, P.P (vertex t₁.σ v)) → Σ v, P.P (vertex t.σ v)) :=
  h.embLeft.injective.sigma_map (β₂ := fun v ↦ P.P (vertex t.σ v))
    fun v ↦ Generators.cast_injective (h.vertex_left v)

/-- Carrying the pairs of a vertex and a generator of `t₂.σ` into `t.σ` is injective. -/
lemma map_embRight_injective :
    Function.Injective (Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) :
      (Σ v, P.P (vertex t₂.σ v)) → Σ v, P.P (vertex t.σ v)) :=
  h.embRight.injective.sigma_map (β₂ := fun v ↦ P.P (vertex t.σ v))
    fun v ↦ Generators.cast_injective (h.vertex_right v)

end Triple.IsProd

namespace Stratum

variable (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

/-- The cut pair `s₁.m` of `prod h s₁ s₂`, where the factors of `s₁` end and those of `s₂`
start, is the cut pair of the product map. -/
lemma cut_prod_m : (prod h s₁ s₂).cut ⟨s₁.m, by simp only [m_prod]; omega⟩ = h.cut := by
  rw [cut_prod_of_le h s₁ s₂ le_rfl, Triple.IsProd.cut_def]
  exact congrArg _ s₁.cut_last

/-- A cut pair of `prod h s₁ s₂` is at most the cut pair of `h`, in the lexicographic order of
vertex and action, exactly when it comes from `s₁`. -/
private lemma toLex_cut_prod_le_iff (i : Fin ((prod h s₁ s₂).m + 1)) :
    toLex (((prod h s₁ s₂).cut i).1, P.a ((prod h s₁ s₂).cut i).2) ≤
      toLex (h.cut.1, P.a h.cut.2) ↔ (i : ℕ) ≤ s₁.m := by
  rw [← cut_prod_m h s₁ s₂]
  exact (prod h s₁ s₂).strictMono_toLex_cut.le_iff_le.trans Fin.le_def

/-- A cut pair of `prod h s₁ s₂` is at least the cut pair of `h`, in the lexicographic order of
vertex and action, exactly when it comes from `s₂`. -/
private lemma le_toLex_cut_prod_iff (i : Fin ((prod h s₁ s₂).m + 1)) :
    toLex (h.cut.1, P.a h.cut.2) ≤
      toLex (((prod h s₁ s₂).cut i).1, P.a ((prod h s₁ s₂).cut i).2) ↔ s₁.m ≤ (i : ℕ) := by
  rw [← cut_prod_m h s₁ s₂]
  exact (prod h s₁ s₂).strictMono_toLex_cut.le_iff_le.trans Fin.le_def

/-- The vertices of `s₁` are those of `prod h s₁ s₂` in the first source: the image of `s₂`
meets that of `t₁` only at the vertex `t₁.n`, which `s₁` keeps. -/
theorem preimage_embLeft_vertices_prod : h.embLeft ⁻¹' (prod h s₁ s₂).vertices = s₁.vertices := by
  rw [vertices_prod, Set.preimage_union, Set.preimage_image_eq _ h.embLeft.injective,
    Set.union_eq_left]
  rintro x ⟨y, -, hxy⟩
  obtain rfl : x = Fin.last _ := Fin.ext (by
    have e := congrArg Fin.val hxy; have := x.isLt; simp only [Triple.IsProd.val_embLeft,
      Triple.IsProd.val_embRight] at e; simp; omega)
  exact s₁.last_mem_vertices

/-- The vertices of `s₂` are those of `prod h s₁ s₂` in the second source: the image of `s₁`
meets that of `t₂` only at the vertex `t₁.n`, which `s₂` keeps. -/
theorem preimage_embRight_vertices_prod :
    h.embRight ⁻¹' (prod h s₁ s₂).vertices = s₂.vertices := by
  rw [vertices_prod, Set.preimage_union, Set.preimage_image_eq _ h.embRight.injective,
    Set.union_eq_right]
  rintro y ⟨x, -, hxy⟩
  obtain rfl : y = 0 := Fin.ext (by
    have e := congrArg Fin.val hxy; have := x.isLt; simp only [Triple.IsProd.val_embLeft,
      Triple.IsProd.val_embRight] at e; rw [Fin.val_zero]; omega)
  exact s₂.zero_mem_vertices

/-- The cut pairs of `s₁` are those cut pairs of `prod h s₁ s₂` in the first source that are at
most the cut pair of `h`, in the lexicographic order of vertex and action. -/
theorem preimage_map_embLeft_cuts_prod :
    Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⁻¹'
      ((prod h s₁ s₂).cuts ∩ {x | toLex (x.1, P.a x.2) ≤ toLex (h.cut.1, P.a h.cut.2)}) =
      s₁.cuts := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cuts]
  constructor
  · rintro ⟨⟨i, hi⟩, hle⟩
    rw [← hi] at hle
    have hi' := (toLex_cut_prod_le_iff h s₁ s₂ i).1 hle
    rw [cut_prod_of_le h s₁ s₂ hi'] at hi
    exact ⟨_, h.map_embLeft_injective hi⟩
  · rintro ⟨i, rfl⟩
    have hi : ((⟨i, by simp; omega⟩ : Fin ((prod h s₁ s₂).m + 1)) : ℕ) ≤ s₁.m :=
      Nat.lt_succ_iff.1 i.isLt
    have e := cut_prod_of_le h s₁ s₂ hi
    refine ⟨⟨_, e⟩, ?_⟩
    rw [← e]
    exact (toLex_cut_prod_le_iff h s₁ s₂ _).2 hi

/-- The cut pairs of `s₂` are those cut pairs of `prod h s₁ s₂` in the second source that are at
least the cut pair of `h`, in the lexicographic order of vertex and action. -/
theorem preimage_map_embRight_cuts_prod :
    Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) ⁻¹'
      ((prod h s₁ s₂).cuts ∩ {x | toLex (h.cut.1, P.a h.cut.2) ≤ toLex (x.1, P.a x.2)}) =
      s₂.cuts := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cuts]
  constructor
  · rintro ⟨⟨i, hi⟩, hle⟩
    rw [← hi] at hle
    have hi' := (le_toLex_cut_prod_iff h s₁ s₂ i).1 hle
    rw [cut_prod_of_ge h s₁ s₂ hi'] at hi
    exact ⟨_, h.map_embRight_injective hi⟩
  · rintro ⟨i, rfl⟩
    have hi :
        s₁.m ≤ ((⟨s₁.m + i, by simp only [m_prod]; omega⟩ : Fin ((prod h s₁ s₂).m + 1)) : ℕ) :=
      Nat.le_add_right _ _
    have e := cut_prod_of_ge h s₁ s₂ hi
    simp only [Nat.add_sub_cancel_left, Fin.eta] at e
    refine ⟨⟨_, e⟩, ?_⟩
    rw [← e]
    exact (le_toLex_cut_prod_iff h s₁ s₂ _).2 hi

/-- `Stratum.prod h` is injective in both arguments: the strata `s₁` and `s₂` are determined by
`prod h s₁ s₂`, through their vertices and cut pairs (`ext_of_vertices_cuts`). -/
theorem prod_inj {s₁' : Stratum t₁} {s₂' : Stratum t₂} :
    prod h s₁ s₂ = prod h s₁' s₂' ↔ s₁ = s₁' ∧ s₂ = s₂' := by
  refine ⟨fun e ↦ ⟨ext_of_vertices_cuts ?_ ?_, ext_of_vertices_cuts ?_ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · rw [← preimage_embLeft_vertices_prod h s₁ s₂, e, preimage_embLeft_vertices_prod]
  · rw [← preimage_map_embLeft_cuts_prod h s₁ s₂, e, preimage_map_embLeft_cuts_prod]
  · rw [← preimage_embRight_vertices_prod h s₁ s₂, e, preimage_embRight_vertices_prod]
  · rw [← preimage_map_embRight_cuts_prod h s₁ s₂, e, preimage_map_embRight_cuts_prod]

/-- `Stratum.prod h` is injective in both arguments. -/
theorem prod_injective2 : Function.Injective2 (prod h) :=
  fun _ _ _ _ e ↦ (prod_inj h _ _).1 e

end Stratum

end SymplecticGeometry

end

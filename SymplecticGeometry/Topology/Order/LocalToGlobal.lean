/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Basic

/-!
# Gluing local solutions on a connected linear order

Let `α` be a linear order without least or greatest element whose order topology is
preconnected, such as `ℝ`. Let `β : α → Type*` and let `p r f` be a property of a section
`f : ∀ s, β s` at a parameter `r` that depends only on the germ of `f` at `r`, such as "`f` is
smooth at `r` and solves a differential equation there". Suppose that

* solutions exist locally uniformly: each parameter has a neighbourhood `U` such that for every
  `t ∈ U` and every section `g` with the property at `t`, some `f` with `f t = g t` has the
  property at every point of `U`;
* solutions on an open interval are unique: two of them that agree at one parameter of the
  interval agree on all of it.

Then `exists_forall_of_locally_exists_of_unique` extends the value at `s₀` of any section with
the property at `s₀` to a global solution. The set of parameters that lie, with `s₀`, in an open
interval carrying a solution with that value is open, and it is closed: near a limit point `t`
of it, a local solution around `t` that matches such an interval's solution at one parameter
agrees with it on the overlap, and the two fit together. So it is all of `α`, and the solutions
on these intervals agree where they overlap, so they define one global solution.

Asking local existence only through values of sections with the property, rather than through
every value, allows equations whose solutions take values in a subset, such as horizontal lifts
of a curve, which lie over it.

The linear order matters: on a circle, the two branches of a square root satisfy all three
hypotheses and have no global section.

This is the argument for the existence of global solutions of a linear ordinary differential
equation (for instance [Lee2018], Ch. 4, for parallel transport). The gluing steps follow
Mathlib's proofs for integral curves in `Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`:
the gluing of two solutions on overlapping open intervals, using uniqueness on their
intersection, follows `isMIntegralCurveOn_piecewise` and
`eqOn_piecewise_of_isMIntegralCurveOn_Ioo`, and the global solution, taken as the diagonal of a
family of solutions on intervals, follows `isMIntegralCurve_abs_add_one_of_isMIntegralCurveOn_Ioo`.

## Main results

* `exists_forall_of_locally_exists_of_unique`: local existence, uniqueness on intervals and
  locality of the property give a global solution through any local one.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Filter Set
open scoped Topology

variable {α : Type*} [LinearOrder α] {β : α → Type*} {p : α → (∀ s, β s) → Prop}

/-- Uniqueness on open intervals, read on the overlap of two of them. -/
private lemma eq_of_mem_Ioo_inter_Ioo
    (huniq : ∀ a b (f g : ∀ s, β s), (∀ r ∈ Ioo a b, p r f) → (∀ r ∈ Ioo a b, p r g) →
      ∀ t ∈ Ioo a b, f t = g t → ∀ r ∈ Ioo a b, f r = g r)
    {a b c d t r : α} {f g : ∀ s, β s} (hf : ∀ r ∈ Ioo a b, p r f) (hg : ∀ r ∈ Ioo c d, p r g)
    (ht : t ∈ Ioo a b ∩ Ioo c d) (hfg : f t = g t) (hr : r ∈ Ioo a b ∩ Ioo c d) : f r = g r := by
  have hmem (u : α) (hu : u ∈ Ioo (max a c) (min b d)) : u ∈ Ioo a b ∧ u ∈ Ioo c d := by
    rw [← mem_inter_iff, Ioo_inter_Ioo]; exact hu
  rw [Ioo_inter_Ioo] at ht hr
  exact huniq _ _ f g (fun u hu ↦ hf u (hmem u hu).1) (fun u hu ↦ hg u (hmem u hu).2) t ht hfg r
    hr

variable [TopologicalSpace α] [OrderTopology α]

/-- Two solutions on open intervals that agree at a parameter of both glue to a solution on the
smallest open interval that contains both, equal to the first one on its interval. -/
private lemma exists_forall_Ioo_min_max_of_unique
    (hp : ∀ r (f g : ∀ s, β s), (∀ᶠ s in 𝓝 r, f s = g s) → p r f → p r g)
    (huniq : ∀ a b (f g : ∀ s, β s), (∀ r ∈ Ioo a b, p r f) → (∀ r ∈ Ioo a b, p r g) →
      ∀ t ∈ Ioo a b, f t = g t → ∀ r ∈ Ioo a b, f r = g r)
    {a b c d t : α} {f g : ∀ s, β s} (hf : ∀ r ∈ Ioo a b, p r f) (hg : ∀ r ∈ Ioo c d, p r g)
    (htab : t ∈ Ioo a b) (htcd : t ∈ Ioo c d) (ht : f t = g t) :
    ∃ f' : ∀ s, β s, (∀ r ∈ Ioo a b, f' r = f r) ∧ ∀ r ∈ Ioo (min a c) (max b d), p r f' := by
  have hfg : ∀ r ∈ Ioo a b ∩ Ioo c d, f r = g r := fun r hr ↦
    eq_of_mem_Ioo_inter_Ioo huniq hf hg ⟨htab, htcd⟩ ht hr
  classical
  let f' : ∀ s, β s := fun s ↦ if s ∈ Ioo a b then f s else g s
  have hf'f : ∀ r ∈ Ioo a b, f' r = f r := fun r hr ↦ by simp only [f', hr, ↓reduceIte]
  have hf'g : ∀ r ∈ Ioo c d, f' r = g r := fun r hr ↦ by
    by_cases hr' : r ∈ Ioo a b
    · rw [hf'f r hr', hfg r ⟨hr', hr⟩]
    · simp only [f', hr', ↓reduceIte]
  refine ⟨f', hf'f, fun r hr ↦ ?_⟩
  rw [← Ioo_union_Ioo' (htcd.1.trans htab.2) (htab.1.trans htcd.2)] at hr
  rcases hr with hr | hr
  · exact hp r f f' (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ (hf'f s hs).symm)
      (hf r hr)
  · exact hp r g f' (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ (hf'g s hs).symm)
      (hg r hr)

/-- **Gluing local solutions on a connected linear order.** Let `α` be a linear order without
least or greatest element whose order topology is preconnected, such as `ℝ`, and let `p r f` be a
property of sections `f : ∀ s, β s` at parameters `r : α` that depends only on the germ of `f` at
`r`. Suppose that each parameter has a neighbourhood `U` such that for every `t ∈ U` and every
section `g` with the property at `t`, some section `f` with `f t = g t` has the property at every
point of `U`; and that two sections with the property on an open interval that agree at one of
its points agree on all of it. Then every section `f₀` with the property at `s₀` has the value at
`s₀` of a section with the property at every parameter. -/
theorem exists_forall_of_locally_exists_of_unique [PreconnectedSpace α] [NoMinOrder α]
    [NoMaxOrder α]
    (hp : ∀ r (f g : ∀ s, β s), (∀ᶠ s in 𝓝 r, f s = g s) → p r f → p r g)
    (hex : ∀ t, ∃ U ∈ 𝓝 t, ∀ t' ∈ U, ∀ g : ∀ s, β s, p t' g →
      ∃ f : ∀ s, β s, f t' = g t' ∧ ∀ r ∈ U, p r f)
    (huniq : ∀ a b (f g : ∀ s, β s), (∀ r ∈ Ioo a b, p r f) → (∀ r ∈ Ioo a b, p r g) →
      ∀ t ∈ Ioo a b, f t = g t → ∀ r ∈ Ioo a b, f r = g r)
    {s₀ : α} {f₀ : ∀ s, β s} (hf₀ : p s₀ f₀) :
    ∃ f : ∀ s, β s, f s₀ = f₀ s₀ ∧ ∀ r, p r f := by
  -- Around each parameter, an open interval on which local solutions exist.
  have hIoo (t : α) : ∃ l u, t ∈ Ioo l u ∧ ∀ t' ∈ Ioo l u, ∀ g : ∀ s, β s, p t' g →
      ∃ f : ∀ s, β s, f t' = g t' ∧ ∀ r ∈ Ioo l u, p r f := by
    obtain ⟨U, hU, h⟩ := hex t
    obtain ⟨⟨l, u⟩, htlu, hluU⟩ := (nhds_basis_Ioo t).mem_iff.1 hU
    refine ⟨l, u, htlu, fun t' ht' g hg ↦ ?_⟩
    obtain ⟨f, hft, hf⟩ := h t' (hluU ht') g hg
    exact ⟨f, hft, fun r hr ↦ hf r (hluU hr)⟩
  -- The parameters that lie, with `s₀`, in an open interval carrying a solution with the value
  -- of `f₀` at `s₀`.
  let T : Set α := {t | ∃ a b, s₀ ∈ Ioo a b ∧ t ∈ Ioo a b ∧
    ∃ f : ∀ s, β s, f s₀ = f₀ s₀ ∧ ∀ r ∈ Ioo a b, p r f}
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun t ⟨a, b, hs₀, ht, hf⟩ ↦
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun t' ht' ↦ ⟨a, b, hs₀, ht', hf⟩
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    obtain ⟨l, u, htlu, hg⟩ := hIoo t
    obtain ⟨t', ht'lu, a, b, hs₀, ht'ab, f, hfs₀, hf⟩ := mem_closure_iff.1 ht _ isOpen_Ioo htlu
    obtain ⟨g, hgt', hg⟩ := hg t' ht'lu f (hf t' ht'ab)
    obtain ⟨f', hf'f, hf'⟩ :=
      exists_forall_Ioo_min_max_of_unique hp huniq hf hg ht'ab ht'lu hgt'.symm
    have hmem : ∀ r ∈ Ioo a b ∪ Ioo l u, r ∈ Ioo (min a l) (max b u) :=
      fun r hr ↦ (Ioo_union_Ioo' (ht'lu.1.trans ht'ab.2) (ht'ab.1.trans ht'lu.2)) ▸ hr
    exact ⟨_, _, hmem s₀ (.inl hs₀), hmem t (.inr htlu), f', (hf'f s₀ hs₀).trans hfs₀, hf'⟩
  have hT : T = univ := by
    refine IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨s₀, ?_⟩
    obtain ⟨l, u, hs₀, hg⟩ := hIoo s₀
    obtain ⟨g, hgs₀, hg⟩ := hg s₀ hs₀ f₀ hf₀
    exact ⟨_, _, hs₀, hs₀, g, hgs₀, hg⟩
  -- For each `s`, an interval around `s₀` and `s` with a solution; their values glue.
  choose a b hs₀ hs fs hfs using fun s ↦ (hT ▸ mem_univ s : s ∈ T)
  have hagree (s : α) : ∀ r ∈ Ioo (a s) (b s), fs r r = fs s r := fun r hr ↦
    eq_of_mem_Ioo_inter_Ioo huniq (hfs r).2 (hfs s).2 ⟨hs₀ r, hs₀ s⟩
      ((hfs r).1.trans (hfs s).1.symm) ⟨hs r, hr⟩
  refine ⟨fun r ↦ fs r r, (hfs s₀).1, fun s ↦ ?_⟩
  exact hp s (fs s) _
    (eventually_of_mem (isOpen_Ioo.mem_nhds (hs s)) fun r hr ↦ (hagree s r hr).symm)
    ((hfs s).2 s (hs s))

end

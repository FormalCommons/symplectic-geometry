/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree

/-!
# Families of levels of a bubble tree along a subsequence

A `BubbleTreeLevels` or a `BubbleTreeSpheres` for maps `uₙ` and data `Ks n`, `Kt n` lists
levels of a bubble tree, each with the sequences `s i`, `ε i`, `ε' i`, `s' i` of its rescaling.
Along a subsequence `χ`, every level stays a level once these sequences are composed with `χ`
(Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleLevel.comp_strictMono`), while its bubbling points,
map, limit at infinity, masses and normalisation do not change. So the whole family passes to
the subsequence, with the same tree of levels and, for `BubbleTreeSpheres`, the same spheres,
provided that the property `P` of the roots passes to subsequences, as
`SymplecticGeometry.IsConvergentRoot.comp_tendsto` shows for `IsConvergentRoot c₀`.

This lets several trees, found one after another along nested subsequences, be read along the
last of them.

## Main definitions and results

In the namespace `TauCeti.SmoothTwoForm`:

* `BubbleTreeLevels.compStrictMono`: the family of levels along a subsequence `χ`, with the
  same tree, the sequences of each level composed with `χ`, and everything else unchanged; the
  lemmas `BubbleTreeLevels.compStrictMono_w`, `BubbleTreeLevels.compStrictMono_s`, …,
  `BubbleTreeLevels.compStrictMono_mass` say so.
* `BubbleTreeLevels.isBalanced_compStrictMono_iff`,
  `BubbleTreeLevels.isStable_compStrictMono_iff`: the balance of the masses and the stability
  of the ghost levels do not change.
* `BubbleTreeSpheres.compStrictMono`: the same for a family with the spheres of its levels,
  whose spheres do not change (`BubbleTreeSpheres.compStrictMono_sphere`), so that their
  attachment does not change either (`BubbleTreeSpheres.isAttached_compStrictMono_iff`).
* `BubbleTreeSpheres.isBalanced_and_isStable_and_isAttached_compStrictMono`: a balanced, stable
  and attached tree of spheres stays so along a subsequence, with the same root sphere.
* `BubbleTreeSpheres.isBubblingTree_compStrictMono_iff`: a family is a bubbling tree of a map
  (`BubbleTreeSpheres.IsBubblingTree`) along a subsequence exactly when it is one.

## Implementation notes

The construction is that of Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree.comp_strictMono`,
which passes an inductive bubble tree to a subsequence level by level, carried over to the
listed levels of a `BubbleTreeLevels`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken repeatedly.
-/

public section

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} {χ : ℕ → ℕ}

namespace BubbleTreeLevels

variable (L : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (hχ : StrictMono χ)
  (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)

/-- **A family of levels along a subsequence.** For a strictly increasing `χ : ℕ → ℕ` and a
property `P` of roots that passes to subsequences, a `BubbleTreeLevels` for the maps `uₙ`, the
data `Ks n`, `Kt n` and the root `(s₀, ε₀, w₀)` gives one for `u ∘ χ`, `Ks ∘ χ`, `Kt ∘ χ` and
the root `(s₀ ∘ χ, ε₀ ∘ χ, w₀)`: the same tree of levels, with the sequences `s i`, `ε i`,
`ε' i`, `s' i` of each level composed with `χ`, and the same bubbling points, maps, limits at
infinity, masses at the bubbling points, normalisations and masses.

The definition is exposed, so that other files see that its levels are those of `L`. -/
@[expose] def compStrictMono :
    BubbleTreeLevels ω (Ks ∘ χ) (Kt ∘ χ) J₀ e (u ∘ χ) P (s₀ ∘ χ) (ε₀ ∘ χ) w₀ m where
  toBubbleLevelTree := L.toBubbleLevelTree
  s i := L.s i ∘ χ
  ε i := L.ε i ∘ χ
  ε' i := L.ε' i ∘ χ
  s' i := L.s' i ∘ χ
  Z := L.Z
  v := L.v
  q := L.q
  m' := L.m'
  a := L.a
  mass := L.mass
  isBubbleLevel i := (L.isBubbleLevel i).comp_strictMono hχ
  prop i := hP (L.prop i)
  s_root := congrArg (· ∘ χ) L.s_root
  ε_root := congrArg (· ∘ χ) L.ε_root
  mass_root := L.mass_root
  mapsTo_w := L.mapsTo_w
  surjOn_w := L.surjOn_w
  s_eq_of_parent_eq_some h := funext fun n ↦ congrFun (L.s_eq_of_parent_eq_some h) (χ n)
  ε_eq_of_parent_eq_some h := funext fun n ↦ congrFun (L.ε_eq_of_parent_eq_some h) (χ n)
  mass_eq_of_parent_eq_some := L.mass_eq_of_parent_eq_some

@[simp]
theorem compStrictMono_toBubbleLevelTree :
    (L.compStrictMono hχ hP).toBubbleLevelTree = L.toBubbleLevelTree :=
  rfl

/-- Along a subsequence, the point of its parent level at which a level is found does not
change. -/
@[simp]
theorem compStrictMono_w (j : L.ι) : (L.compStrictMono hχ hP).w j = L.w j :=
  rfl

@[simp]
theorem compStrictMono_s (i : L.ι) : (L.compStrictMono hχ hP).s i = L.s i ∘ χ :=
  rfl

@[simp]
theorem compStrictMono_ε (i : L.ι) : (L.compStrictMono hχ hP).ε i = L.ε i ∘ χ :=
  rfl

@[simp]
theorem compStrictMono_ε' (i : L.ι) : (L.compStrictMono hχ hP).ε' i = L.ε' i ∘ χ :=
  rfl

@[simp]
theorem compStrictMono_s' (i : L.ι) : (L.compStrictMono hχ hP).s' i = L.s' i ∘ χ :=
  rfl

@[simp]
theorem compStrictMono_Z (i : L.ι) : (L.compStrictMono hχ hP).Z i = L.Z i :=
  rfl

@[simp]
theorem compStrictMono_v (i : L.ι) : (L.compStrictMono hχ hP).v i = L.v i :=
  rfl

@[simp]
theorem compStrictMono_q (i : L.ι) : (L.compStrictMono hχ hP).q i = L.q i :=
  rfl

@[simp]
theorem compStrictMono_m' (i : L.ι) : (L.compStrictMono hχ hP).m' i = L.m' i :=
  rfl

@[simp]
theorem compStrictMono_a (i : L.ι) : (L.compStrictMono hχ hP).a i = L.a i :=
  rfl

@[simp]
theorem compStrictMono_mass (i : L.ι) : (L.compStrictMono hχ hP).mass i = L.mass i :=
  rfl

/-- A family of levels along a subsequence is balanced for a mass gap `η` exactly when the
family is: its masses, bubbling points, maps and normalisations are the same. -/
@[simp]
theorem isBalanced_compStrictMono_iff {η : ℝ} :
    (L.compStrictMono hχ hP).IsBalanced η ↔ L.IsBalanced η :=
  ⟨fun h ↦ ⟨h.gap, h.mass_eq, h.unit⟩, fun h ↦ ⟨h.gap, h.mass_eq, h.unit⟩⟩

/-- The ghost levels of a family of levels along a subsequence are stable exactly when those of
the family are: its maps and bubbling points are the same. -/
@[simp]
theorem isStable_compStrictMono_iff : (L.compStrictMono hχ hP).IsStable ↔ L.IsStable :=
  isStable_iff.trans (isStable_iff (L := L)).symm

end BubbleTreeLevels

namespace BubbleTreeSpheres

variable (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (hχ : StrictMono χ)
  (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)

/-- **A family of levels with their spheres along a subsequence.** For a strictly increasing
`χ : ℕ → ℕ` and a property `P` of roots that passes to subsequences, a `BubbleTreeSpheres` for
the maps `uₙ`, the data `Ks n`, `Kt n` and the root `(s₀, ε₀, w₀)` gives one for `u ∘ χ`,
`Ks ∘ χ`, `Kt ∘ χ` and the root `(s₀ ∘ χ, ε₀ ∘ χ, w₀)`: its levels along the subsequence
(`BubbleTreeLevels.compStrictMono`), with the same spheres and the same mass.

The definition is exposed, so that other files see that its levels are those of `T`. -/
@[expose] def compStrictMono :
    BubbleTreeSpheres ω (Ks ∘ χ) (Kt ∘ χ) J₀ e (u ∘ χ) P (s₀ ∘ χ) (ε₀ ∘ χ) w₀ m where
  toBubbleTreeLevels := T.toBubbleTreeLevels.compStrictMono hχ hP
  sphere := T.sphere
  sphere_coe := T.sphere_coe
  sphere_infty := T.sphere_infty
  contMDiff_sphere := T.contMDiff_sphere
  isPseudoholomorphic_sphere := T.isPseudoholomorphic_sphere
  eq_sum_energy := T.eq_sum_energy

@[simp]
theorem compStrictMono_toBubbleTreeLevels :
    (T.compStrictMono hχ hP).toBubbleTreeLevels = T.toBubbleTreeLevels.compStrictMono hχ hP :=
  rfl

@[simp]
theorem compStrictMono_sphere : (T.compStrictMono hχ hP).sphere = T.sphere :=
  rfl

/-- Along a subsequence, the point of its parent level at which a level of a tree of spheres is
found does not change. -/
theorem compStrictMono_w (j : T.ι) : (T.compStrictMono hχ hP).w j = T.w j :=
  rfl

/-- The spheres of a family of levels along a subsequence are attached at the nodes of its tree
exactly when those of the family are: the tree and the spheres are the same. -/
theorem isAttached_compStrictMono_iff :
    (T.compStrictMono hχ hP).IsAttached (T.compStrictMono hχ hP).sphere ↔
      T.IsAttached T.sphere :=
  Iff.rfl

/-- A tree of spheres that is balanced for a gap `η`, stable and attached stays so along a
subsequence `χ`, and its root sphere stays the same. The data `Ks`, `Kt` are arbitrary. -/
theorem isBalanced_and_isStable_and_isAttached_compStrictMono {η : ℝ} (hb : T.IsBalanced η)
    (hs : T.IsStable) (ha : T.IsAttached T.sphere) :
    (T.compStrictMono hχ hP).IsBalanced η ∧ (T.compStrictMono hχ hP).IsStable ∧
      (T.compStrictMono hχ hP).IsAttached (T.compStrictMono hχ hP).sphere ∧
      (T.compStrictMono hχ hP).sphere (T.compStrictMono hχ hP).root = T.sphere T.root :=
  ⟨(T.isBalanced_compStrictMono_iff hχ hP).2 hb, (T.isStable_compStrictMono_iff hχ hP).2 hs,
    (T.isAttached_compStrictMono_iff hχ hP).2 ha, by simp⟩

/-- A family of levels along a subsequence is a bubbling tree of a map `v` for a gap `η`
exactly when the family is: the balance, the stability, the attachment and the root sphere do
not change. -/
@[simp]
theorem isBubblingTree_compStrictMono_iff {η : ℝ} {v : ℝ × ℝ → M} :
    (T.compStrictMono hχ hP).IsBubblingTree η v ↔ T.IsBubblingTree η v := by
  refine ⟨fun h ↦ ⟨(T.isBalanced_compStrictMono_iff hχ hP).1 h.isBalanced,
    (T.isStable_compStrictMono_iff hχ hP).1 h.isStable,
    (T.isAttached_compStrictMono_iff hχ hP).1 h.isAttached, ?_⟩,
    fun h ↦ ⟨(T.isBalanced_compStrictMono_iff hχ hP).2 h.isBalanced,
    (T.isStable_compStrictMono_iff hχ hP).2 h.isStable,
    (T.isAttached_compStrictMono_iff hχ hP).2 h.isAttached, ?_⟩⟩
  · simpa using h.tendsto
  · simpa using h.tendsto

end BubbleTreeSpheres

end TauCeti.SmoothTwoForm

end

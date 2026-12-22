/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree

/-!
# Bubble trees with a condition at every parent/child pair

A bubble tree (Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree`) is a level, together with a bubble
tree at each of its bubbling points `z`. Estimates on the trees, such as the energy of the necks
between a level and its children or the attachment of a child to its parent, add a condition at
every level and every bubbling point `z` of it. This file defines such trees once, for a condition
`Q` given as a parameter, so that each estimate is an instance of one inductive predicate.

## Main definitions and results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleTreeWith`: a bubble tree in which, at every level, of composed centres
  `sₙ + εₙ s'ₙ`, composed scales `εₙ ε'ₙ`, sphere `v` and masses `m'`, and at every bubbling point
  `z` of it, the condition `Q s ε ε' s' v m' z` holds;
* `IsBubbleTreeWith.isBubbleTree`: such a tree is a bubble tree;
* `IsBubbleTree.isBubbleTreeWith_of_imp`: a bubble tree whose root has a property `P` that passes
  from a level to its children is an `IsBubbleTreeWith … Q` if `Q` holds at the levels whose root
  has `P`;
* `IsBubbleTreeWith.imp_of_imp`, `IsBubbleTreeWith.mono`: a tree for `Q` is a tree for `Q'` if `Q`
  implies `Q'` at the levels whose root has such a property `P`, or at all levels;
* `IsBubbleTreeWith.and_of_imp`: a tree for `Q` is a tree for `Q ∧ Q'` under the same condition.

Two trees for `Q` and `Q'` with the same root need not be one tree for both, since they may have
different levels; `IsBubbleTreeWith.and_of_imp` is the form of the conjunction that holds.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {e : M → F} {u : ℕ → ℝ × ℝ → M} {η : ℝ}
  {Q Q' : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ × ℝ) → (ℝ × ℝ → M) → (ℝ × ℝ → ℝ) →
    ℝ × ℝ → Prop}
  {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

/-- **A bubble tree with a condition at every parent/child pair.** A bubble tree with mass gap `η`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) in which, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` and every bubbling point `z ∈ Z`, the condition
`Q s ε ε' s' v m' z` holds. The child tree at `z` is a tree of the rescalings at the composed
centres `sₙ + εₙ s'ₙ` by the composed scales `εₙ ε'ₙ`, so `Q` can speak of the pair formed by the
level and its child at `z`. `IsBubbleTreeWith.isBubbleTree` forgets the condition. -/
inductive IsBubbleTreeWith (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M)
    (Q : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ × ℝ) → (ℝ × ℝ → M) → (ℝ × ℝ → ℝ) →
      ℝ × ℝ → Prop) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop
  /-- A bubble tree with the condition `Q` is a level as in `IsBubbleTree`, with such a tree at
  each of its bubbling points `z`, and `Q` at each of them. -/
  | intro {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ)
      (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ)
      (level : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
      (unit : 0 < a ∧ m ≤ a + η)
      (mass : ∀ z ∈ Z, η ≤ m' z ∧ m' z + η ≤ m)
      (child : ∀ z ∈ Z, IsBubbleTreeWith ω Ks Kt J₀ e η u Q (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z (m' z))
      (cond : ∀ z ∈ Z, Q s ε ε' s' v m' z) :
      IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m

/-- A bubble tree with a condition at every parent/child pair is a bubble tree with the same mass
gap. -/
theorem IsBubbleTreeWith.isBubbleTree (h : IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m) :
    IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ _ ih =>
    exact .intro ε' s' Z v q m' a hlevel hunit hmass ih

/-- **A condition at every pair of a bubble tree, for a property of the roots kept by the tree.**
Let `P` be a property of the roots `(sₙ, εₙ, w₀)` of rescalings such that, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, the root
`(sₙ + εₙ s'ₙ, εₙ ε'ₙ, z)` of the child at every `z ∈ Z` has `P`, and `Q s ε ε' s' v m' z` holds.
Then a bubble tree whose root has `P` is a bubble tree with the condition `Q`. -/
theorem IsBubbleTree.isBubbleTreeWith_of_imp (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hP : P s ε w₀)
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hQ : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, Q s ε ε' s' v m' z) :
    IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    exact .intro ε' s' Z v q m' a hlevel hunit hmass
      (fun z hz ↦ ih z hz (hchild hlevel hP z hz)) (hQ hlevel hP)

/-- **Change of the condition at the pairs of a bubble tree, for a property of the roots kept by
the tree.** Let `P` be a property of the roots `(sₙ, εₙ, w₀)` of rescalings such that, at every
level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, the root
`(sₙ + εₙ s'ₙ, εₙ ε'ₙ, z)` of the child at every `z ∈ Z` has `P`, and `Q s ε ε' s' v m' z` implies
`Q' s ε ε' s' v m' z`. Then a bubble tree with the condition `Q` whose root has `P` is a bubble
tree with the condition `Q'`. -/
theorem IsBubbleTreeWith.imp_of_imp (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m) (hP : P s ε w₀)
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hQ : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, Q s ε ε' s' v m' z → Q' s ε ε' s' v m' z) :
    IsBubbleTreeWith ω Ks Kt J₀ e η u Q' s ε w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ hcond ih =>
    exact .intro ε' s' Z v q m' a hlevel hunit hmass
      (fun z hz ↦ ih z hz (hchild hlevel hP z hz)) (fun z hz ↦ hQ hlevel hP z hz (hcond z hz))

/-- **Monotonicity in the condition.** A bubble tree with the condition `Q` is a bubble tree with
the condition `Q'` if, at every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` and every
`z ∈ Z`, `Q s ε ε' s' v m' z` implies `Q' s ε ε' s' v m' z`. -/
theorem IsBubbleTreeWith.mono (h : IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m)
    (hQ : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a →
      ∀ z ∈ Z, Q s ε ε' s' v m' z → Q' s ε ε' s' v m' z) :
    IsBubbleTreeWith ω Ks Kt J₀ e η u Q' s ε w₀ m :=
  h.imp_of_imp (fun _ _ _ ↦ True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ _ _ _ _ _ _ _ _ hl _ ↦ hQ hl

/-- **Conjunction of two conditions at the pairs of a bubble tree.** Let `P` be a property of the
roots `(sₙ, εₙ, w₀)` of rescalings such that, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, the root
`(sₙ + εₙ s'ₙ, εₙ ε'ₙ, z)` of the child at every `z ∈ Z` has `P`, and `Q s ε ε' s' v m' z` implies
`Q' s ε ε' s' v m' z`. Then a bubble tree with the condition `Q` whose root has `P` is a bubble
tree with both conditions, on the same levels. -/
theorem IsBubbleTreeWith.and_of_imp (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTreeWith ω Ks Kt J₀ e η u Q s ε w₀ m) (hP : P s ε w₀)
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hQ : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, Q s ε ε' s' v m' z → Q' s ε ε' s' v m' z) :
    IsBubbleTreeWith ω Ks Kt J₀ e η u
      (fun s ε ε' s' v m' z ↦ Q s ε ε' s' v m' z ∧ Q' s ε ε' s' v m' z) s ε w₀ m :=
  h.imp_of_imp P hP hchild fun _ _ _ _ _ _ _ _ _ _ hl hPl z hz hq ↦ ⟨hq, hQ hl hPl z hz hq⟩

end TauCeti.SmoothTwoForm

end

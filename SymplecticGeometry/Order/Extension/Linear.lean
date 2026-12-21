/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Image
public import TauCeti.Order.Extension.Linear
import SymplecticGeometry.Data.Finset.Image

/-!
# The embedding of a partial order in its linear extension

Mathlib's `toLinearExtension` is a monotone map from a partial order `α` to its linear extension
`LinearExtension α`. Since it is injective, it is strictly monotone
(`strictMono_toLinearExtension`). The identity map back, Tau Ceti's `TauCeti.ofLinearExtension`,
is injective as well (`TauCeti.ofLinearExtension_injective`), and it carries a finite set read in
the linear extension back to itself (`TauCeti.image_ofLinearExtension_map_linearExtensionEquiv`).

An embedding `φ` of partial orders acts on the linear extensions by
`Function.Embedding.linearExtensionMap`, which carries `a` to `φ a`; for linear orders it is
strictly monotone when `φ` is (`Function.Embedding.strictMono_linearExtensionMap`), and reading
`s.map φ` in the linear extension is mapping `s`, read there, along it
(`TauCeti.finsetCongr_linearExtensionEquiv_map`).
-/

public section

variable {α : Type*} [PartialOrder α]

/-- The embedding of a partial order in its linear extension is strictly monotone. -/
theorem strictMono_toLinearExtension : StrictMono (toLinearExtension (α := α)) :=
  toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h

/-- The identity map from the linear extension of a partial order back to the order is
injective. -/
theorem TauCeti.ofLinearExtension_injective :
    Function.Injective (TauCeti.ofLinearExtension (S := α)) :=
  Function.LeftInverse.injective TauCeti.toLinearExtension_ofLinearExtension

/-- Carrying a finite set of a partial order to its linear extension along
`TauCeti.linearExtensionEquiv` and back by `TauCeti.ofLinearExtension` gives the set back. Since
`Equiv.finsetCongr_apply` is a `simp` lemma, `simp` uses this one to show
`(Equiv.finsetCongr linearExtensionEquiv s).image ofLinearExtension = s`. -/
@[simp]
theorem TauCeti.image_ofLinearExtension_map_linearExtensionEquiv [DecidableEq α]
    (s : Finset α) :
    (s.map TauCeti.linearExtensionEquiv.toEmbedding).image TauCeti.ofLinearExtension = s := by
  rw [← TauCeti.coe_linearExtensionEquiv_symm, Equiv.symm_image_map_of_finset]

/-- Carrying a finite set of the linear extension of a partial order to the lexicographic copy
`Lex α` along `toLex ∘ TauCeti.ofLinearExtension` and reading it through `ofLex` is the same as
mapping it to `α` by `TauCeti.ofLinearExtension`. -/
theorem TauCeti.image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex [DecidableEq α]
    (s : Finset (LinearExtension α)) :
    (Equiv.finsetCongr (TauCeti.linearExtensionEquiv.symm.trans toLex) s).image ofLex =
      s.image TauCeti.ofLinearExtension := by
  rw [Equiv.finsetCongr_apply, Equiv.trans_toEmbedding, ← Finset.map_map,
    Finset.image_ofLex_map_toLex, Finset.map_eq_image, Equiv.coe_toEmbedding,
    TauCeti.coe_linearExtensionEquiv_symm]

namespace Function.Embedding

variable {β : Type*} [PartialOrder β]

/-- An embedding `φ` of partial orders, read on their linear extensions: it carries `a` to
`φ a` (`Function.Embedding.ofLinearExtension_linearExtensionMap`). For linear orders it is
strictly monotone when `φ` is (`Function.Embedding.strictMono_linearExtensionMap`). For an
order embedding, given as a monotone map that reflects the order,
`TauCeti.IntervalDiagram.flagEmbedding` is the same map. -/
noncomputable def linearExtensionMap (φ : α ↪ β) : LinearExtension α ↪ LinearExtension β :=
  TauCeti.linearExtensionEquiv.symm.toEmbedding.trans
    (φ.trans TauCeti.linearExtensionEquiv.toEmbedding)

theorem linearExtensionMap_apply (φ : α ↪ β) (a : LinearExtension α) :
    φ.linearExtensionMap a = toLinearExtension (φ (TauCeti.ofLinearExtension a)) := by
  simp [linearExtensionMap]

@[simp]
theorem ofLinearExtension_linearExtensionMap (φ : α ↪ β) (a : LinearExtension α) :
    TauCeti.ofLinearExtension (φ.linearExtensionMap a) = φ (TauCeti.ofLinearExtension a) := by
  rw [linearExtensionMap_apply, TauCeti.ofLinearExtension_toLinearExtension]

/-- A strictly monotone embedding of linear orders is strictly monotone on the linear
extensions. -/
theorem strictMono_linearExtensionMap {α β : Type*} [LinearOrder α] [LinearOrder β]
    {φ : α ↪ β} (hφ : StrictMono φ) : StrictMono φ.linearExtensionMap := by
  intro a b hab
  rw [linearExtensionMap_apply, linearExtensionMap_apply]
  refine strictMono_toLinearExtension (hφ ?_)
  rwa [← TauCeti.toLinearExtension_ofLinearExtension a,
    ← TauCeti.toLinearExtension_ofLinearExtension b,
    (strictMono_toLinearExtension (α := α)).lt_iff_lt] at hab

end Function.Embedding

/-- Mapping a finite set along an embedding `φ` and reading it in the linear extension is reading
it in the linear extension and mapping it along `φ.linearExtensionMap`. -/
theorem TauCeti.finsetCongr_linearExtensionEquiv_map {β : Type*} [PartialOrder β] (φ : α ↪ β)
    (s : Finset α) :
    Equiv.finsetCongr TauCeti.linearExtensionEquiv (s.map φ) =
      (Equiv.finsetCongr TauCeti.linearExtensionEquiv s).map φ.linearExtensionMap := by
  rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_map, Finset.map_map]
  refine congrArg (Finset.map · s) (Function.Embedding.ext fun a ↦ ?_)
  simp [Function.Embedding.linearExtensionMap_apply]

end

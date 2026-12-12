import Mathlib.Data.List.GetD
import Mathlib.Tactic

set_option Elab.async false

set_option autoImplicit false
namespace Koala6977.Low

/-- A numeric lookup carries the proof of its invariant separately from its data. -/
structure Store (α : Type) (Valid : α → Prop) where
  get : Nat → Option α
  sound : ∀ i a, get i = some a → Valid a

namespace Store

def ofList {α : Type} {p : α → Bool} (xs : List α) (h : xs.all p = true) :
    Store α (fun a => p a = true) :=
  ⟨fun i => xs[i]?,fun _ _ hi => List.all_eq_true.mp h _ (List.mem_of_getElem? hi)⟩

def join {α : Type} {p : α → Prop} (count : Nat) (a b : Store α p) : Store α p where
  get i := if i<count then a.get i else b.get (i-count)
  sound i x hx := by
    split_ifs at hx with h
    · exact a.sound _ _ hx
    · exact b.sound _ _ hx

end Store
end Koala6977.Low

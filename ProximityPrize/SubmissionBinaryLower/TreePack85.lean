set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft
local infixl:70 " %ₙ " => Nat.mod
local infixl:70 " *ₙ " => Nat.mul
local infixl:65 " +ₙ " => Nat.add
/-- Build the usual proof tree from a postorder traversal. The input is a list of
split positions, previously checked subtrees, and weighted sum constructor calls. -/
def uDGX {α : Type} (d : Nat → α → α → α) (a : Nat → α)
    (f : Nat → Nat → α) (v : Nat → α) (i j u : Nat) : Nat → Nat → List α → List α :=
 Nat.rec (motive := fun _ => Nat → List α → List α) (fun _ stack => stack)
  (fun _ rest k stack =>
   bif Nat.beq (k%ₙ2) 0 then
    let x := (k >>>ₙ 1) %ₙ (1 <<<ₙ i)
    match stack with
    | r::l::s => rest (k >>>ₙ (i+ₙ1)) (d x l r :: s)
    | _ => []
   else bif Nat.beq (k%ₙ4) 1 then
    rest (k >>>ₙ (j+ₙ2)) (a ((k >>>ₙ 2) %ₙ (1 <<<ₙ j)) :: stack)
   else bif Nat.beq (k%ₙ8) 3 then
    rest (k >>>ₙ 25) (v ((k >>>ₙ 3) %ₙ 4194304) :: stack)
   else
    let ix := (k >>>ₙ 3) %ₙ (1 <<<ₙ u)
    let b := k >>>ₙ (u+ₙ3)
    let t := 4 *ₙ (b%ₙ1024)
    rest (b >>>ₙ (t+ₙ10)) (f ix ((b >>>ₙ 10) %ₙ (1 <<<ₙ t)) :: stack))
def tree85 {α:Type} (d : Nat → α → α → α) (a : Nat → α) (f : Nat → Nat → α) (v : Nat → α)
    (i j u k:Nat) : α :=
 (uDGX d a f v i j u (k%ₙ512) (k >>>ₙ 9) []).headD (a 0)
end
end ProximityPrize.SubmissionBinaryLower

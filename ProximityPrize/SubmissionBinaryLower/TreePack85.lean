set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
/-- Build the usual proof tree from a postorder traversal. The input is a list of
split positions, previously checked subtrees, and weighted sum constructor calls. -/
def uDGX {α : Type} (d : Nat → α → α → α) (a : Nat → α)
    (f : Nat → Nat → α) (v : Nat → α) (i j u : Nat) : Nat → Nat → List α → List α :=
 Nat.rec (motive := fun _ => Nat → List α → List α) (fun _ stack => stack)
  (fun _ rest k stack =>
   bif Nat.beq (k%2) 0 then
    let x := (k >>> 1) % (1 <<< i)
    match stack with
    | r::l::s => rest (k >>> (i+1)) (d x l r :: s)
    | _ => []
   else bif Nat.beq (k%4) 1 then
    rest (k >>> (j+2)) (a ((k >>> 2) % (1 <<< j)) :: stack)
   else bif Nat.beq (k%8) 3 then
    rest (k >>> 25) (v ((k >>> 3) % 4194304) :: stack)
   else
    let ix := (k >>> 3) % (1 <<< u)
    let b := k >>> (u+3)
    let t := 4 * (b%1024)
    rest (b >>> (t+10)) (f ix ((b >>> 10) % (1 <<< t)) :: stack))
def tree85 {α:Type} (d : Nat → α → α → α) (a : Nat → α) (f : Nat → Nat → α) (v : Nat → α)
    (i j u k:Nat) : α :=
 (uDGX d a f v i j u (k%512) (k >>> 9) []).headD (a 0)
end ProximityPrize.SubmissionBinaryLower

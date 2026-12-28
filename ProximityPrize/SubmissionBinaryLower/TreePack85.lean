set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
def rL8_go {α:Type} (d:α) : Nat -> Nat -> List α -> Lean.RArray α × List α
 | _, 0, xs => (.leaf d, xs)
 | _, 1, a::xs => (.leaf a, xs)
 | _, 1, [] => (.leaf d, [])
 | lo, n+2, xs =>
   let h := (n+2) / 2
   let p1 := rL8_go d lo h xs
   let p2 := rL8_go d (lo + h) (n + 2 - h) p1.2
   (.branch (lo + h) p1.1 p2.1, p2.2)
def rL8 {α:Type} (xs:List α) (d:α) : Lean.RArray α := (rL8_go d 0 xs.length xs).1
def x4l {α : Type} (d:Nat-> α -> α -> α) (a:Nat-> α)
    (f:Nat->Nat-> α) (v:Nat-> α) (i j u:Nat):Nat->Nat->List α ->List α :=
 let pi := 2 ^ i
 let pj := 2 ^ j
 let pu := 2 ^ u
 let pi1 := 2 * pi
 let pj2 := 4 * pj
 let pu3 := 8 * pu
 Nat.rec (motive:=fun _ => Nat->List α ->List α) (fun _ stack => stack)
  (fun _ rest k stack =>
   bif Nat.beq (k%2) 0 then
    match stack with
    | r::l::s => rest (k / pi1) (d ((k / 2) % pi) l r :: s)
    | _ => []
   else bif Nat.beq (k%4) 1 then
    rest (k / pj2) (a ((k / 4) % pj) :: stack)
   else bif Nat.beq (k%8) 3 then
    rest (k / 33554432) (v ((k / 8) % 4194304) :: stack)
   else
    let ix := (k / 8) % pu
    let b := k / pu3
    let t := 4 * (b % 1024)
    let pt := 2 ^ t
    let b10 := b / 1024
    rest (b10 / pt) (f ix (b10 % pt) :: stack))
def tree85 {α:Type} (d:Nat-> α -> α -> α) (a:Nat-> α) (f:Nat->Nat-> α) (v:Nat-> α)
  (i j u k:Nat) : α :=
 (x4l d a f v i j u (k%512) (k / 512) []).headD (a 0)
end ProximityPrize.SubmissionBinaryLower

set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
def rL8_go {α:Type} (d:α):Nat -> Nat -> List α -> Lean.RArray α × List α
 | _,0,xs =>(.leaf d,xs)
 | _,1,a::xs =>(.leaf a,xs)
 | _,1,[] =>(.leaf d,[])
 | lo,n+2,xs =>
   let h:=(n+2) / 2
   let p1:=rL8_go d lo h xs
   let p2:=rL8_go d (lo + h) (n + 2 - h) p1.2
   (.branch (lo + h) p1.1 p2.1,p2.2)
def rL8 {α:Type} (xs:List α) (d:α):Lean.RArray α:=(rL8_go d 0 xs.length xs).1
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower
noncomputable def xDj {α:Type} (d:Nat->α->α->α) (a:Nat->α)
    (f:Nat->Nat->α) (v:Nat->α) (i mi i1 j mj j2 u mu u3:Nat):
    Nat->Nat->List α->List α:=
 Nat.rec (motive:=fun _ =>Nat->List α->List α) (fun _ stack =>stack)
  (fun _ rest k stack =>
   bif Nat.beq (Nat.land k 1) 0 then
    let x:=Nat.land (Nat.shiftRight k 1) mi
    match stack with
    | r::l::s =>rest (Nat.shiftRight k i1) (d x l r::s)
    | _ =>[]
   else bif Nat.beq (Nat.land k 3) 1 then
    rest (Nat.shiftRight k j2) (a (Nat.land (Nat.shiftRight k 2) mj)::stack)
   else bif Nat.beq (Nat.land k 7) 3 then
    rest (Nat.shiftRight k 25) (v (Nat.land (Nat.shiftRight k 3) 4194303)::stack)
   else
    let ix:=Nat.land (Nat.shiftRight k 3) mu
    let b:=Nat.shiftRight k u3
    let t:=Nat.shiftLeft (Nat.land b 1023) 2
    rest (Nat.shiftRight b (Nat.add t 10))
      (f ix (Nat.land (Nat.shiftRight b 10) (Nat.sub (Nat.shiftLeft 1 t) 1))::stack))
def uDGX {α:Type} (d:Nat->α->α->α) (a:Nat->α)
    (f:Nat->Nat->α) (v:Nat->α) (i j u n k:Nat) (stack:List α):List α:=
 xDj d a f v i (Nat.sub (Nat.shiftLeft 1 i) 1) (Nat.add i 1)
   j (Nat.sub (Nat.shiftLeft 1 j) 1) (Nat.add j 2)
   u (Nat.sub (Nat.shiftLeft 1 u) 1) (Nat.add u 3) n k stack
def tree85 {α:Type} (d:Nat->α->α->α) (a:Nat->α) (f:Nat->Nat->α) (v:Nat->α)
    (i j u k:Nat):α:=
 (uDGX d a f v i j u (Nat.land k 511) (Nat.shiftRight k 9) []).headD (a 0)
end ProximityPrize.SubmissionBinaryLower

set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
def Opk {α:Type} (d:Nat ->α ->α ->α) (a:Nat ->α)
    (f:Nat ->Nat ->α) (v:Nat ->α) (i mi i1 j mj j2 u mu u3:Nat):
    Nat ->Nat ->List α ->List α:=
 Nat.rec (motive:=fun _=>Nat ->List α ->List α) (fun _ stack=>stack)
  (fun _ ADd k stack=>
   bif Nat.beq (Nat.land k 1) 0 then
    let x:=Nat.land (Nat.shiftRight k 1) mi
    match stack with
    | r::l::s=>ADd (Nat.shiftRight k i1) (d x l r::s)
    | _=>[]
   else bif Nat.beq (Nat.land k 3) 1 then
    ADd (Nat.shiftRight k j2) (a (Nat.land (Nat.shiftRight k 2) mj)::stack)
   else bif Nat.beq (Nat.land k 7) 3 then
    ADd (Nat.shiftRight k 25) (v (Nat.land (Nat.shiftRight k 3) 4194303)::stack)
   else
    let ix:=Nat.land (Nat.shiftRight k 3) mu
    let b:=Nat.shiftRight k u3
    let t:=Nat.shiftLeft (Nat.land b 1023) 2
    ADd (Nat.shiftRight b (Nat.add t 10))
      (f ix (Nat.land (Nat.shiftRight b 10) (Nat.sub (Nat.shiftLeft 1 t) 1))::stack))
def Sit {α:Type} (d:Nat ->α ->α ->α) (a:Nat ->α)
    (f:Nat ->Nat ->α) (v:Nat ->α) (i j u n k:Nat) (stack:List α):List α:=
 Opk d a f v i (Nat.sub (Nat.shiftLeft 1 i) 1) (Nat.add i 1)
   j (Nat.sub (Nat.shiftLeft 1 j) 1) (Nat.add j 2)
   u (Nat.sub (Nat.shiftLeft 1 u) 1) (Nat.add u 3) n k stack
def XO {α:Type} (d:Nat ->α ->α ->α) (a:Nat ->α) (f:Nat ->Nat ->α) (v:Nat ->α)
    (i j u k:Nat):α:=
 (Sit d a f v i j u (Nat.land k 511) (Nat.shiftRight k 9) []).headD (a 0)
end ProximityPrize.SubmissionBinaryLower

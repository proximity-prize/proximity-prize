set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
def iPR {α:Type} (d:Nat->α->α->α) (a:Nat->α)
    (f:Nat->Nat->α) (v:Nat->α) (i n g j o m u p q:Nat):
    Nat->Nat->List α->List α:=
 Nat.rec (motive:=fun _=>Nat->List α->List α) (fun _ c=>c)
  (fun _ e k c=>
   bif Nat.beq (Nat.land k 1) 0 then
    let x:=Nat.land (Nat.shiftRight k 1) n
    match c with
    | r::l::s=>e (Nat.shiftRight k g) (d x l r::s)
    | _=>[]
   else bif Nat.beq (Nat.land k 3) 1 then
    e (Nat.shiftRight k m) (a (Nat.land (Nat.shiftRight k 2) o)::c)
   else bif Nat.beq (Nat.land k 7) 3 then
    e (Nat.shiftRight k 25) (v (Nat.land (Nat.shiftRight k 3) 4194303)::c)
   else
    let h:=Nat.land (Nat.shiftRight k 3) p
    let b:=Nat.shiftRight k q
    let t:=Nat.shiftLeft (Nat.land b 1023) 2
    e (Nat.shiftRight b (Nat.add t 10))
      (f h (Nat.land (Nat.shiftRight b 10) (Nat.sub (Nat.shiftLeft 1 t) 1))::c))
def mjz {α:Type} (d:Nat->α->α->α) (a:Nat->α)
   (f:Nat->Nat->α) (v:Nat->α) (i j u n k:Nat) (b:List α):List α:=
 iPR d a f v i (Nat.sub (Nat.shiftLeft 1 i) 1) (Nat.add i 1)
  j (Nat.sub (Nat.shiftLeft 1 j) 1) (Nat.add j 2)
  u (Nat.sub (Nat.shiftLeft 1 u) 1) (Nat.add u 3) n k b
def IZ {α:Type} (d:Nat->α->α->α) (a:Nat->α) (f:Nat->Nat->α) (v:Nat->α)
  (i j u k:Nat):α:=
 (mjz d a f v i j u (Nat.land k 511) (Nat.shiftRight k 9) []).headD (a 0)

set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
namespace aaa.aeP.FixedTreeStream20
-- Demand a natural numeral before using the same payload at several projections.
def force{α:Type}(n:Nat)(f:Nat→α):α:=
 Nat.casesOn (Nat.add n 1) (f 0) f
def bits(n width:Nat):Nat:=Nat.mod n (Nat.shiftLeft 1 width)
def take(base width n:Nat):Nat×Nat:=
 force (Nat.add base (bits n width)) fun a=>(a,Nat.shiftRight n width)
abbrev State(α:Type):=Nat×List α
def push{α:Type}(f:Nat→α)(base width n:Nat)(s:List α):State α:=
 match take base width n with
 | (a,adu)=>(adu,f a :: s)
def fork{α:Type}(f:α→α→α)(n:Nat):List α→ State α
 | r :: l :: s=>(n,f l r :: s)
 | s=>(n,s)
def forkN{α:Type}(f:Nat→α→α→α)(base width n:Nat)(s:List α):State α:=
 match take base width n with
 | (a,adu)=>fork (f a) adu s
def scan{α:Type}(step:Nat→ List α→ State α):Nat→Nat→ List α→ List α
 | 0,_,s=>s
 | k+1,n,s=>
  force n fun m=>
   match step m s with
   | (adu,rows)=>scan step k adu rows
end aaa.aeP.FixedTreeStream20

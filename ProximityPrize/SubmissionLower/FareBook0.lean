import ProximityPrize.SubmissionLower.RouteFixed20
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace gal
def d4m(F:ℕ→Bounds):List Bool→ℕ→ℕ→Bool
 | [],n,x=>fSn F n x
 | _::_,0,_=>false
 | b::bs,n+1,x=>
  let a:=F x
  decide a.ready && (decide (a.l=0) ||
   (decide (a.gan (F a.l)∧a.gan (F a.r)) &&
    d4m F bs n (if b then a.r else a.l)))
theorem glue(F:ℕ→Bounds)(bs:List Bool)(n x:ℕ)
  (p:d4m F (bs ++ [false]) n x=true)
  (q:d4m F (bs ++ [true]) n x=true):
  d4m F bs n x=true:=by
 induction bs generalizing n x with
 | nil=>
  cases n with
  | zero=>simp[d4m] at p
  | succ n=>
   simp only[List.nil_append,d4m,fSn,Bool.false_eq_true,if_false,if_true,
    Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨⟨a,b⟩,c⟩
 | cons b bs ih=>
  cases n with
  | zero=>simp[d4m] at p
  | succ n=>
   simp only[List.cons_append,d4m,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
   refine⟨p.1,?_⟩
   rcases p.2 with h|⟨a,b⟩
   · exact Or.inl h
   rcases q.2 with h|⟨_,c⟩
   · exact Or.inl h
   exact Or.inr ⟨a,ih _ _ b c⟩
private theorem gao:d4m a9l [] 16 0=true :=Kq
private theorem gaI:d4m a9l [false] 16 9=true :=Kq
private theorem gaJ:d4m a9l [true] 16 9=true :=Kq
private theorem gaK:d4m a9l [] 16 9=true:=
 glue a9l [] 16 9 gaI gaJ
private theorem gaq:d4m a9l [false] 16 422=true :=Kq
private theorem gar:d4m a9l [true] 16 422=true :=Kq
private theorem gas:d4m a9l [] 16 422=true:=
 glue a9l [] 16 422 gaq gar
private theorem gav:d4m a9l [false,false,false] 16 605=true :=Kq
private theorem gaw:d4m a9l [false,false,true] 16 605=true :=Kq
private theorem gau:d4m a9l [false,false] 16 605=true:=
 glue a9l [false,false] 16 605 gav gaw
private theorem gay:d4m a9l [false,true,false] 16 605=true :=Kq
private theorem gaz:d4m a9l [false,true,true] 16 605=true :=Kq
private theorem gax:d4m a9l [false,true] 16 605=true:=
 glue a9l [false,true] 16 605 gay gaz
private theorem gat:d4m a9l [false] 16 605=true:=
 glue a9l [false] 16 605 gau gax
private theorem gaC:d4m a9l [true,false,false] 16 605=true :=Kq
private theorem gaD:d4m a9l [true,false,true] 16 605=true :=Kq
private theorem gaB:d4m a9l [true,false] 16 605=true:=
 glue a9l [true,false] 16 605 gaC gaD
private theorem gaF:d4m a9l [true,true,false] 16 605=true :=Kq
private theorem gaG:d4m a9l [true,true,true] 16 605=true :=Kq
private theorem gaE:d4m a9l [true,true] 16 605=true:=
 glue a9l [true,true] 16 605 gaF gaG
private theorem gaA:d4m a9l [true] 16 605=true:=
 glue a9l [true] 16 605 gaB gaE
private theorem gaH:d4m a9l [] 16 605=true:=
 glue a9l [] 16 605 gat gaA
end gal
open gal
theorem gam:aEj a9l:=
 ⟨gao,gaK,gas,gaH⟩
end ahk.Certificate.a9e.a9c

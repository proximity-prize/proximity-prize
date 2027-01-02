import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
set_option autoImplicit false
set_option maxHeartbeats 70000000
variable {k r e w a H c b v i p T u z L xT:ℤ}
lemma ufO(h:uba k r e w a H 0 c b v i p T u z L xT)
 (j:T<=0)(g:a-2*w+1<=k):
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i)/\(a<=1\/0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i))) \/
 ((0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w))/\(a<=1\/(0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)))) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1)/\(a<=1\/0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1))) \/
 (0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8)/\(a<=1\/0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8))) \/
 (0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16)/\(a<=1\/0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16))):=by
 by_cases f:a<=1
 ·rcases h.cfj with d|d|d|d|d|d|d
  ·omega
  ·omega
  ·exact .inl ⟨d,.inl f⟩
  ·exact .inr (.inl ⟨d,.inl f⟩)
  ·exact .inr (.inr (.inl ⟨d,.inl f⟩))
  ·exact .inr (.inr (.inr (.inl ⟨d,.inl f⟩)))
  ·exact .inr (.inr (.inr (.inr (⟨d,.inl f⟩))))
 rcases h.ucM with d|d|d|d|d|d|d|d
 ·omega
 ·omega
 ·contradiction
 ·exact .inl ⟨by omega,.inr d⟩
 ·exact .inr (.inl ⟨by omega,.inr d⟩)
 ·exact .inr (.inr (.inl ⟨by omega,.inr d⟩))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,.inr d⟩)))
 ·exact .inr (.inr (.inr (.inr (⟨by omega,.inr d⟩))))
end ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
end ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.bBq
open ProximityPrize.SubmissionBinaryLower.jZ.jY
abbrev Row:=List (Nat×Int)
abbrev NR:=List (Nat×Nat)×List (Nat×Nat)
abbrev PNM:=Nat×Nat×Nat
abbrev BS:=Nat×Nat×List Nat
def getI:List Int->Nat->Int
 | [],_=>0
 | x::_,0=>x
 | _::xs,n+1=>getI xs n
def evalR(env:List Int):Row->Int
 | []=>0
 | (v,c)::xs=>c*getI env v+evalR env xs
def evalPos(env:List Int):List (Nat×Nat)->Int
 | []=>0
 | (v,k)::xs=>(k:Int)*getI env v+evalPos env xs
def ade(env:List Int)(r:NR):Int:=
 evalPos env r.1-evalPos env r.2
def PK(env:List Int):List Row->Prop
 | []=>True
 | r::rs=>0<=evalR env r/\PK env rs
def abr(env:List Int):List NR->Prop
 | []=>True
 | r::rs=>0<=ade env r/\abr env rs
def bz8:Int->Nat
 | .ofNat n=>n
 | .negSucc n=>Nat.add n 1
def l1R:Row->Nat
 | []=>0
 | (_,c)::xs=>Nat.add (bz8 c) (l1R xs)
def aau(B:Int):Row->Int
 | []=>0
 | (v,c)::xs=>c*B^v+aau B xs
def bm2(sh:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | (v,k)::xs=>
  let t:=bm2 sh xs
  (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1,Nat.add k t.2)
def dHp(sh:Nat)(r:NR):PNM:=
 let p:=bm2 sh r.1
 let n:=bm2 sh r.2
 (p.1,n.1,Nat.add p.2 n.2)
def bdA(sh:Nat):List NR->List PNM
 | []=>[]
 | r::rs=>dHp sh r::bdA sh rs
def packRow(sh:Nat):Row->PNM
 | []=>(0,0,0)
 | (v, .ofNat k)::xs=>
  let t:=packRow sh xs
  (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1,t.2.1,Nat.add k t.2.2)
 | (v, .negSucc k)::xs=>
  let m:=Nat.add k 1
  let t:=packRow sh xs
  (t.1,Nat.add (Nat.shiftLeft m (Nat.mul v sh)) t.2.1,Nat.add m t.2.2)
def packRows(sh:Nat):List Row->List PNM
 | []=>[]
 | r::rs=>packRow sh r::packRows sh rs
def cTx(sh a:Nat)(c d:PNM)(v:Nat):PNM:=
  let b:=Nat.mul v sh
  let j:=Nat.land (Nat.shiftRight c.1 b) a
  let g:=Nat.land (Nat.shiftRight c.2.1 b) a
  let e:=Nat.add (Nat.sub j g) (Nat.sub g j)
  let k:=Nat.land (Nat.shiftRight d.1 b) a
  let h:=Nat.land (Nat.shiftRight d.2.1 b) a
  let f:=Nat.add (Nat.sub k h) (Nat.sub h k)
  (Nat.add (Nat.mul f c.1) (Nat.mul e d.1),
   Nat.add (Nat.mul f c.2.1) (Nat.mul e d.2.1),
   Nat.add (Nat.mul f c.2.2) (Nat.mul e d.2.2))
def eos(B:Nat)(t:PNM):Bool:=
 Nat.blt t.1 t.2.1 && Nat.ble (Nat.sub t.2.1 t.1) t.2.2 && Nat.blt (Nat.add t.2.2 t.2.2) B
def bpr:List PNM->Nat->PNM
 | [],_=>(0,0,0)
 | r::_,0=>r
 | _::rs,n+1=>bpr rs n
def avj:List (List (List NR))->Nat->List (List NR)
 | [],_=>[[]]
 | x::_,0=>x
 | _::xs,n+1=>avj xs n
def cVH(s:BS):BS:=
 if Nat.ble 24 s.2.1 then s
 else match s.2.2 with
  | []=>s
  | w' ::ws'=>(Nat.lor s.1 (Nat.shiftLeft w' s.2.1),Nat.add s.2.1 500,ws')
def bHl(s:BS)(k:Nat):BS:=
 (Nat.shiftRight s.1 k,Nat.sub s.2.1 k,s.2.2)
def cVi(u:Nat):Int:=
 if Nat.beq (Nat.land u 1) 0 then Int.ofNat (Nat.shiftRight u 1)
 else Int.negSucc (Nat.shiftRight u 1)
def er4(s0:BS):Int×BS:=
 let s:=cVH s0
 if Nat.beq (Nat.land s.1 1) 0 then
  (cVi (Nat.land (Nat.shiftRight s.1 1) 255),bHl s 9)
 else
  (cVi (Nat.land (Nat.shiftRight s.1 1) 262143),bHl s 19)
def bzo(sh d B:Nat)(c:List PNM)(e:PNM):Nat->BS->Option BS
 | 0,s=>if eos B e then some s else none
 | n+1,s0=>
  let s:=cVH s0
  if Nat.beq (Nat.land s.1 1) 0 then
   let b:=Nat.land (Nat.shiftRight s.1 1) 127
   let v:=Nat.land (Nat.shiftRight s.1 8) 31
   bzo sh d B c (cTx sh d e (bpr c b) v) n (bHl s 13)
  else
   let a:=Nat.land (Nat.shiftRight s.1 1) 127
   let b:=Nat.land (Nat.shiftRight s.1 8) 127
   let v:=Nat.land (Nat.shiftRight s.1 15) 31
   let f:=cTx sh d (bpr c a) (bpr c b) v
   bzo sh d B (f::c) f n (bHl s 20)
def dwb(sh:Nat)(f:List PNM->BS->Option BS)(a:List PNM):
  List (List NR)->BS->Option BS
 | [],s=>some s
 | br::brs,s=>
  match f (bdA sh br ++ a) s with
  | none=>none
  | some s'=>dwb sh f a brs s'
def dwP(sh:Nat)(f:List PNM->BS->Option BS)(a:List PNM):
  List (List Row)->BS->Option BS
 | [],s=>some s
 | br::brs,s=>
  match f (packRows sh br ++ a) s with
  | none=>none
  | some s'=>dwP sh f a brs s'
def aJV(sh c B:Nat)(b:List (List (List NR)))(a:Nat->Int->List (List Row)):
  Nat->List PNM->BS->Option BS
 | 0,_,_=>none
 | d+1,aiz,s0=>
  let s:=cVH s0
  let f:=Nat.land s.1 7
  if Nat.beq f 0 then
   let e:=Nat.land (Nat.shiftRight s.1 3) 63
   let h:=Nat.land (Nat.shiftRight s.1 9) 127
   bzo sh c B aiz (bpr aiz h) e (bHl s 16)
  else if Nat.beq f 1 then
   let g:=Nat.land (Nat.shiftRight s.1 3) 31
   dwb sh (aJV sh c B b a d) aiz (avj b g) (bHl s 8)
  else if Nat.beq f 2 then
   let v:=Nat.land (Nat.shiftRight s.1 3) 31
   let p:=er4 (bHl s 8)
   let j:=packRow sh [(0,p.1),(v,-1)]
   let l:=packRow sh [(0,Int.sub (Int.neg p.1) 1),(v,1)]
   match aJV sh c B b a d (j::aiz) p.2 with
   | none=>none
   | some s2=>aJV sh c B b a d (l::aiz) s2
  else if Nat.beq f 3 then
   let k:=Nat.land (Nat.shiftRight s.1 3) 15
   let p:=er4 (bHl s 7)
   dwP sh (aJV sh c B b a d) aiz (a k p.1) p.2
  else none
section Sound
def bsC(sh:Nat)(env:List Int)(t:PNM):Prop:=
 ∃ r:Row,0<=evalR env r/\((t.1:Int)-(t.2.1:Int))=aau (Nat.shiftLeft 1 sh:Int) r/\l1R r<=t.2.2
def bmi(sh:Nat)(env:List Int):List PNM->Prop
 | []=>True
 | t::ts=>bsC sh env t/\bmi sh env ts
private lemma wF(a b:Nat):Nat.add a b=a+b:=rfl
private lemma ux(a b:Nat):Nat.sub a b=a-b:=rfl
private lemma wK(a b:Nat):Nat.mul a b=a*b:=rfl
private lemma ua(a b:Nat):Nat.shiftLeft a b=a <<< b:=rfl
private lemma w8(c:Int):(bz8 c:Int)= |c| := by
 cases c with
 | ofNat n=>simp[bz8]
 | negSucc n=>
  simp only[bz8,wF]
  rw[Int.negSucc_eq,abs_neg,abs_of_nonneg (by positivity)]
  push_cast;rfl
private lemma wM(k m:Nat):(Nat.shiftLeft k m:Int)=(k:Int)*(2:Int)^m:=by
 rw[ua,Nat.shiftLeft_eq];push_cast;ring
private lemma wN(sh v:Nat):
  ((Nat.shiftLeft 1 sh:Nat):Int)^v=(2:Int)^(v*sh):=by
 rw[ua,Nat.shiftLeft_eq,one_mul];push_cast;rw[<- pow_mul,mul_comm]
private def wI:List (Nat×Nat)->Row
 | []=>[]
 | (v,k)::xs=>(v,(k:Int))::wI xs
private def wH:List (Nat×Nat)->Row
 | []=>[]
 | (v,k)::xs=>(v,-((k:Int)))::wH xs
private lemma uf(env:List Int): ∀ l,evalR env (wI l)=evalPos env l
 | []=>rfl
 | (v,k)::xs=>by simp only[wI,evalR,evalPos,uf env xs]
private lemma ue(env:List Int): ∀ l,evalR env (wH l)=-evalPos env l
 | []=>by simp[wH,evalR,evalPos]
 | (v,k)::xs=>by simp only[wH,evalR,evalPos,ue env xs];ring
private lemma uh(sh:Nat): ∀ l:List (Nat×Nat),
  ((bm2 sh l).1:Int)=aau (Nat.shiftLeft 1 sh:Int) (wI l)
 | []=>by simp[bm2,wI,aau]
 | (v,k)::xs=>by
  have a:=uh sh xs
  simp only[bm2,wI,aau,wF,wK]
  rw[Nat.cast_add,wM, <- wN,a]
private lemma uc(sh:Nat): ∀ l:List (Nat×Nat),
  -((bm2 sh l).1:Int)=aau (Nat.shiftLeft 1 sh:Int) (wH l)
 | []=>by simp[bm2,wH,aau]
 | (v,k)::xs=>by
  have a:=uc sh xs
  simp only[bm2,wH,aau,wF,wK]
  rw[Nat.cast_add,wM, <- wN];linarith only[a]
private lemma uj(sh:Nat): ∀ l:List (Nat×Nat),l1R (wI l)=(bm2 sh l).2
 | []=>rfl
 | (_,k)::xs=>by simp only[bm2,wI,l1R,bz8,wF,uj sh xs]
private lemma ug(sh:Nat): ∀ l:List (Nat×Nat),l1R (wH l)=(bm2 sh l).2
 | []=>rfl
 | (_,k)::xs=>by
  have b:=ug sh xs
  have a:bz8 (-(k:Int))=k:=by
   cases k with
   | zero=>rfl
   | succ m=>rfl
  simp only[bm2,wH,l1R,wF,a,b]
private lemma w3(env:List Int): ∀ r1 r2,evalR env (r1 ++ r2)=evalR env r1+evalR env r2
 | [],_=>by simp[evalR]
 | (v,c)::xs,r2=>by simp only[List.cons_append,evalR,w3 env xs r2];ring
private lemma w1(B:Int): ∀ r1 r2,aau B (r1 ++ r2)=aau B r1+aau B r2
 | [],_=>by simp[aau]
 | (v,c)::xs,r2=>by simp only[List.cons_append,aau,w1 B xs r2];ring
private lemma w7: ∀ r1 r2,l1R (r1 ++ r2)=l1R r1+l1R r2
 | [],_=>by simp[l1R]
 | (v,c)::xs,r2=>by simp only[List.cons_append,l1R,wF,w7 xs r2];omega
lemma ip6(sh:Nat)(env:List Int)(r:NR)(a:0<=ade env r):
  bsC sh env (dHp sh r):=by
 refine⟨wI r.1 ++ wH r.2, ?_, ?_, ?_⟩
 ·rw[w3,uf,ue];unfold ade at a;linarith only[a]
 ·simp only[dHp];rw[w1, <- uh, <- uc];ring
 ·simp only[dHp,wF];rw[w7,uj,ug]
lemma bFu(sh:Nat)(env:List Int): ∀ rs,abr env rs->bmi sh env (bdA sh rs)
 | [],_=>trivial
 | r::rs,⟨hr,hrs⟩ => ⟨ip6 sh env r hr,bFu sh env rs hrs⟩
private lemma w0(sh:Nat): ∀ r:Row,
  ((packRow sh r).1:Int)-((packRow sh r).2.1:Int)=aau (Nat.shiftLeft 1 sh:Int) r
 | []=>by simp[packRow,aau]
 | (v, .ofNat k)::xs=>by
  have a:=w0 sh xs
  simp only[packRow,aau,wF,wK]
  rw[Nat.cast_add,wM, <- wN,Int.ofNat_eq_natCast]
  linarith only[a]
 | (v, .negSucc k)::xs=>by
  have a:=w0 sh xs
  simp only[packRow,aau,wF,wK]
  rw[Nat.cast_add,wM, <- wN]
  have b:(Int.negSucc k:Int)=-((k+1:Nat):Int):=by
   rw[Int.negSucc_eq];push_cast;ring
  rw[b];linarith only[a]
private lemma w9(sh:Nat): ∀ r:Row,l1R r=(packRow sh r).2.2
 | []=>rfl
 | (_, .ofNat k)::xs=>by simp only[packRow,l1R,bz8,wF,w9 sh xs]
 | (_, .negSucc k)::xs=>by simp only[packRow,l1R,bz8,wF,w9 sh xs]
lemma cbq(sh:Nat)(env:List Int)(r:Row)(a:0<=evalR env r):
  bsC sh env (packRow sh r):=
 ⟨r,a,w0 sh r,le_of_eq (w9 sh r)⟩
lemma fEx(sh:Nat)(env:List Int): ∀ rs,PK env rs->bmi sh env (packRows sh rs)
 | [],_=>trivial
 | r::rs,⟨hr,hrs⟩ => ⟨cbq sh env r hr,fEx sh env rs hrs⟩
private def wG(a:Nat):Row->Row
 | []=>[]
 | (v,c)::xs=>(v,(a:Int)*c)::wG a xs
private lemma wX(env:List Int)(a:Nat): ∀ r,evalR env (wG a r)=(a:Int)*evalR env r
 | []=>by simp[wG,evalR]
 | (v,c)::xs=>by simp only[wG,evalR,wX env a xs];ring
private lemma wW(B:Int)(a:Nat): ∀ r,aau B (wG a r)=(a:Int)*aau B r
 | []=>by simp[wG,aau]
 | (v,c)::xs=>by simp only[wG,aau,wW B a xs];ring
private lemma wZ(a:Nat): ∀ r,l1R (wG a r)=a*l1R r
 | []=>by simp[wG,l1R]
 | (v,c)::xs=>by
  simp only[wG,l1R,wF,wZ a xs]
  have h1:bz8 ((a:Int)*c)=a*bz8 c:=by
   zify;rw[w8,w8,abs_mul,abs_of_nonneg (Int.natCast_nonneg a)]
  rw[h1];ring
private lemma uk(sh:Nat)(env:List Int)(c d:PNM)(a b:Nat)
    (h1:bsC sh env c)(h2:bsC sh env d):
    bsC sh env (Nat.add (Nat.mul b c.1) (Nat.mul a d.1),
      Nat.add (Nat.mul b c.2.1) (Nat.mul a d.2.1),
      Nat.add (Nat.mul b c.2.2) (Nat.mul a d.2.2)):=by
  rcases h1 with ⟨l,g,e,j⟩
  rcases h2 with ⟨m,h,f,k⟩
  refine⟨wG b l ++ wG a m, ?_, ?_, ?_⟩
  · rw[w3,wX,wX]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) g) (mul_nonneg (Int.natCast_nonneg _) h)
  · rw[w1,wW,wW, <- e, <- f]
    simp only[wF,wK];push_cast;ring
  · rw[w7,wZ,wZ]
    simp only[wF,wK]
    exact Nat.add_le_add (Nat.mul_le_mul_left b j) (Nat.mul_le_mul_left a k)
lemma fGa(sh a:Nat)(env:List Int)(b c:PNM)(v:Nat)
  (h1:bsC sh env b)(h2:bsC sh env c):
  bsC sh env (cTx sh a b c v):=
 uk sh env b c _ _ h1 h2
private def wE:Row->Int
 | []=>0
 | (0,c)::xs=>c+wE xs
 | (_+1,_)::xs=>wE xs
private def wD:Row->Row
 | []=>[]
 | (0,_)::xs=>wD xs
 | (v+1,c)::xs=>(v,c)::wD xs
private def wJ:Row->Nat
 | []=>0
 | (v,_)::xs=>max v (wJ xs)
private lemma wP(B:Int): ∀ r,aau B r=wE r+B*aau B (wD r)
 | []=>by simp[aau,wE,wD]
 | (0,c)::xs=>by simp only[aau,wE,wD,pow_zero,mul_one,wP B xs];ring
 | (v+1,c)::xs=>by simp only[aau,wE,wD,pow_succ',wP B xs];ring
private lemma wQ(env:List Int): ∀ r,evalR env r=wE r*getI env 0+evalR env.tail (wD r)
 | []=>by simp[evalR,wE,wD]
 | (0,c)::xs=>by simp only[evalR,wE,wD,wQ env xs];ring
 | (v+1,c)::xs=>by
  have a:getI env (v+1)=getI env.tail v:=by cases env<;>rfl
  simp only[evalR,wE,wD,a,wQ env xs];ring
private lemma w4: ∀ r, |wE r| + (l1R (wD r):Int)<=(l1R r:Int)
 | []=>by simp[wE,wD,l1R]
 | (0,c)::xs=>by
  simp only[wE,wD,l1R,wF]
  have h1:=w4 xs
  have a: |c+wE xs| <= |c| + |wE xs| := abs_add_le c (wE xs)
  rw[Nat.cast_add,w8];linarith only[h1,a]
 | (v+1,c)::xs=>by
  simp only[wE,wD,l1R,wF]
  have h1:=w4 xs
  rw[Nat.cast_add,Nat.cast_add];linarith only[h1]
private lemma wY: ∀ r k,wJ r<=k+1->wJ (wD r)<=k
 | [],_,_=>Nat.zero_le _
 | (0,_)::xs,k,h=>wY xs k (le_trans (le_max_right _ _) h)
 | (v+1,_)::xs,k,h=>by
  simp only[wD,wJ] at h ⊢
  exact max_le (Nat.le_of_succ_le_succ (le_trans (le_max_left _ _) h))
   (wY xs k (le_trans (le_max_right _ _) h))
private lemma ud: ∀ r,wJ r=0->wD r=[]
 | [],_=>rfl
 | (0,_)::xs,h=>ud xs (by simp[wJ] at h;exact h)
 | (v+1,_)::_,h=>by simp[wJ] at h
private lemma ub(B:Int)(g:0 < B):
    ∀ (k:Nat)(r:Row)(env:List Int),wJ r<=k->(l1R r:Int) < B->aau B r=0->evalR env r=0
  | 0,r,env,hmv,_,hzb=>by
    have n:wD r=[]:=ud r (Nat.eq_zero_of_le_zero hmv)
    rw[wP B r,n,aau,mul_zero,add_zero] at hzb
    rw[wQ env r,n,evalR,hzb,zero_mul,add_zero]
  | k+1,r,env,hmv,hl1,hzb=>by
    rw[wP B r] at hzb
    have b:=w4 r
    have c: |wE r| < B:=by linarith only[b,hl1,Int.natCast_nonneg (l1R (wD r))]
    have a:wE r=0:=by
      have e:B∣wE r:=⟨-aau B (wD r),by linarith only[hzb]⟩
      rcases e with ⟨q,j⟩
      by_cases f:q=0
      ·rw[f,mul_zero] at j;exact j
      · have l:1 <= |q| := Int.one_le_abs f
        have h: |wE r| = B * |q| := by rw[j,abs_mul,abs_of_pos g]
        nlinarith only[c,l,h,g]
    rw[a,zero_add] at hzb
    have m:aau B (wD r)=0:=(mul_eq_zero.mp hzb).resolve_left (ne_of_gt g)
    have d:(l1R (wD r):Int) < B:=by linarith only[b,hl1,abs_nonneg (wE r)]
    have o:=ub B g k (wD r) env.tail (wY r k hmv) d m
    rw[wQ env r,a,zero_mul,zero_add,o]
lemma ib6(sh:Nat)(env:List Int)(h0:getI env 0=1)(t:PNM)
  (k:bsC sh env t)(g:eos (Nat.shiftLeft 1 sh) t=true):False:=by
 unfold eos at g
 simp only[Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq,ux,wF] at g
 obtain⟨⟨hPN,hleM⟩,h2MB⟩ := g
 rcases k with ⟨r,m,j,n⟩
 set B:=Nat.shiftLeft 1 sh
 have a:(0:Int) < (B:Int):=by
  have:0 < B:=by dsimp only[B];rw[ua,Nat.shiftLeft_eq,one_mul];positivity
  exact_mod_cast this
 set C:=t.2.1-t.1
 have f:0 < C:=Nat.sub_pos_of_lt hPN
 have c:(C:Int)=(t.2.1:Int)-(t.1:Int):=by dsimp only[C];omega
 set b:Row:=(0,(C:Int))::r
 have h:aau (B:Int) b=0:=by
  simp only[b,aau,pow_zero,mul_one, <- j,c];ring
 have e:(l1R b:Int) < (B:Int):=by
  simp only[b,l1R,bz8,wF,Nat.cast_add]
  have l:C<=t.2.2:=Nat.le_of_ble_eq_true hleM
  omega
 have d:=ub (B:Int) a (wJ b) b env (le_refl _) e h
 simp only[b,evalR,h0,mul_one] at d
 omega
lemma cP7(sh:Nat)(env:List Int): ∀ (aiz:List PNM)(i:Nat),bmi sh env aiz->bsC sh env (bpr aiz i)
 | [],_,_=>⟨[],by simp[evalR],by simp[bpr,aau],Nat.zero_le _⟩
 | r::_,0,⟨hr,_⟩ => hr
 | _::rs,i+1,⟨_,hrs⟩ => cP7 sh env rs i hrs
lemma caS(sh:Nat)(env:List Int): ∀ (a b:List PNM),bmi sh env a->bmi sh env b->bmi sh env (a ++ b)
 | [],_,_,hb=>hb
 | _::as,b,⟨ha,has⟩,hb=>⟨ha,caS sh env as b has hb⟩
lemma cbf(sh c:Nat)(env:List Int)(h0:getI env 0=1):
    ∀ (n:Nat)(aiz:List PNM)(acc:PNM)(s:BS),
      bmi sh env aiz->bsC sh env acc->(bzo sh c (Nat.shiftLeft 1 sh) aiz acc n s).isSome=true->False
  | 0,_,acc,_,_,hacc,hok=>by
    simp only[bzo] at hok
    split at hok
    ·exact ib6 sh env h0 acc hacc ‹_›
    ·simp at hok
  | n+1,aiz,acc,s0,hpool,hacc,hok=>by
    simp only[bzo] at hok
    split at hok
    · exact cbf sh c env h0 n aiz _ _ hpool
        (fGa sh c env acc _ _ hacc (cP7 sh env aiz _ hpool)) hok
    · set s:=cVH s0
      set a:=Nat.land (Nat.shiftRight s.1 1) 127
      set b:=Nat.land (Nat.shiftRight s.1 8) 127
      set v:=Nat.land (Nat.shiftRight s.1 15) 31
      have d:=fGa sh c env (bpr aiz a) (bpr aiz b) v
        (cP7 sh env aiz a hpool) (cP7 sh env aiz b hpool)
      exact cbf sh c env h0 n (cTx sh c (bpr aiz a) (bpr aiz b) v::aiz)
        (cTx sh c (bpr aiz a) (bpr aiz b) v) (bHl s 20) ⟨d,hpool⟩ d hok
lemma fAj(sh:Nat)(env:List Int)
  (f:List PNM->BS->Option BS)
  (d: ∀ a s,bmi sh env a->(f a s).isSome=true->False)
  (a:List PNM)(b:bmi sh env a):
  ∀ (brs:List (List NR))(s:BS),
   (∃ br∈brs,abr env br)->(dwb sh f a brs s).isSome=true->False
 | [],_,⟨_,hmem,_⟩,_=>nomatch hmem
 | br::brs',s,⟨br0,hmem,hbr0⟩,hok=>by
  simp only[dwb] at hok
  cases hm:f (bdA sh br ++ a) s with
  | none=>rw[hm] at hok;simp at hok
  | some s' =>
   rw[hm] at hok
   rcases List.mem_cons.mp hmem with rfl | c
   ·exact d (bdA sh br0 ++ a) s (caS sh env _ a (bFu sh env br0 hbr0) b) (by rw[hm];rfl)
   ·exact fAj sh env f d a b brs' s' ⟨br0,c,hbr0⟩ hok
lemma fAq(sh:Nat)(env:List Int)
  (f:List PNM->BS->Option BS)
  (d: ∀ a s,bmi sh env a->(f a s).isSome=true->False)
  (a:List PNM)(b:bmi sh env a):
  ∀ (brs:List (List Row))(s:BS),
   (∃ br∈brs,PK env br)->(dwP sh f a brs s).isSome=true->False
 | [],_,⟨_,hmem,_⟩,_=>nomatch hmem
 | br::brs',s,⟨br0,hmem,hbr0⟩,hok=>by
  simp only[dwP] at hok
  cases hm:f (packRows sh br ++ a) s with
  | none=>rw[hm] at hok;simp at hok
  | some s' =>
   rw[hm] at hok
   rcases List.mem_cons.mp hmem with rfl | c
   ·exact d (packRows sh br0 ++ a) s (caS sh env _ a (fEx sh env br0 hbr0) b) (by rw[hm];rfl)
   ·exact fAq sh env f d a b brs' s' ⟨br0,c,hbr0⟩ hok
lemma aWC(sh c:Nat)(env:List Int)(h0:getI env 0=1)
    (b:List (List (List NR)))
    (e: ∀ did, ∃ br∈avj b did,abr env br)
    (a:Nat->Int->List (List Row))
    (f: ∀ k val, ∃ br∈a k val,PK env br):
    ∀ (d:Nat)(aiz:List PNM)(s:BS),
      bmi sh env aiz->(aJV sh c (Nat.shiftLeft 1 sh) b a d aiz s).isSome=true->False
  | 0,_,_,_,hok=>by simp[aJV] at hok
  | d+1,aiz,s0,hpool,hok=>by
    simp only[aJV] at hok
    split_ifs at hok with g h j l
    ·exact cbf sh c env h0 _ aiz _ _ hpool (cP7 sh env aiz _ hpool) hok
    · exact fAj sh env (aJV sh c (Nat.shiftLeft 1 sh) b a d)
        (fun p s n m=>aWC sh c env h0 b e a f d p s n m)
        aiz hpool (avj b _) _ (e _) hok
    · set s:=cVH s0
      set v:=Nat.land (Nat.shiftRight s.1 3) 31
      set p:=er4 (bHl s 8)
      cases hm:aJV sh c (Nat.shiftLeft 1 sh) b a d (packRow sh [(0,p.1),(v,-1)]::aiz) p.2 with
      | none=>rw[hm] at hok;simp at hok
      | some s2=>
        rw[hm] at hok
        rcases le_or_gt (getI env v) p.1 with q | o
        · apply aWC sh c env h0 b e a f d (packRow sh [(0,p.1),(v,-1)]::aiz) p.2
          ·refine⟨cbq sh env _ ?_,hpool⟩;dsimp only[evalR];rw[h0];omega
          ·rw[hm];rfl
        · apply aWC sh c env h0 b e a f d (packRow sh [(0,Int.sub (Int.neg p.1) 1),(v,1)]::aiz) s2
          · refine⟨cbq sh env _ ?_,hpool⟩
            dsimp only[evalR];rw[h0]
            have:Int.sub (Int.neg p.1) 1=-p.1-1:=rfl
            rw[this];omega
          ·exact hok
    · exact fAq sh env (aJV sh c (Nat.shiftLeft 1 sh) b a d)
        (fun p s n m=>aWC sh c env h0 b e a f d p s n m)
        aiz hpool (a _ _) _ (f _ _) hok
    ·simp at hok
end Sound
def bhK(d:jA)(C:Int)(f:Bool):Row:=[
 (0,-1),(1,-d.k),(2,-d.r),(3,-(d.e+if f then 0 else d.j)),(4,-d.w),
 (7,-d.g),(8,-d.c),(9,-(d.b-d.n)),(10,-d.v),(11,-d.n),(12,-d.p),
 (13,-(d.t+2*d.a)),(14,d.r+d.w+2*d.a),(15,-d.z),(16,-d.l),
 (17,-d.x),(18,-d.s),(19,-d.a),(21,-C)
]
lemma dui(d:jA)(C:Int)(f:Bool)
  (k r e w a H G c b v i p T u z L g h M j R:Int):
  evalR [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,h,a-a % 2,M,j,R] (bhK d C f)=
  -(d.MS k r e w a G c b v i p T u z L g h (if f then 0 else e)+C*j)-1:=by
 unfold bhK
 cases f<;>dsimp[evalR,getI,jA.MS,jA.val]<;>ring
def ccb(a:Nat)(b:Bool):List NR:=
 if b then [([(6,1)],[(0,a)]),([(0,a)],[(6,1)])] else [([(6,1)],[(0,a)])]
def cb5:List NR:=[([(2,1)],[(3,1)]),([(14,1)],[]),([(0,1)],[(14,1)]),([(13,1)],[(14,2)]),([(0,1)],[(10,1),(14,1)]),([(5,1)],[(10,1),(14,3)]),([(1,1),(11,1)],[(14,1)]),([(2,1),(11,1)],[(14,2)]),([(2,1),(11,1)],[(3,1),(14,1)]),([(19,1)],[]),([(5,1)],[(19,1)]),([(0,1),(19,1)],[(5,1)]),([(6,1),(8,1)],[(7,1)]),([(0,170),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)]),([(8,1)],[]),([(15,1)],[]),([(6,1),(16,1)],[]),([(11,1)],[(9,1)]),([(10,1)],[]),([(11,1)],[]),([(1,2),(11,3)],[(4,1),(9,1),(10,4)]),([(0,1)],[(3,1)]),([(6,2),(17,1)],[]),([(3,1)],[]),([(0,1)],[(10,1),(11,1)]),([(13,1)],[]),([(9,1)],[]),([(12,1)],[]),([(2,1)],[]),([(0,1),(2,2),(11,1)],[(5,1)]),([(5,1)],[]),([(0,34),(4,4),(11,31),(12,1)],[(1,8),(3,1),(5,1)]),([(1,4),(2,1),(11,6)],[(4,2)]),([(1,1),(11,1)],[]),([(2,2),(11,2)],[(19,1)]),([(6,1)],[(0,16)])]
def dL2:List NR:=[([(7,1)],[]),([],[(7,1)]),([(0,1)],[(3,1),(10,1),(11,1)]),([(2,1)],[(3,1),(10,2),(14,2)]),([(2,1),(11,1)],[(3,1),(4,1),(10,2)]),([(1,1),(11,1)],[(10,2)]),([(1,1),(4,1),(11,1)],[]),([(5,1),(11,2)],[(4,2)])]
def dyP:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(2,1)],[(4,1)]),([(1,2),(2,1),(11,4)],[(3,1),(4,2),(9,1),(10,4)]),([(2,1)],[(7,1)]),([(2,1)],[(3,1),(6,1)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def dwa:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(2,2),(11,3)],[(4,3),(10,4)]),([(2,1)],[(10,2)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,1),(16,1)],[(20,1)]),([(6,2),(17,1)],[(20,1)]),([(6,1),(16,1)],[(22,1)]),([(6,2),(17,1)],[(22,1)])]
def dxS:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(4,1)],[(0,1),(2,1)]),([(2,1),(4,1)],[(5,1),(7,2)]),([(5,1),(7,2)],[(2,1),(4,1)]),([(2,2),(11,1)],[(4,1),(10,4)]),([(0,2),(2,4),(7,4),(11,5)],[(3,2),(4,5)]),([(2,6),(11,3)],[(3,1),(5,3),(7,4)]),([(1,2),(5,1),(11,4)],[(3,1),(4,1),(9,2),(10,4)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def bOS:List (List NR):=[
 [([],[(10,1)])],
 [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,1)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def dwG:List (List NR):=[
 [([],[(10,1)])],
 [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)]),([(3,1)],[]),([],[(3,1)]),([],[(4,1)])]
]
def dwF:List (List NR):=[
 [([],[(10,1)])],
 [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def bmC:List (List NR):=[
 [([],[(14,1)])],
 [([(14,1)],[(0,1)]),([(13,1)],[(0,2)]),([(5,1)],[(0,3)]),([(2,1),(11,1)],[(0,2)]),([(1,1),(11,1)],[(0,1)])]
]
def bn5:List (List NR):=[
 [([],[(13,1)])],
 [([(13,1)],[(0,2)]),([],[(10,1)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])]
]
def bmB:List (List NR):=[
 [([],[(13,1)])],
 [([(13,1)],[(0,2)]),([(0,28),(4,20),(12,1),(13,4)],[(1,40),(3,5),(5,5),(11,48),(14,10)])]
]
def dLM:List (List NR):=[
 [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
 [([],[(13,1)]),([(5,1)],[(1,1),(4,2)])],
 [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,5)])],
 [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,5),(4,60)])],
 [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,5),(5,30)])],
 [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,46),(5,80),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,100)])],
 [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,36),(5,70),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,80)])]
]
def dLK:List (List NR):=[
 [([(4,1)],[])],
 [([],[(0,1),(4,1)]),([(1,1),(4,1)],[(10,1)])]
]
def dzz:List (List NR):=[
 [([(0,33),(4,4),(11,31)],[(1,8),(3,1),(5,1)])],
 [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
 [([(0,104),(2,40),(4,20),(11,93),(12,3)],[(1,40),(3,5),(5,15)])]
]
def bzi:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)])],
 [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)])],
 [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)])],
 [([(7,1)],[(6,4)]),([(8,1)],[(6,4)])]
]
def cAf:List (List NR):=[
 [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
 [([],[(13,1)]),([(2,2),(3,1)],[(4,1),(5,1)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
 [([],[(13,1)]),([(3,3),(10,1)],[(0,2),(11,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])],
 [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
 [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def cAg:List (List NR):=[
 [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
 [([(0,1)],[(5,1)])],
 [([],[(13,1)]),([(5,1)],[(0,2)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,41),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
 [([],[(13,1)]),([(5,1)],[(0,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,21),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def cxo:List (List NR):=[
 [([(13,1)],[(0,2)])],
 [([(11,1)],[(0,1)])],
 [([(0,1)],[(5,1)])],
 [([(3,1)],[]),([],[(3,1)])],
 [([(2,2)],[(4,1),(5,1)])],
 [([(0,152),(2,90),(12,4)],[(1,80),(4,5),(5,40)])]
]
def dzB:List (List NR):=[
 [([(13,1)],[(0,2)])],
 [([(5,1)],[(1,1),(4,2)])],
 [([],[(3,1)])],
 [([(2,2)],[(5,1)])]
]
def dzC:List (List NR):=[
 [([(13,1)],[(0,2)])],
 [([(5,1)],[(1,1),(4,2)])],
 [([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
 [([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,76),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
 [([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
 [([(0,456),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
 [([(0,892),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def dLN:List (List NR):=[
 [([(13,1)],[(0,2)])],
 [([(5,1)],[(1,1),(4,2)])],
 [([(0,1)],[(5,1)])],
 [([(0,66),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
 [([(0,66),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,66),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
 [([(0,66),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
 [([(0,396),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
 [([(0,772),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def cTu:List (List NR):=[
 [([(2,1),(11,1)],[(7,2)])],
 [([(2,1),(4,1)],[(5,1),(7,2)])]
]
def cvw:List (List NR):=[
 [([(2,4),(6,1)],[(1,4),(4,4)])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)])]
]
def cuJ:List (List NR):=[
 [([(1,1),(4,1)],[(2,1)])],
 [([(1,1),(4,2)],[(5,1),(7,2)])],
 [([(1,2),(4,2),(11,1)],[(2,1),(7,2)])]
]
def cew:List (List NR):=[
 [([(2,4),(6,1)],[(0,1),(1,4),(4,4)])],
 [([(1,4),(4,4)],[(0,1),(2,4),(6,1)])],
 [([(17,1)],[])],
 [([(7,1)],[(6,2)])]
]
def cRE:List (List NR):=[
 [([(2,4),(4,4),(20,1)],[(5,4),(7,8)])],
 [([(2,2),(11,2),(20,1)],[(7,4)])]
]
def cQC:List (List NR):=[
 [([(7,4)],[(6,1),(20,1)])],
 [([(16,1)],[(7,4)]),([(20,1)],[(7,4)])]
]
def d_nearNu2:List (List NR):=[
 [([(2,4),(4,4),(22,1)],[(5,4),(7,8)])],
 [([(2,2),(11,2),(22,1)],[(7,4)])]
]
def eo9:List (List NR):=[
 [([(7,4)],[(6,1),(22,1)])],
 [([(16,1)],[(7,4)]),([(22,1)],[(7,4)])]
]
def b4k:List (List NR):=[
 [([(6,2)],[(0,1),(7,1)])],
 [([(7,1)],[(0,1),(6,2)])],
 [([(2,4),(6,9)],[(1,4),(4,4)])],
 [([(1,4),(4,4)],[(2,4),(6,10)]),([(2,4),(6,10)],[(1,4),(4,4)]),([(16,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,11)])]
]
def b4l:List (List NR):=[
 [([(6,3)],[(0,1),(7,1)])],
 [([(7,1)],[(0,1),(6,3)])],
 [([(2,4),(6,15)],[(1,4),(4,4)])],
 [([(1,4),(4,4)],[(2,4),(6,16)]),([(2,4),(6,16)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,17)])]
]
def bFD:List (List NR):=[
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,3),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,2),(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(2,4),(6,6),(21,1)],[(1,4),(4,4)])]
]
def cbL:List (List NR):=[
 [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(2,4),(6,6),(21,1)],[(1,4),(4,4)])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def csz:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,4),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,6)])],
 [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,2),(21,1)],[(22,2)])]
]
def bl8:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(6,4),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,6)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(16,1)],[]),([(6,4),(18,1)],[]),([(6,3),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
 [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
 [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])]
]
def bFC:List (List NR):=[
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,4),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,4),(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])]
]
def cbK:List (List NR):=[
 [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def csy:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,2),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[(6,3)])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,15)])],
 [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,4),(21,1)],[(22,2)])]
]
def bl7:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(21,1)],[(6,3)])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(6,2),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,6)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(16,1)],[]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
 [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])],
 [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])],
 [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])]
]
def bFq:List (List NR):=[
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
 [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])]
]
def cbt:List (List NR):=[
 [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(21,1)],[])],
 [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(21,1)],[])]
]
def crN:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[])],
 [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(21,1)],[])]
]
def bl1:List (List NR):=[
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
 [([],[(0,1)])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(21,1)],[])],
 [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(21,1)],[])],
 [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(21,1)],[])],
 [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(21,1)],[])],
 [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(21,1)],[])]
]
def byY(sel:Gj.KO):List (List NR):=
 match sel with | .psi=>bFD | .aux=>bFC | .skip=>bFq
def b0m(sel:Gj.KO):List (List NR):=
 match sel with | .psi=>cbL | .aux=>cbK | .skip=>cbt
def ct9(sel:Gj.KO):List (List NR):=
 match sel with | .psi=>csz | .aux=>csy | .skip=>crN
def bhO(sel:Gj.KO):List (List NR):=
 match sel with | .psi=>bl8 | .aux=>bl7 | .skip=>bl1
def en1(sel:Gj.KO):List (List (List NR)):=
 [dwG,bmC,bn5,bmB,dLM,dLK,dzz,dzB,dzC,dLN,byY sel]
def bcy(sel:Gj.KO):List (List (List NR)):=
 [bOS,bmC,bn5,bmB,bzi,cTu,cvw,b0m sel,cuJ,cew]
def a8K(sel:Gj.KO):List (List (List NR)):=
 [dwF,bmC,bn5,bmB,bzi,cRE,cQC,ct9 sel,d_nearNu2,eo9]
def bl9(sel:Gj.KO):List (List (List NR)):=
 [bOS,bmC,bn5,bmB,bzi,cAf,cAg,cxo,bhO sel,b4k,b4l]
def bOE(c b:Bool)(k:Nat)(a:Int):List (List Row):=
 match k with
 | 0=>[[[(0,2*a),(2,-1),(3,1)]],[[(0,-2*(a+1)),(2,1),(3,-1)]]]
 | 1=>[[[(0,4*a),(13,-1),(14,2)]],[[(0,-4*(a+1)),(13,1),(14,-2)]]]
 | 2=>[[[(0,16*a),(6,-1)]],[[(0,-16*(a+1)),(6,1)]]]
 | 3=>[[[(0,2*a),(19,-1)]],[[(0,-2*(a+1)),(19,1)]]]
 | 4=>if c then [[[(1,-4),(2,4),(4,-4),(6,a)]],[[(1,4),(2,-4),(4,4),(6,-(a+1))]]] else [[]]
 | 5=>[[[(0,4*a),(1,-1),(2,1),(4,-1)]],[[(0,-4*(a+1)),(1,1),(2,-1),(4,1)]]]
 | 6=>[[[(0,2*a),(1,-1),(3,1),(4,-1)]],[[(0,-2*(a+1)),(1,1),(3,-1),(4,1)]]]
 | 7=>if b then [[[(0,4*a),(2,1),(3,-2),(4,-1),(5,1)]],[[(0,-4*(a+1)),(2,-1),(3,2),(4,1),(5,-1)]]] else [[]]
 | 8=>[[[(0,2*a),(2,-3),(3,1),(7,2)]],[[(0,-2*(a+1)),(2,3),(3,-1),(7,-2)]]]
 | 9=>if b then [[[(0,4*a),(1,-1),(3,-2),(5,-1)]],[[(0,-4*(a+1)),(1,1),(3,2),(5,1)]]] else [[]]
 | 10=>if b then [[[(0,2*a),(2,2),(3,-3),(4,-1),(5,1)]],[[(0,-2*(a+1)),(2,-2),(3,3),(4,1),(5,-1)]]] else [[]]
 | 11=>[[[(0,2*a),(2,-1),(3,1),(7,1)]],[[(0,-2*(a+1)),(2,1),(3,-1),(7,-1)]]]
 | 12=>[[[(0,16*a),(7,-1)]],[[(0,-16*(a+1)),(7,1)]]]
 | _=>[[]]
def cRz(sh:Nat)(b:List (List (List NR)))(a:Nat->Int->List (List Row))
  (g:Row)(c:List NR)(h:Nat)(d:Bool)(j:List Nat):Bool:=
 let B:=Nat.shiftLeft 1 sh
 let e:=Nat.sub B 1
 let f:=packRow sh g::(bdA sh c ++ bdA sh (ccb h d ++ cb5))
 (aJV sh e B b a 48 f (0,0,j)).isSome
def fBx(sel:Gj.KO)(g c f e:Nat)(b:Nat)(a:Bool)(d:jA)(C:Int)
  (l h k j:List Nat):Bool:=
 cRz g (en1 sel) (bOE true false) (bhK d C true) dL2 b a l &&
 cRz c (bcy sel) (bOE true false) (bhK d C false) dyP b a h &&
 cRz f (a8K sel) (bOE false false) (bhK d C false) dwa b a k &&
 cRz e (bl9 sel) (bOE true true) (bhK d C false) dxS b a j
section aW2
private lemma m0{α:Type}{a:α}{l:List α}:a∈a::l:= .head _
private lemma mt{α:Type}{a b:α}{l:List α}(h:a∈l):a∈b::l:= .tail _ h
private lemma wL(env:List Int): ∀ (a b:List NR),abr env a->abr env b->abr env (a ++ b)
 | [],_,_,hb=>hb
 | _::as,b,⟨ha,has⟩,hb=>⟨ha,wL env as b has hb⟩
private lemma wO{k r e w a H G c b v i p T u z L d j M l R:Int}
    (h:uba k r e w a H G c b v i p T u z L d):
    abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,j,a-a % 2,M,l,R] cb5:=by
  obtain⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR,lW,qG,DW⟩,BO,Gh,Cl,mD,lO,sU,tV,lJ,BT,My,HM,GD,NN,h27,NK,EB,Ki,OQ,Si,MD⟩ := h.udq
  have f:=h.bGs;have g:=h.q.hH
  dsimp only[cb5,abr,ade,evalPos,getI]
  exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩
private lemma wV{k r e w a H G c b v i p T u z L j l M m R P:Int}{g:Nat}{d:Bool}
    (f:ubJ P H)(h:if d then P=(g:Int)/\P≠2048 else (g:Int)<=P):
    abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,j,l,a-a % 2,M,m,R] (ccb g d):=by
  unfold ccb ubJ at *
  cases d
  · simp only[Bool.false_eq_true, ↓reduceIte] at *;dsimp only[abr,ade,evalPos,getI]
    split at f<;>exact⟨by omega,trivial⟩
  · simp only[↓reduceIte] at *;dsimp only[abr,ade,evalPos,getI]
    rw[if_neg h.2] at f
    exact⟨by omega,by omega,trivial⟩
private lemma wT{k r e w a H G c b v i p T u z L y B M C R:Int}{g d:Bool}
    (h:uba k r e w a H G c b v i p T u z L y)
    (s:g=true->H∣4*(k-r+w))
    (t:4∣k-r+w)
    (m:d=true->w=2*G+a-r)
    (x:Nat)(f:Int):
    ∃ br∈bOE g d x f,
      PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,y,B,a-a % 2,M,C,R] br:=by
  have hH:0 < H:=by have:=h.q.hH;omega
  have A:2∣r-e:=by have:=h.q.hp;omega
  have o:16∣G:=dvd_trans h.hd h.hg
  match x with
  | 0=>
    rcases h.avm f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 1=>
    rcases h.cAc f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 2=>
    rcases h.bIY f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 3=>
    rcases a2L a f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 4=>
    cases g
    ·exact⟨[],m0,trivial⟩
    · rcases ubV (s rfl) hH f with j | l
      ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by linarith only[j],trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by linarith only[l],trivial⟩⟩
  | 5=>
    rcases ubV t (by decide:(0:Int) < 4) f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 6=>
    have hd:2∣k+w-e:=by omega
    rcases ubV hd (by decide:(0:Int) < 2) f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 7=>
    cases d
    ·exact⟨[],m0,trivial⟩
    · have n:=m rfl
      have hd:4∣w-r-a+2*e:=by omega
      rcases ubV hd (by decide:(0:Int) < 4) f with j | l
      ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 8=>
    have hd:2∣3*r-2*G-e:=by omega
    rcases ubV hd (by decide:(0:Int) < 2) f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 9=>
    cases d
    ·exact⟨[],m0,trivial⟩
    · have n:=m rfl
      have hd:4∣k+a+2*e:=by omega
      rcases ubV hd (by decide:(0:Int) < 4) f with j | l
      ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 10=>
    cases d
    ·exact⟨[],m0,trivial⟩
    · have n:=m rfl
      have hd:2∣w-2*r-a+3*e:=by omega
      rcases ubV hd (by decide:(0:Int) < 2) f with j | l
      ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 11=>
    have hd:2∣r-G-e:=by omega
    rcases ubV hd (by decide:(0:Int) < 2) f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | 12=>
    rcases ubV o (by decide:(0:Int) < 16) f with j | l
    ·exact⟨_,m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
  | _+13=>exact⟨[],m0,trivial⟩
private lemma ui{k r e w a H G c b v i p T u z L d f M g R:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bOS,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g,R] br:=by
 rcases h.alj with s | ⟨j,l,m,n,o,q⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma um{k r e w a H c b v i p T u z L d j M l R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L d)(g:aUU k r e w v i):
    ∃ br∈dwG,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,d,j,a-a % 2,M,l,R] br:=by
  rcases h.alj with hv | ⟨f,m,n,o,q,s⟩
  ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  · obtain⟨ve,vr,vw,_⟩ := g.hv f
    exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma ul{k r e w a H G c b v i p T u z L f j M l R:Int}
    (h:uba k r e w a H G c b v i p T u z L f)(d:v=1->2<=r):
    ∃ br∈dwF,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,f,j,a-a % 2,M,l,R] br:=by
  rcases h.alj with t | ⟨g,m,n,o,q,s⟩
  ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  · have:=d g
    exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wS{k r e w a H G c b v i p T u z L d f M g R:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bmC,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g,R] br:=by
 rcases h.bH7 with q | ⟨j,l,m,n,o⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wU{k r e w a H G c b v i p T u z L d g M j R:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bn5,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,g,a-a % 2,M,j,R] br:=by
 rcases h.fix with f | ⟨f,l,m⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
private lemma wR{k r e w a H G c b v i p T u z L d g M j R:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bmB,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,g,a-a % 2,M,j,R] br:=by
 rcases h.btz with f | ⟨f,l⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
private lemma uA{k r e w a H c b v i p T u z L l m M n R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L l):
  ∃ br∈dLM,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,l,m,a-a % 2,M,n,R] br:=by
 rcases h.ucJ with ⟨d,f⟩ | ⟨d,f⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma uy{k r e w a H c b v i p T u z L d j M l R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L d)(g:aUU k r e w v i):
  ∃ br∈dLK,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,d,j,a-a % 2,M,l,R] br:=by
 rcases h.neg g with f | ⟨f,m⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
private lemma ut{k r e w a H c b v i p T u z L f g M j R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L f):
  ∃ br∈dzz,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,f,g,a-a % 2,M,j,R] br:=by
 rcases h.ceM with d | ⟨d,l⟩ | d
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
private lemma w6{k r e w a H G c b v i p T u z L g l M m R:Int}
  (h:uba k r e w a H G c b v i p T u z L g)(j:H<=G):
  ∃ br∈bzi,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,l,a-a % 2,M,m,R] br:=by
 rcases h.bucket j with d | ⟨d,f⟩ | ⟨d,f⟩ | ⟨d,f⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
private lemma uz{k r e w a H G c b v i p T u z L m o M q R:Int}
  (h:uba k r e w a H G c b v i p T u z L m)(d:High53 k r e w a H G b v i):
  ∃ br∈cAf,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,m,o,a-a % 2,M,q,R] br:=by
 rcases h.ubv d with ⟨f,g⟩ | ⟨f,g,j,l⟩ | ⟨f,g,j,l⟩ | ⟨f,g,j,l,n⟩ | ⟨f,g,j,l,n⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma uC{k r e w a H G c b v i p T u z L j n M o R:Int}
  (h:uba k r e w a H G c b v i p T u z L j)(d:High53 k r e w a H G b v i):
  ∃ br∈cAg,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,j,n,a-a % 2,M,o,R] br:=by
 rcases h.ueM d with ⟨f,g⟩ | f | ⟨f,g,l,m⟩ | ⟨f,g,l,m⟩
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma uw{k r e w a H G c b v i p T u z L g j M l R:Int}
  (h:uba k r e w a H G c b v i p T u z L g)(f:High53 k r e w a H G b v i):
  ∃ br∈cxo,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,j,a-a % 2,M,l,R] br:=by
 rcases h.hUT f with d | d | d | d | d | d
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
private lemma uu{k r e w a H c b v i p T u z L f g M j R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L f):
  ∃ br∈dzB,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,f,g,a-a % 2,M,j,R] br:=by
 rcases h.cV4 with d | d | d | d
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
private lemma uv{k r e w a H c b v i p T u z L f g M j R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L f):
  ∃ br∈dzC,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,f,g,a-a % 2,M,j,R] br:=by
 rcases h.cfj with d | d | d | ⟨d,l⟩ | d | d | d
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
private lemma uB{k r e w a H c b v i p T u z L f g M j R:Int}
  (h:uba k r e w a H 0 c b v i p T u z L f):
  ∃ br∈dLN,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,f,g,a-a % 2,M,j,R] br:=by
 rcases h.ucM with d | d | d | d | ⟨d,l⟩ | d | d | d
 ·exact⟨_,m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only[abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
private lemma ur{sel:Gj.KO}{k r e w a H c b v i p T u z L n o M s R:Int}
    (A:16<=H)(h:TU.g.zero H (k-r+w) z L n o)(f:Zero (ubq sel) H (k-r+w) z L n s):
    ∃ br∈byY sel,abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,n,o,a-a % 2,M,s,R] br:=by
  change aS9 H (k-r+w) L n o at h
  cases sel<;>simp only[jZ.jY.Zero,ubq,a5I,bh7,a80] at f<;>
  · rcases h with ⟨l,m,x,y⟩ | ⟨l,m⟩ | ⟨l,m⟩ | ⟨l,m⟩ | ⟨l,m⟩
    · rcases f with ⟨_,_,_,t⟩ | ⟨_,_,_,t,B⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
      ·exact⟨_,m0,by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,j⟩ | ⟨_,j,q⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
      ·omega
      ·omega
      ·exact⟨_,mt (mt m0),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,j⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
      ·omega
      ·omega
      ·omega
      ·omega
      ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,j⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
      ·omega
      ·omega
      ·omega
      ·omega
      ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,j,q⟩ | ⟨d,j,q⟩ | ⟨d,j⟩
      ·omega
      ·omega
      ·omega
      ·omega
      ·omega
      ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by dsimp only[byY,bFD,bFC,bFq,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
private lemma us{sel:Gj.KO}{k r e w a H G c b v i p T u z L n o M q R:Int}
    (x:16<=H)(l:4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
    (d:TU.g.HZ H (k-r+w) G a k r w i n o)
    (m:(ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=q):
    ∃ br∈b0m sel,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,n,o,a-a % 2,M,q,R] br:=by
  obtain⟨cf,_⟩ := d
  cases sel<;>simp only[ubq,a5I,bh7,a80] at m<;>
  · rcases cf with ⟨h,j⟩ | ⟨h,j⟩ | ⟨h,j,s⟩ | ⟨h,j,s⟩ | ⟨h,j⟩
    ·exact⟨_,m0,by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    · rcases l with f | ⟨f,t⟩ | f
      ·omega
      ·exact⟨_,mt (mt m0),by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[b0m,cbL,cbK,cbt,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
private lemma uq{sel:Gj.KO}{k r e w a H G c b v i p T u z L y I M C R:Int}
    (h:uba k r e w a H G c b v i p T u z L y)(O:H<=G)
    (s:TU.g.main H (k-r+w) G L y I)
    (restY:2*H<=G->(ubq sel).Tj*H<=C)
    (m:G=H->ase (ubq sel) H (k-r+w) L y C):
    ∃ br∈bhO sel,abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,y,I,a-a % 2,M,C,R] br:=by
  have hH:=h.q.hH
  obtain⟨hrest,_,_,hone,hse⟩ := s
  rcases h.bucket O with n | ⟨n,E⟩ | ⟨n,E⟩ | ⟨n,E⟩
  · have D:=hone n;have f:=m n
    simp only[ase,TU.spec,ubL] at D
    cases sel<;>simp only[ase,ubq,a5I,bh7,a80] at f<;>
    · rcases D with ⟨j,l,o,J⟩ | ⟨j,l,o⟩ | ⟨j,l,o⟩ | ⟨j,l⟩ | ⟨j,l,o,J⟩ | ⟨j,l,o⟩ | ⟨j,l,o,_⟩ | ⟨j,l⟩
      · rcases f with ⟨_,_,_,B⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·exact⟨_,m0,by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨_,_,A⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·omega
        ·exact⟨_,mt m0,by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,A⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·omega
        ·omega
        ·exact⟨_,mt (mt m0),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,P⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·omega
        ·omega
        ·omega
        ·exact⟨_,mt (mt (mt m0)),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,_,B⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·omega
        ·omega
        ·omega
        ·omega
        ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,A⟩ | ⟨d,_⟩ | ⟨d,_⟩
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        ·exact⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,A,B⟩ | ⟨d,_⟩
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        · first
          | exact absurd B (by decide)
          | exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        ·omega
      · rcases f with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,P⟩
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        ·omega
        · rcases hse n j with ⟨K,Q⟩ | N
          · simp only at Q
            exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
          ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have t:=hrest oQ;have x:=restY oQ
    simp only[TU.spec,ubL] at t
    cases sel<;>simp only[ubq,a5I,bh7,a80] at x<;>
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have t:=hrest oQ;have x:=restY oQ
    simp only[TU.spec,ubL] at t
    cases sel<;>simp only[ubq,a5I,bh7,a80] at x<;>
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have t:=hrest oQ;have x:=restY oQ
    simp only[TU.spec,ubL] at t
    cases sel<;>simp only[ubq,a5I,bh7,a80] at x<;>
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by dsimp only[bhO,bl8,bl7,bl1,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma uo{sel:Gj.KO}{k r e w a H c b v i p T u z L l n o:Int}
  (h:uba k r e w a H 0 c b v i p T u z L l)(m:aUU k r e w v i)
  (d:TU.g.zero H (k-r+w) z L l n)(j:Zero (ubq sel) H (k-r+w) z L l o)(f:Nat):
  ∃ br∈avj (en1 sel) f,
   abr [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,l,n,a-a % 2,0,o,0] br:=by
 match f with
 | 0=>exact um h m
 | 1=>exact wS h
 | 2=>exact wU h
 | 3=>exact wR h
 | 4=>exact uA h
 | 5=>exact uy h m
 | 6=>exact ut h
 | 7=>exact uu h
 | 8=>exact uv h
 | 9=>exact uB h
 | 10=>exact ur h.q.hH d j
 | _+11=>exact⟨[],m0,trivial⟩
private lemma up{sel:Gj.KO}{k r e w a H G c b v i p T u z L n t x:Int}
    (h:uba k r e w a H G c b v i p T u z L n)(s:H<=G)
    (A:2*G-i<=r\/2*G+a<=w+r)
    (l:4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
    (d:TU.g.HZ H (k-r+w) G a k r w i n t)
    (m:(ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=x)(j:Nat):
    ∃ br∈avj (bcy sel) j,
      abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,n,t,a-a % 2,0,x,0] br:=by
  match j with
  | 0=>exact ui h
  | 1=>exact wS h
  | 2=>exact wU h
  | 3=>exact wR h
  | 4=>exact w6 h s
  | 5=>
    rcases A with f | o
    ·exact⟨_,m0,by dsimp only[bcy,avj,cTu,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[bcy,avj,cTu,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | 6=>
    rcases l with f | ⟨f,o⟩ | E
    ·exact⟨_,m0,by dsimp only[bcy,avj,cvw,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by dsimp only[bcy,avj,cvw,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by dsimp only[bcy,avj,cvw,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | 7=>exact us h.q.hH l d m
  | 8=>
    by_cases D:k-r+w < 0
    · rcases d.2.2 D with f | o
      ·exact⟨_,mt m0,by dsimp only[bcy,avj,cuJ,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by dsimp only[bcy,avj,cuJ,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,m0,by dsimp only[bcy,avj,cuJ,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | 9=>
    by_cases f:4*(k-r+w)=H
    · rcases h.cEE s d.2 f with I | y
      ·exact⟨_,mt (mt m0),by dsimp only[bcy,avj,cew,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by dsimp only[bcy,avj,cew,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    · rcases lt_or_gt_of_ne f with C | B
      ·exact⟨_,m0,by dsimp only[bcy,avj,cew,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[bcy,avj,cew,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | _+10=>exact⟨[],m0,trivial⟩
private lemma un{sel:Gj.KO}{k r e w a H G c b v i p T u z L n B A:Int}
    (h:uba k r e w a H G c b v i p T u z L n)(d:High53 k r e w a H G b v i)
    (f:TU.g.main H (k-r+w) G L n B)
    (restY:2*H<=G->(ubq sel).Tj*H<=A)
    (j:G=H->ase (ubq sel) H (k-r+w) L n A)(l:Nat):
    ∃ br∈avj (bl9 sel) l,
      abr [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,n,B,a-a % 2,0,A,0] br:=by
  have s:=f.2.1
  have t:=f.2.2.1
  match l with
  | 0=>exact ui h
  | 1=>exact wS h
  | 2=>exact wU h
  | 3=>exact wR h
  | 4=>exact w6 h d.hi
  | 5=>exact uz h d
  | 6=>exact uC h d
  | 7=>exact uw h d
  | 8=>exact uq h d.hi f restY j
  | 9=>
    by_cases m:G=2*H
    · rcases s m with C | ⟨o,q⟩ | E
      ·exact⟨_,mt (mt m0),by dsimp only[bl9,avj,b4k,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by dsimp only[bl9,avj,b4k,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[bl9,avj,b4k,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    · rcases lt_or_gt_of_ne m with y | x
      ·exact⟨_,m0,by dsimp only[bl9,avj,b4k,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[bl9,avj,b4k,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | 10=>
    by_cases m:G=3*H
    · rcases t m with C | ⟨o,q,D⟩ | E
      ·exact⟨_,mt (mt m0),by dsimp only[bl9,avj,b4l,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by dsimp only[bl9,avj,b4l,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by dsimp only[bl9,avj,b4l,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
    · rcases lt_or_gt_of_ne m with y | x
      ·exact⟨_,m0,by dsimp only[bl9,avj,b4l,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by dsimp only[bl9,avj,b4l,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
  | _+11=>exact⟨[],m0,trivial⟩
lemma bx9(sel:Gj.KO)(x o t s:Nat)(P:Int)(I:Nat)(y:Bool)
    (d:jA)(C:Int)(cz cf cn cm:List Nat)
    (hp:if y then P=(I:Int)/\P≠2048 else (I:Int)<=P)
    (wa:fBx sel x o t s I y d C cz cf cn cm=true):aeg sel P d C:=by
  unfold fBx cRz at wa
  simp only[Bool.and_eq_true] at wa
  obtain⟨⟨⟨hZ,hF⟩,hN⟩,hM⟩ := wa
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L J K yW h E A hz n wg
    apply Int.not_lt.mp;intro F
    let f:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,J,K,a-a % 2,0,yW,0]
    have B:0<=evalR f (bhK d C true):=by rw[dui];simp;omega
    obtain⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG hz
    have we:abr f dL2:=by
      dsimp only[f,dL2,abr,ade,evalPos,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have D:4∣k-r+w:=by have:=dvd_trans h.hd A;omega
    have g:=bFu x f _ (wL f _ _ (wV E hp) (wO h))
    exact aWC x (Nat.sub (Nat.shiftLeft 1 x) 1) f rfl (en1 sel) (uo h hz n wg)
      (bOE true false) (wT h (fun _=>A) D (fun h=>by simp at h)) 48
      (packRow x (bhK d C true)::(bdA x dL2 ++ bdA x (ccb I y ++ cb5))) (0,0,cz)
      ⟨cbq x f _ B,caS x f _ _ (bFu x f _ we) g⟩ hZ
  · intro k r e w a H G c b v i p T u z L J K yW h E A hg ie hw hf wq n wc
    apply Int.not_lt.mp;intro F
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,J,K,a-a % 2,0,yW,0]
    have B:0<=evalR f (bhK d C false):=by rw[dui];simp;omega
    obtain⟨ef,gr,her,lf⟩ := h.outside hg hw hf
    have wf:abr f dyP:=by
      dsimp only[f,dyP,abr,ade,evalPos,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have D:4∣k-r+w:=by have:=dvd_trans h.hd A;omega
    have g:=bFu o f _ (wL f _ _ (wV E hp) (wO h))
    exact aWC o (Nat.sub (Nat.shiftLeft 1 o) 1) f rfl (bcy sel) (up h hg hf wq n wc)
      (bOE true false) (wT h (fun _=>A) D (fun h=>by simp at h)) 48
      (packRow o (bhK d C false)::(bdA o dyP ++ bdA o (ccb I y ++ cb5))) (0,0,cf)
      ⟨cbq o f _ B,caS o f _ _ (bFu o f _ wf) g⟩ hF
  · intro k r e w a H G c b v i p T u z L J K yW h E hg ie hk hs hv hL hX n wc
    apply Int.not_lt.mp;intro F
    obtain⟨M0,nu0,lmu0,xmu0,nuq0,rest0,eqn0⟩ := n
    obtain⟨R0,nu1,lmu1,xmu1,nuq1,rest1,eqn1⟩ := wc
    have rv:=h.cVX hv
    have hH:=h.q.hH
    have D:4∣k-r+w:=by rw[hk];simp
    let M:Int:=if G=H then min M0 R0 else M0
    let R:Int:=if G=H then min M0 R0 else R0
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,J,K,a-a % 2,M,yW,R]
    have B:0<=evalR f (bhK d C false):=by rw[dui];simp;omega
    have V:4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M:=by
      dsimp only[M];split
      · rcases le_total M0 R0 with j | j
        ·rw[min_eq_left j];exact nu0
        ·rw[min_eq_right j];exact nu1
      ·exact nu0
    have W:4*(a+2*G-w-r)<=R\/4*G-2*(r+i)<=R:=by
      dsimp only[R];split
      · rcases le_total M0 R0 with j | j
        ·rw[min_eq_left j];exact nu0
        ·rw[min_eq_right j];exact nu1
      ·exact nu1
    have wj:M-H<=L:=by dsimp only[M];split<;>omega
    have wk:M-2*H<=J:=by dsimp only[M];split<;>omega
    have wl:R-H<=L:=by dsimp only[R];split<;>omega
    have wm:R-2*H<=J:=by dsimp only[R];split<;>omega
    have N:4*G-H < M->4*G<=L/\4*G<=M:=by
      dsimp only[M];split
      · intro m;rcases le_total M0 R0 with j | j
        ·rw[min_eq_left j] at m ⊢;exact nuq0 m
        ·rw[min_eq_right j] at m ⊢;exact nuq1 m
      ·exact nuq0
    have O:4*G-H < R->4*G<=L/\4*G<=R:=by
      dsimp only[R];split
      · intro m;rcases le_total M0 R0 with j | j
        ·rw[min_eq_left j] at m ⊢;exact nuq0 m
        ·rw[min_eq_right j] at m ⊢;exact nuq1 m
      ·exact nuq1
    have wo:abr f dwa:=by
      dsimp only[f,dwa,abr,ade,evalPos,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have wn: ∀ U, ∃ br∈avj (a8K sel) U,abr f br:=by
      intro U;match U with
      | 0=>exact ul h hv
      | 1=>exact wS h
      | 2=>exact wU h
      | 3=>exact wR h
      | 4=>exact w6 h hg
      | 5=>
        rcases V with h1 | h2
        ·exact⟨_,m0,by dsimp only[a8K,avj,cRE,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt m0,by dsimp only[a8K,avj,cRE,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      | 6=>
        rcases le_or_gt M (4*G-H) with j | m
        ·exact⟨_,m0,by dsimp only[a8K,avj,cQC,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
        · obtain⟨h1,h2⟩ := N m
          exact⟨_,mt m0,by dsimp only[a8K,avj,cQC,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
      | 7=>
        rcases h.step hg with hG | ww
        · have e0:=eqn0 hG;have e1:=eqn1 hG
          simp only[TU.spec,ubL] at e0
          have wh:M<=M0:=by dsimp only[M];rw[if_pos hG];exact min_le_left _ _
          have wi:M<=R0:=by dsimp only[M];rw[if_pos hG];exact min_le_right _ _
          cases sel<;>simp only[ubq,a5I,bh7,a80] at e1<;>
          · rcases le_or_gt M H with h1 | h1
            · have wC:-5*H<=K:=by rcases e0 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega
              exact⟨_,m0,by dsimp only[a8K,avj,ct9,csz,csy,crN,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by rcases e1 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
            · rcases le_or_gt M (2*H) with h2 | h2
              · have S:2*H<=L/\0<=J/\2*H<=K:=by rcases e0 with ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩<;>omega
                exact⟨_,mt m0,by dsimp only[a8K,avj,ct9,csz,csy,crN,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
              · rcases le_or_gt M (3*H) with h3 | h3
                · have S:2*H<=L/\H<=J/\9*H<=K:=by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩<;>omega
                  exact⟨_,mt (mt m0),by dsimp only[a8K,avj,ct9,csz,csy,crN,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
                · have S:4*H<=L/\3*H<=J/\9*H<=K:=by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,b,c⟩<;>omega
                  exact⟨_,mt (mt (mt m0)),by dsimp only[a8K,avj,ct9,csz,csy,crN,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
        · have Q:G≠H:=by omega
          have wt:M=M0:=by dsimp only[M];rw[if_neg Q]
          have wu:R=R0:=by dsimp only[R];rw[if_neg Q]
          have wr:=rest0 Q;have ws:=rest1 Q
          simp only[TU.spec,ubL] at wr
          cases sel<;>simp only[ubq,a5I,bh7,a80] at ws<;>
            exact⟨_,mt (mt (mt (mt m0))),by dsimp only[a8K,avj,ct9,csz,csy,crN,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
      | 8=>
        rcases W with h1 | h2
        ·exact⟨_,m0,by dsimp only[a8K,avj,d_nearNu2,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt m0,by dsimp only[a8K,avj,d_nearNu2,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
      | 9=>
        rcases le_or_gt R (4*G-H) with j | m
        ·exact⟨_,m0,by dsimp only[a8K,avj,eo9,f,abr,ade,evalPos,getI];exact⟨by omega,trivial⟩⟩
        · obtain⟨h1,h2⟩ := O m
          exact⟨_,mt m0,by dsimp only[a8K,avj,eo9,f,abr,ade,evalPos,getI];exact⟨by omega,by omega,trivial⟩⟩
      | _+10=>exact⟨[],m0,trivial⟩
    have g:=bFu t f _ (wL f _ _ (wV E hp) (wO h))
    exact aWC t (Nat.sub (Nat.shiftLeft 1 t) 1) f rfl (a8K sel) wn
      (bOE false false) (wT h (fun h=>by simp at h) D (fun h=>by simp at h)) 48
      (packRow t (bhK d C false)::(bdA t dwa ++ bdA t (ccb I y ++ cb5))) (0,0,cn)
      ⟨cbq t f _ B,caS t f _ _ (bFu t f _ wo) g⟩ hN
  · intro k r e w a H G c b v i p T u z L J K yW h E A l n wd wb _
    apply Int.not_lt.mp;intro F
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,J,K,a-a % 2,0,yW,0]
    have B:0<=evalR f (bhK d C false):=by rw[dui];simp;omega
    obtain⟨lm,la,lb⟩ := h.amH l
    have wy:=l.hi;have wv:=l.src;have wz:=l.hw;have wx:=l.eq;have wA:=l.w2;have wB:=l.w5
    have wp:abr f dxS:=by
      dsimp only[f,dxS,abr,ade,evalPos,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have D:4∣k-r+w:=by have:=dvd_trans h.hd A;omega
    have g:=bFu s f _ (wL f _ _ (wV E hp) (wO h))
    exact aWC s (Nat.sub (Nat.shiftLeft 1 s) 1) f rfl (bl9 sel) (un h l n wd wb)
      (bOE true true) (wT h (fun _=>A) D (fun _=>l.eq)) 48
      (packRow s (bhK d C false)::(bdA s dxS ++ bdA s (ccb I y ++ cb5))) (0,0,cm)
      ⟨cbq s f _ B,caS s f _ _ (bFu s f _ wp) g⟩ hM

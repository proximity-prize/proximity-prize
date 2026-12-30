import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.ube.MY.uba
set_option autoImplicit false
set_option maxHeartbeats 70000000
variable {k r e w a H c b v i p T u z L xT:ℤ}
theorem ufO (h:uba k r e w a H 0 c b v i p T u z L xT)
 (ht:T<=0) (hk:a-2*w+1<=k):
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i)/\ (a<=1 \/0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i))) \/
 ((0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w)/\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w))/\ (a<=1 \/(0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w)/\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)))) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1)/\ (a<=1 \/0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1))) \/
 (0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8)/\ (a<=1 \/0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8))) \/
 (0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16)/\ (a<=1 \/0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16))):=by
 by_cases ab:a<=1
 .rcases h.FIl with h0|h0|h0|h0|h0|h0|h0
  .omega
  .omega
  .exact .inl ⟨h0,.inl ab⟩
  .exact .inr (.inl ⟨h0,.inl ab⟩)
  .exact .inr (.inr (.inl ⟨h0,.inl ab⟩))
  .exact .inr (.inr (.inr (.inl ⟨h0,.inl ab⟩)))
  .exact .inr (.inr (.inr (.inr (⟨h0,.inl ab⟩))))
 rcases h.ucM with h0|h0|h0|h0|h0|h0|h0|h0
 .omega
 .omega
 .contradiction
 .exact .inl ⟨by omega,.inr h0⟩
 .exact .inr (.inl ⟨by omega,.inr h0⟩)
 .exact .inr (.inr (.inl ⟨by omega,.inr h0⟩))
 .exact .inr (.inr (.inr (.inl ⟨by omega,.inr h0⟩)))
 .exact .inr (.inr (.inr (.inr (⟨by omega,.inr h0⟩))))
end ProximityPrize.SubmissionBinaryLower.ube.MY.uba
end ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.ZWMix
open ProximityPrize.SubmissionBinaryLower.ube.MY
abbrev Row:=List (Nat × Int)
abbrev NR:=List (Nat × Nat) × List (Nat × Nat)
abbrev PNM:=Nat × Nat × Nat
abbrev BS:=Nat × Nat × List Nat
def getI:List Int ->Nat ->Int
  | [],_=>0
  | x::_,0=>x
  | _::xs,n+1=>getI xs n
def ACD (env:List Int):Row ->Int
  | []=>0
  | (v,c)::xs=>c*getI env v+ACD env xs
def evalPos (env:List Int):List (Nat × Nat) ->Int
  | []=>0
  | (v,k)::xs=>(k:Int)*getI env v+evalPos env xs
def AWp (env:List Int) (r:NR):Int:=
  evalPos env r.1 -evalPos env r.2
def AF4 (env:List Int):List Row ->Prop
  | []=>True
  | r::rs=>0<=ACD env r/\ AF4 env rs
def AQp (env:List Int):List NR ->Prop
  | []=>True
  | r::rs=>0<=AWp env r/\ AQp env rs
def D1N:Int ->Nat
  | .ofNat n=>n
  | .negSucc n=>Nat.add n 1
def l1R:Row ->Nat
  | []=>0
  | (_,c)::xs=>Nat.add (D1N c) (l1R xs)
def A1l (B:Int):Row ->Int
  | []=>0
  | (v,c)::xs=>c*B ^ v+A1l B xs
def Dad (sh:Nat):List (Nat × Nat) ->Nat × Nat
  | []=>(0,0)
  | (v,k)::xs=>
    let t:=Dad sh xs
    (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1,Nat.add k t.2)
def Haa (sh:Nat) (r:NR):PNM:=
  let p:=Dad sh r.1
  let n:=Dad sh r.2
  (p.1,n.1,Nat.add p.2 n.2)
def DEn (sh:Nat):List NR ->List PNM
  | []=>[]
  | r::rs=>Haa sh r::DEn sh rs
def packRow (sh:Nat):Row ->PNM
  | []=>(0,0,0)
  | (v, .ofNat k)::xs=>
    let t:=packRow sh xs
    (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1,t.2.1,Nat.add k t.2.2)
  | (v, .negSucc k)::xs=>
    let m:=Nat.add k 1
    let t:=packRow sh xs
    (t.1,Nat.add (Nat.shiftLeft m (Nat.mul v sh)) t.2.1,Nat.add m t.2.2)
def packRows (sh:Nat):List Row ->List PNM
  | []=>[]
  | r::rs=>packRow sh r::packRows sh rs
def GWM (sh mask:Nat) (r1 r2:PNM) (v:Nat):PNM:=
  let off:=Nat.mul v sh
  let p1:=Nat.land (Nat.shiftRight r1.1 off) mask
  let n1:=Nat.land (Nat.shiftRight r1.2.1 off) mask
  let c1:=Nat.add (Nat.sub p1 n1) (Nat.sub n1 p1)
  let p2:=Nat.land (Nat.shiftRight r2.1 off) mask
  let n2:=Nat.land (Nat.shiftRight r2.2.1 off) mask
  let c2:=Nat.add (Nat.sub p2 n2) (Nat.sub n2 p2)
  (Nat.add (Nat.mul c2 r1.1) (Nat.mul c1 r2.1),
   Nat.add (Nat.mul c2 r1.2.1) (Nat.mul c1 r2.2.1),
   Nat.add (Nat.mul c2 r1.2.2) (Nat.mul c1 r2.2.2))
def IbC (B:Nat) (t:PNM):Bool:=
  Nat.blt t.1 t.2.1 && Nat.ble (Nat.sub t.2.1 t.1) t.2.2 && Nat.blt (Nat.add t.2.2 t.2.2) B
def DeJ:List PNM ->Nat ->PNM
  | [],_=>(0,0,0)
  | r::_,0=>r
  | _::rs,n+1=>DeJ rs n
def BSE:List (List (List NR)) ->Nat ->List (List NR)
  | [],_=>[[]]
  | x::_,0=>x
  | _::xs,n+1=>BSE xs n
def GY9 (s:BS):BS:=
  if Nat.ble 24 s.2.1 then s
  else match s.2.2 with
    | []=>s
    | w'::ws'=>(Nat.lor s.1 (Nat.shiftLeft w' s.2.1),Nat.add s.2.1 500,ws')
def EHU (s:BS) (k:Nat):BS:=
  (Nat.shiftRight s.1 k,Nat.sub s.2.1 k,s.2.2)
def GX4 (u:Nat):Int:=
  if Nat.beq (Nat.land u 1) 0 then Int.ofNat (Nat.shiftRight u 1)
  else Int.negSucc (Nat.shiftRight u 1)
def IeN (s0:BS):Int × BS:=
  let s:=GY9 s0
  if Nat.beq (Nat.land s.1 1) 0 then
    (GX4 (Nat.land (Nat.shiftRight s.1 1) 255),EHU s 9)
  else
    (GX4 (Nat.land (Nat.shiftRight s.1 1) 262143),EHU s 19)
def D0l (sh mask B:Nat) (ASZ:List PNM) (acc:PNM):Nat ->BS ->Option BS
  | 0,s=>if IbC B acc then some s else none
  | n+1,s0=>
    let s:=GY9 s0
    if Nat.beq (Nat.land s.1 1) 0 then
      let b:=Nat.land (Nat.shiftRight s.1 1) 127
      let v:=Nat.land (Nat.shiftRight s.1 8) 31
      D0l sh mask B ASZ (GWM sh mask acc (DeJ ASZ b) v) n (EHU s 13)
    else
      let a:=Nat.land (Nat.shiftRight s.1 1) 127
      let b:=Nat.land (Nat.shiftRight s.1 8) 127
      let v:=Nat.land (Nat.shiftRight s.1 15) 31
      let r':=GWM sh mask (DeJ ASZ a) (DeJ ASZ b) v
      D0l sh mask B (r'::ASZ) r' n (EHU s 20)
def HSA (sh:Nat) (f:List PNM ->BS ->Option BS) (ASZ:List PNM):
    List (List NR) ->BS ->Option BS
  | [],s=>some s
  | br::brs,s=>
    match f (DEn sh br++ASZ) s with
    | none=>none
    | some s'=>HSA sh f ASZ brs s'
def HST (sh:Nat) (f:List PNM ->BS ->Option BS) (ASZ:List PNM):
    List (List Row) ->BS ->Option BS
  | [],s=>some s
  | br::brs,s=>
    match f (packRows sh br++ASZ) s with
    | none=>none
    | some s'=>HST sh f ASZ brs s'
def B48 (sh mask B:Nat) (K5:List (List (List NR))) (BfZ:Nat ->Int ->List (List Row)):
    Nat ->List PNM ->BS ->Option BS
  | 0,_,_=>none
  | d+1,ASZ,s0=>
    let s:=GY9 s0
    let op:=Nat.land s.1 7
    if Nat.beq op 0 then
      let P7:=Nat.land (Nat.shiftRight s.1 3) 63
      let a0:=Nat.land (Nat.shiftRight s.1 9) 127
      D0l sh mask B ASZ (DeJ ASZ a0) P7 (EHU s 16)
    else if Nat.beq op 1 then
      let did:=Nat.land (Nat.shiftRight s.1 3) 31
      HSA sh (B48 sh mask B K5 BfZ d) ASZ (BSE K5 did) (EHU s 8)
    else if Nat.beq op 2 then
      let v:=Nat.land (Nat.shiftRight s.1 3) 31
      let p:=IeN (EHU s 8)
      let r1:=packRow sh [(0,p.1),(v, -1)]
      let r2:=packRow sh [(0,Int.sub (Int.neg p.1) 1),(v,1)]
      match B48 sh mask B K5 BfZ d (r1::ASZ) p.2 with
      | none=>none
      | some s2=>B48 sh mask B K5 BfZ d (r2::ASZ) s2
    else if Nat.beq op 3 then
      let k:=Nat.land (Nat.shiftRight s.1 3) 15
      let p:=IeN (EHU s 7)
      HST sh (B48 sh mask B K5 BfZ d) ASZ (BfZ k p.1) p.2
    else none
section Sound
def Dmt (sh:Nat) (env:List Int) (t:PNM):Prop:=
  ∃ r:Row,0<=ACD env r/\ ((t.1:Int) -(t.2.1:Int))=A1l (Nat.shiftLeft 1 sh:Int) r/\ l1R r<=t.2.2
def DZZ (sh:Nat) (env:List Int):List PNM ->Prop
  | []=>True
  | t::ts=>Dmt sh env t/\ DZZ sh env ts
private theorem K4 (a b:Nat):Nat.add a b=a+b:=rfl
private theorem Nz (a b:Nat):Nat.sub a b=a -b:=rfl
private theorem L5 (a b:Nat):Nat.mul a b=a*b:=rfl
private theorem MM (a b:Nat):Nat.shiftLeft a b=a<<<b:=rfl
private theorem M8 (c:Int):(D1N c:Int)= |c| :=by
  cases c with
  | ofNat n=>simp [D1N]
  | negSucc n=>
    simp only [D1N,K4]
    rw [Int.negSucc_eq,abs_neg,abs_of_nonneg (by positivity)]
    push_cast;rfl
private theorem L7 (k m:Nat):(Nat.shiftLeft k m:Int)=(k:Int)*(2:Int) ^ m:=by
  rw [MM,Nat.shiftLeft_eq];push_cast;ring
private theorem L8 (sh v:Nat):
    ((Nat.shiftLeft 1 sh:Nat):Int) ^ v=(2:Int) ^ (v*sh):=by
  rw [MM,Nat.shiftLeft_eq,one_mul];push_cast;rw [<-pow_mul,mul_comm]
private def K9:List (Nat × Nat) ->Row
  | []=>[]
  | (v,k)::xs=>(v,(k:Int))::K9 xs
private def K7:List (Nat × Nat) ->Row
  | []=>[]
  | (v,k)::xs=>(v, -((k:Int)))::K7 xs
private theorem Mc (env:List Int):∀ l,ACD env (K9 l)=evalPos env l
  | []=>rfl
  | (v,k)::xs=>by simp only [K9,ACD,evalPos,Mc env xs]
private theorem MZ (env:List Int):∀ l,ACD env (K7 l)= -evalPos env l
  | []=>by simp [K7,ACD,evalPos]
  | (v,k)::xs=>by simp only [K7,ACD,evalPos,MZ env xs];ring
private theorem Mo (sh:Nat):∀ l:List (Nat × Nat),
    ((Dad sh l).1:Int)=A1l (Nat.shiftLeft 1 sh:Int) (K9 l)
  | []=>by simp [Dad,K9,A1l]
  | (v,k)::xs=>by
    have ih:=Mo sh xs
    simp only [Dad,K9,A1l,K4,L5]
    rw [Nat.cast_add,L7, <-L8,ih]
private theorem MP (sh:Nat):∀ l:List (Nat × Nat),
    -((Dad sh l).1:Int)=A1l (Nat.shiftLeft 1 sh:Int) (K7 l)
  | []=>by simp [Dad,K7,A1l]
  | (v,k)::xs=>by
    have ih:=MP sh xs
    simp only [Dad,K7,A1l,K4,L5]
    rw [Nat.cast_add,L7, <-L8];linarith only [ih]
private theorem Mp (sh:Nat):∀ l:List (Nat × Nat),l1R (K9 l)=(Dad sh l).2
  | []=>rfl
  | (_,k)::xs=>by simp only [Dad,K9,l1R,D1N,K4,Mp sh xs]
private theorem Md (sh:Nat):∀ l:List (Nat × Nat),l1R (K7 l)=(Dad sh l).2
  | []=>rfl
  | (_,k)::xs=>by
    have ih:=Md sh xs
    have hk:D1N (-(k:Int))=k:=by
      cases k with
      | zero=>rfl
      | succ m=>rfl
    simp only [Dad,K7,l1R,K4,hk,ih]
private theorem Lw (env:List Int):∀ r1 r2,ACD env (r1++r2)=ACD env r1+ACD env r2
  | [],_=>by simp [ACD]
  | (v,c)::xs,r2=>by simp only [List.cons_append,ACD,Lw env xs r2];ring
private theorem Ls (B:Int):∀ r1 r2,A1l B (r1++r2)=A1l B r1+A1l B r2
  | [],_=>by simp [A1l]
  | (v,c)::xs,r2=>by simp only [List.cons_append,A1l,Ls B xs r2];ring
private theorem M5:∀ r1 r2,l1R (r1++r2)=l1R r1+l1R r2
  | [],_=>by simp [l1R]
  | (v,c)::xs,r2=>by simp only [List.cons_append,l1R,K4,M5 xs r2];omega
theorem OUG (sh:Nat) (env:List Int) (r:NR) (hr:0<=AWp env r):
    Dmt sh env (Haa sh r):=by
  refine ⟨K9 r.1++K7 r.2,?_,?_,?_⟩
  . rw [Lw,Mc,MZ];unfold AWp at hr;linarith only [hr]
  . simp only [Haa];rw [Ls, <-Mo, <-MP];ring
  . simp only [Haa,K4];rw [M5,Mp,Md]
theorem EGO (sh:Nat) (env:List Int):∀ rs,AQp env rs ->DZZ sh env (DEn sh rs)
  | [],_=>trivial
  | r::rs,⟨hr,hrs⟩=>⟨OUG sh env r hr,EGO sh env rs hrs⟩
private theorem Lq (sh:Nat):∀ r:Row,
    ((packRow sh r).1:Int) -((packRow sh r).2.1:Int)=A1l (Nat.shiftLeft 1 sh:Int) r
  | []=>by simp [packRow,A1l]
  | (v, .ofNat k)::xs=>by
    have ih:=Lq sh xs
    simp only [packRow,A1l,K4,L5]
    rw [Nat.cast_add,L7, <-L8,Int.ofNat_eq_natCast]
    linarith only [ih]
  | (v, .negSucc k)::xs=>by
    have ih:=Lq sh xs
    simp only [packRow,A1l,K4,L5]
    rw [Nat.cast_add,L7, <-L8]
    have hk:(Int.negSucc k:Int)= -((k+1:Nat):Int):=by
      rw [Int.negSucc_eq];push_cast;ring
    rw [hk];linarith only [ih]
private theorem M9 (sh:Nat):∀ r:Row,l1R r=(packRow sh r).2.2
  | []=>rfl
  | (_, .ofNat k)::xs=>by simp only [packRow,l1R,D1N,K4,M9 sh xs]
  | (_, .negSucc k)::xs=>by simp only [packRow,l1R,D1N,K4,M9 sh xs]
theorem FDI (sh:Nat) (env:List Int) (r:Row) (hr:0<=ACD env r):
    Dmt sh env (packRow sh r):=
  ⟨r,hr,Lq sh r,le_of_eq (M9 sh r)⟩
theorem LEr (sh:Nat) (env:List Int):∀ rs,AF4 env rs ->DZZ sh env (packRows sh rs)
  | [],_=>trivial
  | r::rs,⟨hr,hrs⟩=>⟨FDI sh env r hr,LEr sh env rs hrs⟩
private def K6 (a:Nat):Row ->Row
  | []=>[]
  | (v,c)::xs=>(v,(a:Int)*c)::K6 a xs
private theorem Lg (env:List Int) (a:Nat):∀ r,ACD env (K6 a r)=(a:Int)*ACD env r
  | []=>by simp [K6,ACD]
  | (v,c)::xs=>by simp only [K6,ACD,Lg env a xs];ring
private theorem LR (B:Int) (a:Nat):∀ r,A1l B (K6 a r)=(a:Int)*A1l B r
  | []=>by simp [K6,A1l]
  | (v,c)::xs=>by simp only [K6,A1l,LR B a xs];ring
private theorem Lo (a:Nat):∀ r,l1R (K6 a r)=a*l1R r
  | []=>by simp [K6,l1R]
  | (v,c)::xs=>by
    simp only [K6,l1R,K4,Lo a xs]
    have h1:D1N ((a:Int)*c)=a*D1N c:=by
      zify;rw [M8,M8,abs_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    rw [h1];ring
private theorem N1 (sh:Nat) (env:List Int) (t1 t2:PNM) (c1 c2:Nat)
    (h1:Dmt sh env t1) (h2:Dmt sh env t2):
    Dmt sh env (Nat.add (Nat.mul c2 t1.1) (Nat.mul c1 t2.1),
      Nat.add (Nat.mul c2 t1.2.1) (Nat.mul c1 t2.2.1),
      Nat.add (Nat.mul c2 t1.2.2) (Nat.mul c1 t2.2.2)):=by
  rcases h1 with ⟨r1,he1,hb1,hm1⟩
  rcases h2 with ⟨r2,he2,hb2,hm2⟩
  refine ⟨K6 c2 r1++K6 c1 r2,?_,?_,?_⟩
  . rw [Lw,Lg,Lg]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) he1) (mul_nonneg (Int.natCast_nonneg _) he2)
  . rw [Ls,LR,LR, <-hb1, <-hb2]
    simp only [K4,L5];push_cast;ring
  . rw [M5,Lo,Lo]
    simp only [K4,L5]
    exact Nat.add_le_add (Nat.mul_le_mul_left c2 hm1) (Nat.mul_le_mul_left c1 hm2)
theorem LFK (sh mask:Nat) (env:List Int) (t1 t2:PNM) (v:Nat)
    (h1:Dmt sh env t1) (h2:Dmt sh env t2):
    Dmt sh env (GWM sh mask t1 t2 v):=
  N1 sh env t1 t2 _ _ h1 h2
private def K3:Row ->Int
  | []=>0
  | (0,c)::xs=>c+K3 xs
  | (_+1,_)::xs=>K3 xs
private def K2:Row ->Row
  | []=>[]
  | (0,_)::xs=>K2 xs
  | (v+1,c)::xs=>(v,c)::K2 xs
private def maxVar:Row ->Nat
  | []=>0
  | (v,_)::xs=>max v (maxVar xs)
private theorem LC (B:Int):∀ r,A1l B r=K3 r+B*A1l B (K2 r)
  | []=>by simp [A1l,K3,K2]
  | (0,c)::xs=>by simp only [A1l,K3,K2,pow_zero,mul_one,LC B xs];ring
  | (v+1,c)::xs=>by simp only [A1l,K3,K2,pow_succ',LC B xs];ring
private theorem LI (env:List Int):∀ r,ACD env r=K3 r*getI env 0+ACD env.tail (K2 r)
  | []=>by simp [ACD,K3,K2]
  | (0,c)::xs=>by simp only [ACD,K3,K2,LI env xs];ring
  | (v+1,c)::xs=>by
    have ht:getI env (v+1)=getI env.tail v:=by cases env<;>rfl
    simp only [ACD,K3,K2,ht,LI env xs];ring
private theorem Lx:∀ r, |K3 r| +(l1R (K2 r):Int)<=(l1R r:Int)
  | []=>by simp [K3,K2,l1R]
  | (0,c)::xs=>by
    simp only [K3,K2,l1R,K4]
    have h1:=Lx xs
    have h2: |c+K3 xs| <= |c| + |K3 xs| :=abs_add_le c (K3 xs)
    rw [Nat.cast_add,M8];linarith only [h1,h2]
  | (v+1,c)::xs=>by
    simp only [K3,K2,l1R,K4]
    have h1:=Lx xs
    rw [Nat.cast_add,Nat.cast_add];linarith only [h1]
private theorem Ln:∀ r k,maxVar r<=k+1 ->maxVar (K2 r)<=k
  | [],_,_=>Nat.zero_le _
  | (0,_)::xs,k,h=>Ln xs k (le_trans (le_max_right _ _) h)
  | (v+1,_)::xs,k,h=>by
    simp only [K2,maxVar] at h ⊢
    exact max_le (Nat.le_of_succ_le_succ (le_trans (le_max_left _ _) h))
      (Ln xs k (le_trans (le_max_right _ _) h))
private theorem MT:∀ r,maxVar r=0 ->K2 r=[]
  | [],_=>rfl
  | (0,_)::xs,h=>MT xs (by simp [maxVar] at h;exact h)
  | (v+1,_)::_,h=>by simp [maxVar] at h
private theorem MN (B:Int) (hB:0<B):
    ∀ (k:Nat) (r:Row) (env:List Int),maxVar r<=k ->(l1R r:Int)<B ->A1l B r=0 ->ACD env r=0
  | 0,r,env,hmv,_,hzb=>by
    have ht:K2 r=[]:=MT r (Nat.eq_zero_of_le_zero hmv)
    rw [LC B r,ht,A1l,mul_zero,add_zero] at hzb
    rw [LI env r,ht,ACD,hzb,zero_mul,add_zero]
  | k+1,r,env,hmv,hl1,hzb=>by
    rw [LC B r] at hzb
    have Mx:=Lx r
    have PL: |K3 r| <B:=by linarith only [Mx,hl1,Int.natCast_nonneg (l1R (K2 r))]
    have Mr:K3 r=0:=by
      have hdiv:B∣K3 r:=⟨-A1l B (K2 r),by linarith only [hzb]⟩
      rcases hdiv with ⟨q,hq⟩
      by_cases hq0:q=0
      . rw [hq0,mul_zero] at hq;exact hq
      . have hq1:1<= |q| :=Int.one_le_abs hq0
        have hba: |K3 r| =B* |q| :=by rw [hq,abs_mul,abs_of_pos hB]
        nlinarith only [PL,hq1,hba,hB]
    rw [Mr,zero_add] at hzb
    have hzt:A1l B (K2 r)=0:=(mul_eq_zero.mp hzb).resolve_left (ne_of_gt hB)
    have PR:(l1R (K2 r):Int)<B:=by linarith only [Mx,hl1,abs_nonneg (K3 r)]
    have ih:=MN B hB k (K2 r) env.tail (Ln r k hmv) PR hzt
    rw [LI env r,Mr,zero_mul,zero_add,ih]
theorem OJ0 (sh:Nat) (env:List Int) (h0:getI env 0=1) (t:PNM)
    (ht:Dmt sh env t) (hc:IbC (Nat.shiftLeft 1 sh) t=true):False:=by
  unfold IbC at hc
  simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq,Nz,K4] at hc
  obtain ⟨⟨hPN,hleM⟩,h2MB⟩:=hc
  rcases ht with ⟨r,he,hb,hm⟩
  set B:=Nat.shiftLeft 1 sh
  have Hea:(0:Int)<(B:Int):=by
    have:0<B:=by dsimp only [B];rw [MM,Nat.shiftLeft_eq,one_mul];positivity
    exact_mod_cast this
  set C:=t.2.1 -t.1
  have Q8:0<C:=Nat.sub_pos_of_lt hPN
  have Pn:(C:Int)=(t.2.1:Int) -(t.1:Int):=by dsimp only [C];omega
  set r':Row:=(0,(C:Int))::r
  have hz':A1l (B:Int) r'=0:=by
    simp only [r',A1l,pow_zero,mul_one, <-hb,Pn];ring
  have Py:(l1R r':Int)<(B:Int):=by
    simp only [r',l1R,D1N,K4,Nat.cast_add]
    have h1:C<=t.2.2:=Nat.le_of_ble_eq_true hleM
    omega
  have Po:=MN (B:Int) Hea (maxVar r') r' env (le_refl _) Py hz'
  simp only [r',ACD,h0,mul_one] at Po
  omega
theorem GSx (sh:Nat) (env:List Int):∀ (ASZ:List PNM) (i:Nat),DZZ sh env ASZ ->Dmt sh env (DeJ ASZ i)
  | [],_,_=>⟨[],by simp [ACD],by simp [DeJ,A1l],Nat.zero_le _⟩
  | r::_,0,⟨hr,_⟩=>hr
  | _::rs,i+1,⟨_,hrs⟩=>GSx sh env rs i hrs
theorem FCw (sh:Nat) (env:List Int):∀ (a b:List PNM),DZZ sh env a ->DZZ sh env b ->DZZ sh env (a++b)
  | [],_,_,hb=>hb
  | _::as,b,⟨ha,has⟩,hb=>⟨ha,FCw sh env as b has hb⟩
theorem FDD (sh mask:Nat) (env:List Int) (h0:getI env 0=1):
    ∀ (n:Nat) (ASZ:List PNM) (acc:PNM) (s:BS),
      DZZ sh env ASZ ->Dmt sh env acc ->(D0l sh mask (Nat.shiftLeft 1 sh) ASZ acc n s).isSome=true ->False
  | 0,_,acc,_,_,hacc,RI=>by
    simp only [D0l] at RI
    split at RI
    . exact OJ0 sh env h0 acc hacc ‹_›
    . simp at RI
  | n+1,ASZ,acc,s0,Bfj,hacc,RI=>by
    simp only [D0l] at RI
    split at RI
    . exact FDD sh mask env h0 n ASZ _ _ Bfj
        (LFK sh mask env acc _ _ hacc (GSx sh env ASZ _ Bfj)) RI
    . set s:=GY9 s0
      set a:=Nat.land (Nat.shiftRight s.1 1) 127
      set b:=Nat.land (Nat.shiftRight s.1 8) 127
      set v:=Nat.land (Nat.shiftRight s.1 15) 31
      have hr':=LFK sh mask env (DeJ ASZ a) (DeJ ASZ b) v
        (GSx sh env ASZ a Bfj) (GSx sh env ASZ b Bfj)
      exact FDD sh mask env h0 n (GWM sh mask (DeJ ASZ a) (DeJ ASZ b) v::ASZ)
        (GWM sh mask (DeJ ASZ a) (DeJ ASZ b) v) (EHU s 20) ⟨hr',Bfj⟩ hr' RI
theorem LD6 (sh:Nat) (env:List Int)
    (f:List PNM ->BS ->Option BS)
    (hf:∀ ASZ s,DZZ sh env ASZ ->(f ASZ s).isSome=true ->False)
    (ASZ:List PNM) (Bfj:DZZ sh env ASZ):
    ∀ (brs:List (List NR)) (s:BS),
      (∃ br∈brs,AQp env br) ->(HSA sh f ASZ brs s).isSome=true ->False
  | [],_,⟨_,AEr,_⟩,_=>nomatch AEr
  | br::brs',s,⟨br0,AEr,hbr0⟩,RI=>by
    simp only [HSA] at RI
    cases hm:f (DEn sh br++ASZ) s with
    | none=>rw [hm] at RI;simp at RI
    | some s'=>
      rw [hm] at RI
      rcases List.mem_cons.mp AEr with rfl | DFk
      . exact hf (DEn sh br0++ASZ) s (FCw sh env _ ASZ (EGO sh env br0 hbr0) Bfj) (by rw [hm];rfl)
      . exact LD6 sh env f hf ASZ Bfj brs' s' ⟨br0,DFk,hbr0⟩ RI
theorem LEE (sh:Nat) (env:List Int)
    (f:List PNM ->BS ->Option BS)
    (hf:∀ ASZ s,DZZ sh env ASZ ->(f ASZ s).isSome=true ->False)
    (ASZ:List PNM) (Bfj:DZZ sh env ASZ):
    ∀ (brs:List (List Row)) (s:BS),
      (∃ br∈brs,AF4 env br) ->(HST sh f ASZ brs s).isSome=true ->False
  | [],_,⟨_,AEr,_⟩,_=>nomatch AEr
  | br::brs',s,⟨br0,AEr,hbr0⟩,RI=>by
    simp only [HST] at RI
    cases hm:f (packRows sh br++ASZ) s with
    | none=>rw [hm] at RI;simp at RI
    | some s'=>
      rw [hm] at RI
      rcases List.mem_cons.mp AEr with rfl | DFk
      . exact hf (packRows sh br0++ASZ) s (FCw sh env _ ASZ (LEr sh env br0 hbr0) Bfj) (by rw [hm];rfl)
      . exact LEE sh env f hf ASZ Bfj brs' s' ⟨br0,DFk,hbr0⟩ RI
theorem CcX (sh mask:Nat) (env:List Int) (h0:getI env 0=1)
    (K5:List (List (List NR)))
    (DQQ:∀ did,∃ br∈BSE K5 did,AQp env br)
    (BfZ:Nat ->Int ->List (List Row))
    (hDiv:∀ k val,∃ br∈BfZ k val,AF4 env br):
    ∀ (d:Nat) (ASZ:List PNM) (s:BS),
      DZZ sh env ASZ ->(B48 sh mask (Nat.shiftLeft 1 sh) K5 BfZ d ASZ s).isSome=true ->False
  | 0,_,_,_,RI=>by simp [B48] at RI
  | d+1,ASZ,s0,Bfj,RI=>by
    simp only [B48] at RI
    split_ifs at RI with h_op0 h_op1 h_op2 h_op3
    . exact FDD sh mask env h0 _ ASZ _ _ Bfj (GSx sh env ASZ _ Bfj) RI
    . exact LD6 sh env (B48 sh mask (Nat.shiftLeft 1 sh) K5 BfZ d)
        (fun p s hp ho=>CcX sh mask env h0 K5 DQQ BfZ hDiv d p s hp ho)
        ASZ Bfj (BSE K5 _) _ (DQQ _) RI
    . set s:=GY9 s0
      set v:=Nat.land (Nat.shiftRight s.1 3) 31
      set p:=IeN (EHU s 8)
      cases hm:B48 sh mask (Nat.shiftLeft 1 sh) K5 BfZ d (packRow sh [(0,p.1),(v, -1)]::ASZ) p.2 with
      | none=>rw [hm] at RI;simp at RI
      | some s2=>
        rw [hm] at RI
        rcases le_or_gt (getI env v) p.1 with hle | hgt
        . apply CcX sh mask env h0 K5 DQQ BfZ hDiv d (packRow sh [(0,p.1),(v, -1)]::ASZ) p.2
          . refine ⟨FDI sh env _ ?_,Bfj⟩;dsimp only [ACD];rw [h0];omega
          . rw [hm];rfl
        . apply CcX sh mask env h0 K5 DQQ BfZ hDiv d (packRow sh [(0,Int.sub (Int.neg p.1) 1),(v,1)]::ASZ) s2
          . refine ⟨FDI sh env _ ?_,Bfj⟩
            dsimp only [ACD];rw [h0]
            have:Int.sub (Int.neg p.1) 1= -p.1 -1:=rfl
            rw [this];omega
          . exact RI
    . exact LEE sh env (B48 sh mask (Nat.shiftLeft 1 sh) K5 BfZ d)
        (fun p s hp ho=>CcX sh mask env h0 K5 DQQ BfZ hDiv d p s hp ho)
        ASZ Bfj (BfZ _ _) _ (hDiv _ _) RI
    . simp at RI
end Sound
def DPH (d:Ka) (C:Int) (isZero:Bool):Row:=[
  (0, -1),(1, -d.k),(2, -d.r),(3, -(d.e+if isZero then 0 else d.j)),(4, -d.w),
  (7, -d.g),(8, -d.c),(9, -(d.b -d.n)),(10, -d.v),(11, -d.n),(12, -d.p),
  (13, -(d.t+2*d.a)),(14,d.r+d.w+2*d.a),(15, -d.z),(16, -d.l),
  (17, -d.x),(18, -d.s),(19, -d.a),(21, -C)
]
theorem HRs (d:Ka) (C:Int) (isZero:Bool)
    (k r e w a H G c b v i p T u z L xT yT M yW R:Int):
    ACD [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] (DPH d C isZero)=
    -(d.X7 k r e w a G c b v i p T u z L xT yT (if isZero then 0 else e)+C*yW) -1:=by
  unfold DPH
  cases isZero<;>dsimp [ACD,getI,Ka.X7,Ka.val]<;>ring
def FEn (pLo:Nat) (isEq:Bool):List NR:=
  if isEq then [([(6,1)],[(0,pLo)]),([(0,pLo)],[(6,1)])] else [([(6,1)],[(0,pLo)])]
def FEd:List NR:=[([(2,1)],[(3,1)]),([(14,1)],[]),([(0,1)],[(14,1)]),([(13,1)],[(14,2)]),([(0,1)],[(10,1),(14,1)]),([(5,1)],[(10,1),(14,3)]),([(1,1),(11,1)],[(14,1)]),([(2,1),(11,1)],[(14,2)]),([(2,1),(11,1)],[(3,1),(14,1)]),([(19,1)],[]),([(5,1)],[(19,1)]),([(0,1),(19,1)],[(5,1)]),([(6,1),(8,1)],[(7,1)]),([(0,170),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)]),([(8,1)],[]),([(15,1)],[]),([(6,1),(16,1)],[]),([(11,1)],[(9,1)]),([(10,1)],[]),([(11,1)],[]),([(1,2),(11,3)],[(4,1),(9,1),(10,4)]),([(0,1)],[(3,1)]),([(6,2),(17,1)],[]),([(3,1)],[]),([(0,1)],[(10,1),(11,1)]),([(13,1)],[]),([(9,1)],[]),([(12,1)],[]),([(2,1)],[]),([(0,1),(2,2),(11,1)],[(5,1)]),([(5,1)],[]),([(0,34),(4,4),(11,31),(12,1)],[(1,8),(3,1),(5,1)]),([(1,4),(2,1),(11,6)],[(4,2)]),([(1,1),(11,1)],[]),([(2,2),(11,2)],[(19,1)]),([(6,1)],[(0,16)])]
def Her:List NR:=[([(7,1)],[]),([],[(7,1)]),([(0,1)],[(3,1),(10,1),(11,1)]),([(2,1)],[(3,1),(10,2),(14,2)]),([(2,1),(11,1)],[(3,1),(4,1),(10,2)]),([(1,1),(11,1)],[(10,2)]),([(1,1),(4,1),(11,1)],[]),([(5,1),(11,2)],[(4,2)])]
def HTo:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(2,1)],[(4,1)]),([(1,2),(2,1),(11,4)],[(3,1),(4,2),(9,1),(10,4)]),([(2,1)],[(7,1)]),([(2,1)],[(3,1),(6,1)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def HR6:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(2,2),(11,3)],[(4,3),(10,4)]),([(2,1)],[(10,2)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,1),(16,1)],[(20,1)]),([(6,2),(17,1)],[(20,1)]),([(6,1),(16,1)],[(22,1)]),([(6,2),(17,1)],[(22,1)])]
def HTD:List NR:=[([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(4,1)],[(0,1),(2,1)]),([(2,1),(4,1)],[(5,1),(7,2)]),([(5,1),(7,2)],[(2,1),(4,1)]),([(2,2),(11,1)],[(4,1),(10,4)]),([(0,2),(2,4),(7,4),(11,5)],[(3,2),(4,5)]),([(2,6),(11,3)],[(3,1),(5,3),(7,4)]),([(1,2),(5,1),(11,4)],[(3,1),(4,1),(9,2),(10,4)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def EWd:List (List NR):=[
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,1)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def HSQ:List (List NR):=[
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)]),([(3,1)],[]),([],[(3,1)]),([],[(4,1)])]
]
def HSP:List (List NR):=[
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def DZu:List (List NR):=[
  [([],[(14,1)])],
  [([(14,1)],[(0,1)]),([(13,1)],[(0,2)]),([(5,1)],[(0,3)]),([(2,1),(11,1)],[(0,2)]),([(1,1),(11,1)],[(0,1)])]
]
def Dbh:List (List NR):=[
  [([],[(13,1)])],
  [([(13,1)],[(0,2)]),([],[(10,1)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])]
]
def DZt:List (List NR):=[
  [([],[(13,1)])],
  [([(13,1)],[(0,2)]),([(0,28),(4,20),(12,1),(13,4)],[(1,40),(3,5),(5,5),(11,48),(14,10)])]
]
def HeM:List (List NR):=[
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([],[(13,1)]),([(5,1)],[(1,1),(4,2)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,5)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,5),(4,60)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,5),(5,30)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,46),(5,80),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,100)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,36),(5,70),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,80)])]
]
def HeK:List (List NR):=[
  [([(4,1)],[])],
  [([],[(0,1),(4,1)]),([(1,1),(4,1)],[(10,1)])]
]
def HUM:List (List NR):=[
  [([(0,33),(4,4),(11,31)],[(1,8),(3,1),(5,1)])],
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([(0,104),(2,40),(4,20),(11,93),(12,3)],[(1,40),(3,5),(5,15)])]
]
def Dz3:List (List NR):=[
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)])],
  [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)])],
  [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)])],
  [([(7,1)],[(6,4)]),([(8,1)],[(6,4)])]
]
def Frr:List (List NR):=[
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([],[(13,1)]),([(2,2),(3,1)],[(4,1),(5,1)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(3,3),(10,1)],[(0,2),(11,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])],
  [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def Frs:List (List NR):=[
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([(0,1)],[(5,1)])],
  [([],[(13,1)]),([(5,1)],[(0,2)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,41),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(5,1)],[(0,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,21),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def Fon:List (List NR):=[
  [([(13,1)],[(0,2)])],
  [([(11,1)],[(0,1)])],
  [([(0,1)],[(5,1)])],
  [([(3,1)],[]),([],[(3,1)])],
  [([(2,2)],[(4,1),(5,1)])],
  [([(0,152),(2,90),(12,4)],[(1,80),(4,5),(5,40)])]
]
def HUP:List (List NR):=[
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([],[(3,1)])],
  [([(2,2)],[(5,1)])]
]
def HUQ:List (List NR):=[
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
  [([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,76),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
  [([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
  [([(0,456),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
  [([(0,892),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def HeN:List (List NR):=[
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([(0,1)],[(5,1)])],
  [([(0,66),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
  [([(0,66),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,66),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
  [([(0,66),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
  [([(0,396),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
  [([(0,772),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def GWK:List (List NR):=[
  [([(2,1),(11,1)],[(7,2)])],
  [([(2,1),(4,1)],[(5,1),(7,2)])]
]
def FnA:List (List NR):=[
  [([(2,4),(6,1)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)])]
]
def Fl1:List (List NR):=[
  [([(1,1),(4,1)],[(2,1)])],
  [([(1,1),(4,2)],[(5,1),(7,2)])],
  [([(1,2),(4,2),(11,1)],[(2,1),(7,2)])]
]
def FHf:List (List NR):=[
  [([(2,4),(6,1)],[(0,1),(1,4),(4,4)])],
  [([(1,4),(4,4)],[(0,1),(2,4),(6,1)])],
  [([(17,1)],[])],
  [([(7,1)],[(6,2)])]
]
def GUS:List (List NR):=[
  [([(2,4),(4,4),(20,1)],[(5,4),(7,8)])],
  [([(2,2),(11,2),(20,1)],[(7,4)])]
]
def GTW:List (List NR):=[
  [([(7,4)],[(6,1),(20,1)])],
  [([(16,1)],[(7,4)]),([(20,1)],[(7,4)])]
]
def Ic4:List (List NR):=[
  [([(2,4),(4,4),(22,1)],[(5,4),(7,8)])],
  [([(2,2),(11,2),(22,1)],[(7,4)])]
]
def Ibt:List (List NR):=[
  [([(7,4)],[(6,1),(22,1)])],
  [([(16,1)],[(7,4)]),([(22,1)],[(7,4)])]
]
def Etk:List (List NR):=[
  [([(6,2)],[(0,1),(7,1)])],
  [([(7,1)],[(0,1),(6,2)])],
  [([(2,4),(6,9)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,10)]),([(2,4),(6,10)],[(1,4),(4,4)]),([(16,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,11)])]
]
def Etl:List (List NR):=[
  [([(6,3)],[(0,1),(7,1)])],
  [([(7,1)],[(0,1),(6,3)])],
  [([(2,4),(6,15)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,16)]),([(2,4),(6,16)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,17)])]
]
def EGQ:List (List NR):=[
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
def FDd:List (List NR):=[
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(2,4),(6,6),(21,1)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def FkW:List (List NR):=[
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,6)])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,2),(21,1)],[(22,2)])]
]
def DZE:List (List NR):=[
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
def EGP:List (List NR):=[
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
def FDc:List (List NR):=[
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def FkV:List (List NR):=[
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,2),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[(6,3)])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,15)])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,4),(21,1)],[(22,2)])]
]
def DZD:List (List NR):=[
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
def EGK:List (List NR):=[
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
def FDM:List (List NR):=[
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(21,1)],[])]
]
def FkP:List (List NR):=[
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(21,1)],[])]
]
def DY8:List (List NR):=[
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
def Dzk (sel:FifthJet.ABt):List (List NR):=
  match sel with | .WV=>EGQ | .aux=>EGP | .skip=>EGK
def EqM (sel:FifthJet.ABt):List (List NR):=
  match sel with | .WV=>FDd | .aux=>FDc | .skip=>FDM
def FlP (sel:FifthJet.ABt):List (List NR):=
  match sel with | .WV=>FkW | .aux=>FkV | .skip=>FkP
def DPL (sel:FifthJet.ABt):List (List NR):=
  match sel with | .WV=>DZE | .aux=>DZD | .skip=>DY8
def Iap (sel:FifthJet.ABt):List (List (List NR)):=
  [HSQ,DZu,Dbh,DZt,HeM,HeK,HUM,HUP,HUQ,HeN,Dzk sel]
def DDx (sel:FifthJet.ABt):List (List (List NR)):=
  [EWd,DZu,Dbh,DZt,Dz3,GWK,FnA,EqM sel,Fl1,FHf]
def C5y (sel:FifthJet.ABt):List (List (List NR)):=
  [HSP,DZu,Dbh,DZt,Dz3,GUS,GTW,FlP sel,Ic4,Ibt]
def DZH (sel:FifthJet.ABt):List (List (List NR)):=
  [EWd,DZu,Dbh,DZt,Dz3,Frr,Frs,Fon,DPL sel,Etk,Etl]
def EWG (hasHb0 hasHigh:Bool) (k:Nat) (val:Int):List (List Row):=
  match k with
  | 0=>[[[(0,2*val),(2, -1),(3,1)]],[[(0, -2*(val+1)),(2,1),(3, -1)]]]
  | 1=>[[[(0,4*val),(13, -1),(14,2)]],[[(0, -4*(val+1)),(13,1),(14, -2)]]]
  | 2=>[[[(0,16*val),(6, -1)]],[[(0, -16*(val+1)),(6,1)]]]
  | 3=>[[[(0,2*val),(19, -1)]],[[(0, -2*(val+1)),(19,1)]]]
  | 4=>if hasHb0 then [[[(1, -4),(2,4),(4, -4),(6,val)]],[[(1,4),(2, -4),(4,4),(6, -(val+1))]]] else [[]]
  | 5=>[[[(0,4*val),(1, -1),(2,1),(4, -1)]],[[(0, -4*(val+1)),(1,1),(2, -1),(4,1)]]]
  | 6=>[[[(0,2*val),(1, -1),(3,1),(4, -1)]],[[(0, -2*(val+1)),(1,1),(3, -1),(4,1)]]]
  | 7=>if hasHigh then [[[(0,4*val),(2,1),(3, -2),(4, -1),(5,1)]],[[(0, -4*(val+1)),(2, -1),(3,2),(4,1),(5, -1)]]] else [[]]
  | 8=>[[[(0,2*val),(2, -3),(3,1),(7,2)]],[[(0, -2*(val+1)),(2,3),(3, -1),(7, -2)]]]
  | 9=>if hasHigh then [[[(0,4*val),(1, -1),(3, -2),(5, -1)]],[[(0, -4*(val+1)),(1,1),(3,2),(5,1)]]] else [[]]
  | 10=>if hasHigh then [[[(0,2*val),(2,2),(3, -3),(4, -1),(5,1)]],[[(0, -2*(val+1)),(2, -2),(3,3),(4,1),(5, -1)]]] else [[]]
  | 11=>[[[(0,2*val),(2, -1),(3,1),(7,1)]],[[(0, -2*(val+1)),(2,1),(3, -1),(7, -1)]]]
  | 12=>[[[(0,16*val),(7, -1)]],[[(0, -16*(val+1)),(7,1)]]]
  | _=>[[]]
def GUO (sh:Nat) (K5:List (List (List NR))) (BfZ:Nat ->Int ->List (List Row))
    (g:Row) (Pe:List NR) (pLo:Nat) (isEq:Bool) (ws:List Nat):Bool:=
  let B:=Nat.shiftLeft 1 sh
  let mask:=Nat.sub B 1
  let ASZ:=packRow sh g::(DEn sh Pe++DEn sh (FEn pLo isEq++FEd))
  (B48 sh mask B K5 BfZ 48 ASZ (0,0,ws)).isSome
def LEQ (sel:FifthJet.ABt) (shZ shF shN shM:Nat) (pLo:Nat) (isEq:Bool) (d:Ka) (C:Int)
    (cz cf cn cm:List Nat):Bool:=
  GUO shZ (Iap sel) (EWG true false) (DPH d C true) Her pLo isEq cz &&
  GUO shF (DDx sel) (EWG true false) (DPH d C false) HTo pLo isEq cf &&
  GUO shN (C5y sel) (EWG false false) (DPH d C false) HR6 pLo isEq cn &&
  GUO shM (DZH sel) (EWG true true) (DPH d C false) HTD pLo isEq cm
section Bridge
private theorem m0 {α:Type} {a:α} {l:List α}:a∈a::l:= .head _
private theorem mt {α:Type} {a b:α} {l:List α} (h:a∈l):a∈b::l:= .tail _ h
private theorem L6 (env:List Int):∀ (a b:List NR),AQp env a ->AQp env b ->AQp env (a++b)
  | [],_,_,hb=>hb
  | _::as,b,⟨ha,has⟩,hb=>⟨ha,L6 env as b has hb⟩
private theorem L9 {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] FEd:=by
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr,UJ,yR⟩,Zl,vX,YF,Vd,Qe,Wr,W3,Pb,YH,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33⟩:=h.udq
  have h34:=h.oddLimit;have h35:=h.q.hH
  dsimp only [FEd,AQp,AWp,evalPos,getI]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩
private theorem LP {k r e w a H G c b v i p T u z L xT yT M yW R P:Int} {pLo:Nat} {isEq:Bool}
    (Gp2:ubJ P H) (hp:if isEq then P=(pLo:Int)/\ P ≠ 2048 else (pLo:Int)<=P):
    AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] (FEn pLo isEq):=by
  unfold FEn ubJ at*
  cases isEq
  . simp only [Bool.false_eq_true,↓reduceIte] at*;dsimp only [AQp,AWp,evalPos,getI]
    split at Gp2<;>exact ⟨by omega,trivial⟩
  . simp only [↓reduceIte] at*;dsimp only [AQp,AWp,evalPos,getI]
    rw [if_neg hp.2] at Gp2
    exact ⟨by omega,by omega,trivial⟩
private theorem LL {k r e w a H G c b v i p T u z L xT yT M yW R:Int} {hasHb0 hasHigh:Bool}
    (h:uba k r e w a H G c b v i p T u z L xT)
    (I8L:hasHb0=true ->H∣4*(k -r+w))
    (SX:4∣k -r+w)
    (hhi:hasHigh=true ->w=2*G+a -r)
    (dk:Nat) (val:Int):
    ∃ br∈EWG hasHb0 hasHigh dk val,
      AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  have hH:0<H:=by have:=h.q.hH;omega
  have hhp:2∣r -e:=by have:=h.q.hp;omega
  have Pq:16∣G:=dvd_trans h.hd h.hg
  match dk with
  | 0=>
    rcases h.Bru val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 1=>
    rcases h.Gbj val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 2=>
    rcases h.EIq val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 3=>
    rcases CyU a val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 4=>
    cases hasHb0
    . exact ⟨[],m0,trivial⟩
    . rcases ubV (I8L rfl) hH val with hL | hR
      . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by linarith only [hL],trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by linarith only [hR],trivial⟩⟩
  | 5=>
    rcases ubV SX (by decide:(0:Int)<4) val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 6=>
    have hd:2∣k+w -e:=by omega
    rcases ubV hd (by decide:(0:Int)<2) val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 7=>
    cases hasHigh
    . exact ⟨[],m0,trivial⟩
    . have heq:=hhi rfl
      have hd:4∣w -r -a+2*e:=by omega
      rcases ubV hd (by decide:(0:Int)<4) val with hL | hR
      . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 8=>
    have hd:2∣3*r -2*G -e:=by omega
    rcases ubV hd (by decide:(0:Int)<2) val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 9=>
    cases hasHigh
    . exact ⟨[],m0,trivial⟩
    . have heq:=hhi rfl
      have hd:4∣k+a+2*e:=by omega
      rcases ubV hd (by decide:(0:Int)<4) val with hL | hR
      . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 10=>
    cases hasHigh
    . exact ⟨[],m0,trivial⟩
    . have heq:=hhi rfl
      have hd:2∣w -2*r -a+3*e:=by omega
      rcases ubV hd (by decide:(0:Int)<2) val with hL | hR
      . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 11=>
    have hd:2∣r -G -e:=by omega
    rcases ubV hd (by decide:(0:Int)<2) val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | 12=>
    rcases ubV Pq (by decide:(0:Int)<16) val with hL | hR
    . exact ⟨_,m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  | _+13=>exact ⟨[],m0,trivial⟩
private theorem FDe {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈EWd,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.A8P with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem N4 {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT) (hz:Ccs k r e w v i):
    ∃ br∈HSQ,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.A8P with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . obtain ⟨ve,vr,vw,_⟩:=hz.hv h1
    exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem N2 {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hv2:v=1 ->2<=r):
    ∃ br∈HSP,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.A8P with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . have:=hv2 h1
    exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem DzO {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈DZu,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.EsS with hu | ⟨h1,h2,h3,h4,h5⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem Dz4 {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈Dbh,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.fix with h1 | ⟨h1,h2,h3⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem DzN {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈DZt,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.Dnp with h1 | ⟨h1,h2⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
private theorem O2 {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈HeM,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.ucJ with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem O0 {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT) (hz:Ccs k r e w v i):
    ∃ br∈HeK,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.neg hz with h1 | ⟨h1,h2⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
private theorem Nn {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈HUM,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.FH7 with h1 | ⟨h1,h2⟩ | h1
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
private theorem EVw {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G):
    ∃ br∈Dz3,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.bucket hg with h1 | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
private theorem HUN {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (high:B1H k r e w a H G b v i):
    ∃ br∈Frr,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.ubv high with ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2,a3,a4,a5⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem HUO {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (high:B1H k r e w a H G b v i):
    ∃ br∈Frs,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.ueM high with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem HTZ {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (high:B1H k r e w a H G b v i):
    ∃ br∈Fon,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.M7O high with a1 | a1 | a1 | a1 | a1 | a1
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
private theorem Nr {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈HUP,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.GZo with a1 | a1 | a1 | a1
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
private theorem Nt {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈HUQ,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.FIl with a1 | a1 | a1 | ⟨a1,a2⟩ | a1 | a1 | a1
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
private theorem On {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈HeN,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  rcases h.ucM with a1 | a1 | a1 | a1 | ⟨a1,a2⟩ | a1 | a1 | a1
  . exact ⟨_,m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only [AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
private theorem N9 {sel:FifthJet.ABt} {k r e w a H c b v i p T u z L xT yT M yW R:Int}
    (hH:16<=H) (cost:ALz.g.zero H (k -r+w) z L xT yT) (K8:Zero (ubq sel) H (k -r+w) z L xT yW):
    ∃ br∈Dzk sel,AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  change CRY H (k -r+w) L xT yT at cost
  cases sel<;>simp only [ube.MY.Zero,ubq,Cxp,DPf,C6M] at K8<;>
  . rcases cost with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rcases K8 with ⟨_,_,_,w4⟩ | ⟨_,_,_,w4,w5⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      . exact ⟨_,m0,by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    . rcases K8 with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨_,w2,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      . omega
      . omega
      . exact ⟨_,mt (mt m0),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    . rcases K8 with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      . omega
      . omega
      . omega
      . omega
      . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    . rcases K8 with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      . omega
      . omega
      . omega
      . omega
      . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    . rcases K8 with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,w2,w3⟩ | ⟨w1,w2,w3⟩ | ⟨w1,w2⟩
      . omega
      . omega
      . omega
      . omega
      . omega
      . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by dsimp only [Dzk,EGQ,EGP,EGK,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem NL {sel:FifthJet.ABt} {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (hH:16<=H) (hpc:4*(k -r+w)<=H \/(4*(k -r+w)=2*H/\ 0<=L) \/3*H<=4*(k -r+w))
    (cost:ALz.g.X4 H (k -r+w) G a k r w i xT yT)
    (mix:(ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k -r+w))<=yW):
    ∃ br∈EqM sel,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  obtain ⟨cf,_⟩:=cost
  cases sel<;>simp only [ubq,Cxp,DPf,C6M] at mix<;>
  . rcases cf with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
    . exact ⟨_,m0,by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . rcases hpc with hp1 | ⟨hp1,hp2⟩ | hp1
      . omega
      . exact ⟨_,mt (mt m0),by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [EqM,FDd,FDc,FDM,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem N8 {sel:FifthJet.ABt} {k r e w a H G c b v i p T u z L xT yT M yW R:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G)
    (cost:ALz.g.main H (k -r+w) G L xT yT)
    (Bmp:2*H<=G ->(ubq sel).ADd*H<=yW)
    (Dbt:G=H ->Main (ubq sel) H (k -r+w) L xT yW):
    ∃ br∈DPL sel,AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R] br:=by
  have hH:=h.q.hH
  obtain ⟨CMk,_,_,I8Q,hse⟩:=cost
  rcases h.bucket hg with hG | ⟨hG,hc⟩ | ⟨hG,hc⟩ | ⟨hG,hc⟩
  . have h1:=I8Q hG;have hm:=Dbt hG
    simp only [Main,ALz.spec,ubL] at h1
    cases sel<;>simp only [Main,ubq,Cxp,DPf,C6M] at hm<;>
    . rcases h1 with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3,_⟩ | ⟨a1,a2⟩
      . rcases hm with ⟨_,_,_,w4⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . exact ⟨_,m0,by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . omega
        . exact ⟨_,mt m0,by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . omega
        . omega
        . exact ⟨_,mt (mt m0),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . omega
        . omega
        . omega
        . exact ⟨_,mt (mt (mt m0)),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,_,w4⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . omega
        . omega
        . omega
        . omega
        . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        . omega
        . omega
        . omega
        . omega
        . omega
        . exact ⟨_,mt (mt (mt (mt (mt m0)))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3,w4⟩ | ⟨w1,_⟩
        . omega
        . omega
        . omega
        . omega
        . omega
        . omega
        . first
          | exact absurd w4 (by decide)
          | exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        . omega
      . rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩
        . omega
        . omega
        . omega
        . omega
        . omega
        . omega
        . omega
        . rcases hse hG a1 with ⟨eq7,y7⟩ | ge8
          . simp only at y7
            exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
          . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . have yr:=CMk (by omega);have yw:=Bmp (by omega)
    simp only [ALz.spec,ubL] at yr
    cases sel<;>simp only [ubq,Cxp,DPf,C6M] at yw<;>
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . have yr:=CMk (by omega);have yw:=Bmp (by omega)
    simp only [ALz.spec,ubL] at yr
    cases sel<;>simp only [ubq,Cxp,DPf,C6M] at yw<;>
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . have yr:=CMk (by omega);have yw:=Bmp (by omega)
    simp only [ALz.spec,ubL] at yr
    cases sel<;>simp only [ubq,Cxp,DPf,C6M] at yw<;>
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by dsimp only [DPL,DZE,DZD,DY8,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem N6 {sel:FifthJet.ABt} {k r e w a H c b v i p T u z L xT yT yW:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT) (hz:Ccs k r e w v i)
    (cost:ALz.g.zero H (k -r+w) z L xT yT) (K8:Zero (ubq sel) H (k -r+w) z L xT yW) (did:Nat):
    ∃ br∈BSE (Iap sel) did,
      AQp [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0] br:=by
  match did with
  | 0=>exact N4 h hz
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact O2 h
  | 5=>exact O0 h hz
  | 6=>exact Nn h
  | 7=>exact Nr h
  | 8=>exact Nt h
  | 9=>exact On h
  | 10=>exact N9 h.q.hH cost K8
  | _+11=>exact ⟨[],m0,trivial⟩
private theorem N7 {sel:FifthJet.ABt} {k r e w a H G c b v i p T u z L xT yT yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G)
    (hf:2*G -i<=r \/2*G+a<=w+r)
    (hpc:4*(k -r+w)<=H \/(4*(k -r+w)=2*H/\ 0<=L) \/3*H<=4*(k -r+w))
    (cost:ALz.g.X4 H (k -r+w) G a k r w i xT yT)
    (mix:(ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k -r+w))<=yW) (did:Nat):
    ∃ br∈BSE (DDx sel) did,
      AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0] br:=by
  match did with
  | 0=>exact FDe h
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact EVw h hg
  | 5=>
    rcases hf with h1 | h2
    . exact ⟨_,m0,by dsimp only [DDx,BSE,GWK,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [DDx,BSE,GWK,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | 6=>
    rcases hpc with h1 | ⟨h1,h2⟩ | h3
    . exact ⟨_,m0,by dsimp only [DDx,BSE,FnA,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by dsimp only [DDx,BSE,FnA,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by dsimp only [DDx,BSE,FnA,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | 7=>exact NL h.q.hH hpc cost mix
  | 8=>
    by_cases ht:k -r+w<0
    . rcases cost.2.2 ht with h1 | h2
      . exact ⟨_,mt m0,by dsimp only [DDx,BSE,Fl1,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by dsimp only [DDx,BSE,Fl1,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,m0,by dsimp only [DDx,BSE,Fl1,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | 9=>
    by_cases h1:4*(k -r+w)=H
    . rcases h.EMp hg cost.2 h1 with hx | h2G
      . exact ⟨_,mt (mt m0),by dsimp only [DDx,BSE,FHf,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by dsimp only [DDx,BSE,FHf,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne h1 with hlt | hgt
      . exact ⟨_,m0,by dsimp only [DDx,BSE,FHf,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [DDx,BSE,FHf,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | _+10=>exact ⟨[],m0,trivial⟩
private theorem N5 {sel:FifthJet.ABt} {k r e w a H G c b v i p T u z L xT yT yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (high:B1H k r e w a H G b v i)
    (cost:ALz.g.main H (k -r+w) G L xT yT)
    (Bmp:2*H<=G ->(ubq sel).ADd*H<=yW)
    (Dbt:G=H ->Main (ubq sel) H (k -r+w) L xT yW) (did:Nat):
    ∃ br∈BSE (DZH sel) did,
      AQp [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0] br:=by
  have hb2:=cost.2.1
  have hb3:=cost.2.2.1
  match did with
  | 0=>exact FDe h
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact EVw h high.hi
  | 5=>exact HUN h high
  | 6=>exact HUO h high
  | 7=>exact HTZ h high
  | 8=>exact N8 h high.hi cost Bmp Dbt
  | 9=>
    by_cases hG:G=2*H
    . rcases hb2 hG with h1 | ⟨h2a,h2b⟩ | h3
      . exact ⟨_,mt (mt m0),by dsimp only [DZH,BSE,Etk,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by dsimp only [DZH,BSE,Etk,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [DZH,BSE,Etk,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_,m0,by dsimp only [DZH,BSE,Etk,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [DZH,BSE,Etk,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | 10=>
    by_cases hG:G=3*H
    . rcases hb3 hG with h1 | ⟨h2a,h2b,h2c⟩ | h3
      . exact ⟨_,mt (mt m0),by dsimp only [DZH,BSE,Etl,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by dsimp only [DZH,BSE,Etl,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [DZH,BSE,Etl,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_,m0,by dsimp only [DZH,BSE,Etl,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by dsimp only [DZH,BSE,Etl,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
  | _+11=>exact ⟨[],m0,trivial⟩
theorem CcV (sel:FifthJet.ABt) (shZ shF shN shM:Nat) (P:Int) (pLo:Nat) (isEq:Bool)
    (d:Ka) (C:Int) (cz cf cn cm:List Nat)
    (hp:if isEq then P=(pLo:Int)/\ P ≠ 2048 else (pLo:Int)<=P)
    (RI:LEQ sel shZ shF shN shM pLo isEq d C cz cf cn cm=true):ANP sel P d C:=by
  unfold LEQ GUO at RI
  simp only [Bool.and_eq_true] at RI
  obtain ⟨⟨⟨hZ,hF⟩,hN⟩,hM⟩:=RI
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT yW h OA hb0 hz cost K8
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0]
    have hgR:0<=ACD env (DPH d C true):=by rw [HRs];simp;omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩:=h.noG hz
    have Gp5:AQp env Her:=by
      dsimp only [env,Her,AQp,AWp,evalPos,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have SX:4∣k -r+w:=by have:=dvd_trans h.hd hb0;omega
    have Kj:=EGO shZ env _ (L6 env _ _ (LP OA hp) (L9 h))
    exact CcX shZ (Nat.sub (Nat.shiftLeft 1 shZ) 1) env rfl (Iap sel) (N6 h hz cost K8)
      (EWG true false) (LL h (fun _=>hb0) SX (fun h=>by simp at h)) 48
      (packRow shZ (DPH d C true)::(DEn shZ Her++DEn shZ (FEn pLo isEq++FEd))) (0,0,cz)
      ⟨FDI shZ env _ hgR,FCw shZ env _ _ (EGO shZ env _ Gp5) Kj⟩ hZ
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hb0 hg ie hw hf hpc cost mix
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0]
    have hgR:0<=ACD env (DPH d C false):=by rw [HRs];simp;omega
    obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
    have COl:AQp env HTo:=by
      dsimp only [env,HTo,AQp,AWp,evalPos,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have SX:4∣k -r+w:=by have:=dvd_trans h.hd hb0;omega
    have Kj:=EGO shF env _ (L6 env _ _ (LP OA hp) (L9 h))
    exact CcX shF (Nat.sub (Nat.shiftLeft 1 shF) 1) env rfl (DDx sel) (N7 h hg hf hpc cost mix)
      (EWG true false) (LL h (fun _=>hb0) SX (fun h=>by simp at h)) 48
      (packRow shF (DPH d C false)::(DEn shF HTo++DEn shF (FEn pLo isEq++FEd))) (0,0,cf)
      ⟨FDI shF env _ hgR,FCw shF env _ _ (EGO shF env _ COl) Kj⟩ hF
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hg ie hk hs hv hL hX cost mix
    apply Int.not_lt.mp;intro hlt
    obtain ⟨M0,nu0,lmu0,xmu0,nuq0,C7e,eqn0⟩:=cost
    obtain ⟨R0,nu1,lmu1,xmu1,nuq1,rest1,eqn1⟩:=mix
    have rv:=h.GZS hv
    have hH:=h.q.hH
    have SX:4∣k -r+w:=by rw [hk];simp
    let M:Int:=if G=H then min M0 R0 else M0
    let R:Int:=if G=H then min M0 R0 else R0
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW,R]
    have hgR:0<=ACD env (DPH d C false):=by rw [HRs];simp;omega
    have P8:4*(a+2*G -w -r)<=M \/4*G -2*(r+i)<=M:=by
      dsimp only [M];split
      . rcases le_total M0 R0 with hle | hle
        . rw [min_eq_left hle];exact nu0
        . rw [min_eq_right hle];exact nu1
      . exact nu0
    have P9:4*(a+2*G -w -r)<=R \/4*G -2*(r+i)<=R:=by
      dsimp only [R];split
      . rcases le_total M0 R0 with hle | hle
        . rw [min_eq_left hle];exact nu0
        . rw [min_eq_right hle];exact nu1
      . exact nu1
    have Q3:M -H<=L:=by dsimp only [M];split<;>omega
    have Q4:M -2*H<=xT:=by dsimp only [M];split<;>omega
    have Q6:R -H<=L:=by dsimp only [R];split<;>omega
    have Q7:R -2*H<=xT:=by dsimp only [R];split<;>omega
    have P5:4*G -H<M ->4*G<=L/\ 4*G<=M:=by
      dsimp only [M];split
      . intro hgt;rcases le_total M0 R0 with hle | hle
        . rw [min_eq_left hle] at hgt ⊢;exact nuq0 hgt
        . rw [min_eq_right hle] at hgt ⊢;exact nuq1 hgt
      . exact nuq0
    have P6:4*G -H<R ->4*G<=L/\ 4*G<=R:=by
      dsimp only [R];split
      . intro hgt;rcases le_total M0 R0 with hle | hle
        . rw [min_eq_left hle] at hgt ⊢;exact nuq0 hgt
        . rw [min_eq_right hle] at hgt ⊢;exact nuq1 hgt
      . exact nuq1
    have hnb:AQp env HR6:=by
      dsimp only [env,HR6,AQp,AWp,evalPos,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hdm:∀ did,∃ br∈BSE (C5y sel) did,AQp env br:=by
      intro did;match did with
      | 0=>exact N2 h hv
      | 1=>exact DzO h
      | 2=>exact Dz4 h
      | 3=>exact DzN h
      | 4=>exact EVw h hg
      | 5=>
        rcases P8 with h1 | h2
        . exact ⟨_,m0,by dsimp only [C5y,BSE,GUS,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt m0,by dsimp only [C5y,BSE,GUS,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      | 6=>
        rcases le_or_gt M (4*G -H) with hle | hgt
        . exact ⟨_,m0,by dsimp only [C5y,BSE,GTW,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
        . obtain ⟨h1,h2⟩:=P5 hgt
          exact ⟨_,mt m0,by dsimp only [C5y,BSE,GTW,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
      | 7=>
        rcases h.step hg with hG | h2G
        . have e0:=eqn0 hG;have e1:=eqn1 hG
          simp only [ALz.spec,ubL] at e0
          have Q0:M<=M0:=by dsimp only [M];rw [if_pos hG];exact min_le_left _ _
          have Q1:M<=R0:=by dsimp only [M];rw [if_pos hG];exact min_le_right _ _
          cases sel<;>simp only [ubq,Cxp,DPf,C6M] at e1<;>
          . rcases le_or_gt M H with h1 | h1
            . have hy0: -5*H<=yT:=by rcases e0 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega
              exact ⟨_,m0,by dsimp only [C5y,BSE,FlP,FkW,FkV,FkP,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by rcases e1 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
            . rcases le_or_gt M (2*H) with h2 | h2
              . have N0:2*H<=L/\ 0<=xT/\ 2*H<=yT:=by rcases e0 with ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩<;>omega
                exact ⟨_,mt m0,by dsimp only [C5y,BSE,FlP,FkW,FkV,FkP,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
              . rcases le_or_gt M (3*H) with h3 | h3
                . have N0:2*H<=L/\ H<=xT/\ 9*H<=yT:=by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩<;>omega
                  exact ⟨_,mt (mt m0),by dsimp only [C5y,BSE,FlP,FkW,FkV,FkP,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
                . have N0:4*H<=L/\ 3*H<=xT/\ 9*H<=yT:=by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,b,c⟩<;>omega
                  exact ⟨_,mt (mt (mt m0)),by dsimp only [C5y,BSE,FlP,FkW,FkV,FkP,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,a⟩<;>omega,trivial⟩⟩
        . have UA:G ≠ H:=by omega
          have Q9:M=M0:=by dsimp only [M];rw [if_neg UA]
          have QL:R=R0:=by dsimp only [R];rw [if_neg UA]
          have yr0:=C7e UA;have yr1:=rest1 UA
          simp only [ALz.spec,ubL] at yr0
          cases sel<;>simp only [ubq,Cxp,DPf,C6M] at yr1<;>
            exact ⟨_,mt (mt (mt (mt m0))),by dsimp only [C5y,BSE,FlP,FkW,FkV,FkP,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      | 8=>
        rcases P9 with h1 | h2
        . exact ⟨_,m0,by dsimp only [C5y,BSE,Ic4,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt m0,by dsimp only [C5y,BSE,Ic4,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
      | 9=>
        rcases le_or_gt R (4*G -H) with hle | hgt
        . exact ⟨_,m0,by dsimp only [C5y,BSE,Ibt,env,AQp,AWp,evalPos,getI];exact ⟨by omega,trivial⟩⟩
        . obtain ⟨h1,h2⟩:=P6 hgt
          exact ⟨_,mt m0,by dsimp only [C5y,BSE,Ibt,env,AQp,AWp,evalPos,getI];exact ⟨by omega,by omega,trivial⟩⟩
      | _+10=>exact ⟨[],m0,trivial⟩
    have Kj:=EGO shN env _ (L6 env _ _ (LP OA hp) (L9 h))
    exact CcX shN (Nat.sub (Nat.shiftLeft 1 shN) 1) env rfl (C5y sel) hdm
      (EWG false false) (LL h (fun h=>by simp at h) SX (fun h=>by simp at h)) 48
      (packRow shN (DPH d C false)::(DEn shN HR6++DEn shN (FEn pLo isEq++FEd))) (0,0,cn)
      ⟨FDI shN env _ hgR,FCw shN env _ _ (EGO shN env _ hnb) Kj⟩ hN
  . intro k r e w a H G c b v i p T u z L xT yT yW h OA hb0 high cost Bmp Dbt _
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,yW,0]
    have hgR:0<=ACD env (DPH d C false):=by rw [HRs];simp;omega
    obtain ⟨lm,la,lb⟩:=h.AY9 high
    have hhi:=high.hi;have MD8:=high.src;have hhw:=high.hw;have heq:=high.eq;have hw2:=high.w2;have hw5:=high.w5
    have hpb:AQp env HTD:=by
      dsimp only [env,HTD,AQp,AWp,evalPos,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have SX:4∣k -r+w:=by have:=dvd_trans h.hd hb0;omega
    have Kj:=EGO shM env _ (L6 env _ _ (LP OA hp) (L9 h))
    exact CcX shM (Nat.sub (Nat.shiftLeft 1 shM) 1) env rfl (DZH sel) (N5 h high cost Bmp Dbt)
      (EWG true true) (LL h (fun _=>hb0) SX (fun _=>high.eq)) 48
      (packRow shM (DPH d C false)::(DEn shM HTD++DEn shM (FEn pLo isEq++FEd))) (0,0,cm)
      ⟨FDI shM env _ hgR,FCw shM env _ _ (EGO shM env _ hpb) Kj⟩ hM
end Bridge
end ProximityPrize.SubmissionBinaryLower.ZWMix

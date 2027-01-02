import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open jZ BetaKernel.Table
structure axw (x:ℕ→ℚ)(z:ℚ):Prop where
 row:bcD x
 hz:z<=x 8
 short39:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6
 op1:uhL x z<295074
 op2:akT x z<303531
 op3:akU x z<300866
structure aku (x:ℕ→ℚ)(z:ℚ):Prop where
 low:x 4+x 5<=20272
 high:x 6<=23813
 den:193329<=z
 aoy:x 4+x 5+x 6<=24100
 size:4*x 1+5*(x 4+x 5)<=1048577+z
 gap:x 1+(x 4+x 5)<=108829+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)<=348200
 aUZ:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5<=174500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4194303+8*x 6 \/
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)<=3145727+6*x 6 \/
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+6*(x 15-2*x 19)<=3145727+6*x 6
structure ay8 (x:ℕ→ℚ)(z ee db dt du ix sl back:ℚ):Prop where
 core:axw x z
 tail:al5.eDd x z ee
 Ov:cP0 x ix
 dn:0<=db
 tn:0<=dt
 un:0<=du
 sn:0<=sl
 si:sl<=ix
 ht:z+4*dt<=x 8
 ha:x 8+4*ix+sl<=x 1
 hb:x 9+2*ix+sl+2<=x 1
 hm:x 10+4*ix+sl+5<=2*x 1
 bn:0<=back
 floor71:du+9*dt<=back
 geo79:(x 10=x 11/\2*x 8+4*x 14<=x 10\/x 10=2*x 8+4*x 14/\x 11<=x 10\/x 11=2*x 8+4*x 14/\x 10<=x 11) /\
  (x 8+x 9-2*x 15+4*((x 18-x 19)/2)=x 15-2*x 19+4*x 16/\2*(x 17-x 19)<=x 8+x 9-2*x 15+4*((x 18-x 19)/2)\/x 8+x 9-2*x 15+4*((x 18-x 19)/2)=2*(x 17-x 19)/\x 15-2*x 19+4*x 16<=x 8+x 9-2*x 15+4*((x 18-x 19)/2)\/x 15-2*x 19+4*x 16=2*(x 17-x 19)/\x 8+x 9-2*x 15+4*((x 18-x 19)/2)<=x 15-2*x 19+4*x 16)
theorem aei.hTS{x:ℕ→ℚ}{z:ℚ}(h:aei x z)(_h6:0<=x 6):aku x z :=
 ⟨h.low,h.high,h.den,h.aoy,h.size,h.gap,h.width,h.range,h.aUZ,
  h.volume.trans (by norm_num),h.variation,h.close67⟩
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.abj
inductive aw6 (α:Type) where
 | leaf (v:α)
 | node (l r:aw6 α)
structure OB where
 p:Nat
 n:Nat
 r:Nat
inductive QE where
 | v (i:Nat)
 | k (c:Int)
 | a (x y:QE)
 | s (x y:QE)
 | m (c:Int)(x:QE)
 | mr (x:QE)(c:Int)
 | d (x:QE)(q:Nat)
 | n (x:QE)
inductive QR where
 | le (x y:QE)
 | lt (x y:QE)
 | eq (x y:QE)
inductive b5K where
 | z
 | a (i w:Nat)(tl:b5K)
 | b (i0 w0 i1 w1 i2 w2 i3 w3:Nat)(tl:b5K)
inductive bBc where
 | le (x y:QE)(D wGoal:Nat)(row:b5K)
 | lt (x y:QE)(D wGoal:Nat)(row:b5K)
 | fls (row:b5K)
noncomputable def getQ (l:List ℚ):Nat->ℚ :=
 @List.rec ℚ (fun _=>Nat->ℚ) (fun _=>0)
  (fun x _ ih i => @Nat.casesOn (fun _=>ℚ) i x (fun j=>ih j)) l
noncomputable def apD (env:List ℚ)(e:QE):ℚ :=
 @QE.rec (fun _=>ℚ)
  (fun i=>getQ env i)
  (fun c=>(c:ℚ))
  (fun _ _ x y=>x+y)
  (fun _ _ x y=>x-y)
  (fun c _ x=>(c:ℚ)*x)
  (fun _ c x=>x*(c:ℚ))
  (fun _ q x=>x/(q:ℚ))
  (fun _ x=>-x) e
noncomputable def jaY (env:List ℚ)(r:QR):Prop :=
 @QR.casesOn (fun _=>Prop) r
  (fun x y=>apD env x<=apD env y)
  (fun x y=>apD env x < apD env y)
  (fun x y=>apD env x=apD env y)
@[reducible] noncomputable def AllQR (env:List ℚ)(rs:List (QR×Nat)):Prop :=
 @List.rec (QR×Nat) (fun _=>Prop) True (fun p _ ih=>jaY env p.1/\ih) rs
noncomputable def cRJ (env:List ℚ)(g:bBc):Prop :=
 @bBc.casesOn (fun _=>Prop) g
  (fun x y _ _ _=>apD env x<=apD env y)
  (fun x y _ _ _=>apD env x < apD env y)
  (fun _=>False)
@[reducible] noncomputable def AllGoals (env:List ℚ)(gs:List bBc):Prop :=
 @List.rec bBc (fun _=>Prop) True (fun g _ ih=>cRJ env g/\ih) gs
def zNC:OB:=⟨0,0,0⟩
@[inline] def addNC (a b:OB):OB :=
 @OB.casesOn (fun _=>OB) a fun p1 n1 r1 =>
 @OB.casesOn (fun _=>OB) b fun p2 n2 r2 =>
  ⟨Nat.add p1 p2,Nat.add n1 n2,Nat.add r1 r2⟩
@[inline] def subNC (a b:OB):OB :=
 @OB.casesOn (fun _=>OB) a fun p1 n1 r1 =>
 @OB.casesOn (fun _=>OB) b fun p2 n2 r2 =>
  ⟨Nat.add p1 n2,Nat.add n1 p2,Nat.add r1 r2⟩
@[inline] def negNC (a:OB):OB :=
 @OB.casesOn (fun _=>OB) a fun p1 n1 r1=>⟨n1,p1,r1⟩
@[inline] def scaleIntNC (c:Int)(a:OB):OB :=
 @OB.casesOn (fun _=>OB) a fun p1 n1 r1 =>
 @Int.casesOn (fun _=>OB) c
  (fun m=>⟨Nat.mul m p1,Nat.mul m n1,Nat.mul m r1⟩)
  (fun m=>let k:=Nat.add m 1;⟨Nat.mul k n1,Nat.mul k p1,Nat.mul k r1⟩)
@[inline] def scaleNatNC (w:Nat)(a:OB):OB :=
 @OB.casesOn (fun _=>OB) a fun p1 n1 r1 =>
  ⟨Nat.mul w p1,Nat.mul w n1,Nat.mul w r1⟩
noncomputable def apu (sh n:Nat)(e:QE):Nat->OB×Bool :=
  @QE.rec (fun _=>Nat->OB×Bool)
    (fun i D => @Bool.casesOn (fun _=>OB×Bool) (Nat.blt i n) (zNC,true)
      (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))),0,D⟩,true))
    (fun c D =>
      @Int.casesOn (fun _=>OB×Bool) c
        (fun m=>let v:=Nat.mul m D;(⟨v,0,v⟩,true))
        (fun m=>let v:=Nat.mul (Nat.add m 1) D;(⟨0,v,v⟩,true)))
    (fun _ _ ihx ihy D =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihx D) fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihy D) fun cy oy =>
        (addNC cx cy,ox && oy))
    (fun _ _ ihx ihy D =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihx D) fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihy D) fun cy oy =>
        (subNC cx cy,ox && oy))
    (fun c _ ihx D =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihx D) fun cx ox =>
        (scaleIntNC c cx,ox))
    (fun _ c ihx D =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihx D) fun cx ox =>
        (scaleIntNC c cx,ox))
    (fun _ q ihx D =>
      @Bool.casesOn (fun _=>OB×Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
        (zNC,false)
        (ihx (Nat.div D q)))
    (fun _ ihx D =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (ihx D) fun cx ox =>
        (negNC cx,ox))
    e
noncomputable def aMK {α:Type}(t:aw6 α)(i:Nat):α :=
  @aw6.rec α (fun _=>Nat->α)
    (fun v _=>v)
    (fun _ _ ihl ihr idx =>
      @Bool.casesOn (fun _=>α) (Nat.beq (Nat.land idx 1) 0)
        (ihr (Nat.shiftRight idx 1))
        (ihl (Nat.shiftRight idx 1))) t i
noncomputable def a77 {α:Type}(t:aw6 α)(i:Nat)(val:α):aw6 α :=
  @aw6.rec α (fun _=>Nat->aw6 α)
    (fun _ _ => .leaf val)
    (fun l r ihl ihr idx =>
      @Bool.casesOn (fun _=>aw6 α) (Nat.beq (Nat.land idx 1) 0)
        (.node l (ihr (Nat.shiftRight idx 1)))
        (.node (ihl (Nat.shiftRight idx 1)) r)) t i
noncomputable def mkR {α:Type}(d:Nat)(v:α):aw6 α :=
 @Nat.rec (fun _=>aw6 α) (.leaf v) (fun _ ih => .node ih ih) d
noncomputable def byX (sh n:Nat)(rs:List (QR×Nat)) :
    aw6 OB->Nat->Bool->aw6 OB×Bool :=
  @List.rec (QR×Nat) (fun _=>aw6 OB->Nat->Bool->aw6 OB×Bool)
    (fun arr _ ok=>(arr,ok))
    (fun p _ ih arr idx ok =>
      @Prod.casesOn QR Nat (fun _=>aw6 OB×Bool) p fun r D =>
      let dOk:=Nat.blt 0 D
      @QR.casesOn (fun _=>aw6 OB×Bool) r
        (fun x y =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) fun cx ox =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) fun cy oy =>
            ih (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (ok && dOk && ox && oy))
        (fun x y =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) fun cx ox =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) fun cy oy =>
            ih (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (ok && dOk && ox && oy))
        (fun x y =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) fun cx ox =>
          @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) fun cy oy =>
            let arr1:=a77 arr idx (subNC cy cx)
            let arr2:=a77 arr1 (Nat.add idx 1) (subNC cx cy)
            ih arr2 (Nat.add idx 2) (ok && dOk && ox && oy)))
    rs
noncomputable def dzJ (arr:aw6 OB)(row:b5K):OB :=
  @b5K.rec (fun _=>OB)
    zNC
    (fun i w _ ih=>addNC (scaleNatNC w (aMK arr i)) ih)
    (fun i0 w0 i1 w1 i2 w2 i3 w3 _ ih =>
      addNC (addNC (addNC (scaleNatNC w0 (aMK arr i0)) (scaleNatNC w1 (aMK arr i1)))
                   (addNC (scaleNatNC w2 (aMK arr i2)) (scaleNatNC w3 (aMK arr i3)))) ih)
    row
@[inline] def okNC_le0 (B:Nat)(c:OB):Bool :=
 @OB.casesOn (fun _=>Bool) c fun p n r =>
  Nat.ble p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B
@[inline] def okNC_lt0 (B:Nat)(c:OB):Bool :=
 @OB.casesOn (fun _=>Bool) c fun p n r =>
  Nat.blt p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B
noncomputable def eqm (sh n B:Nat)(arr:aw6 OB)(g:bBc):Bool :=
  @bBc.casesOn (fun _=>Bool) g
    (fun x y D wGoal row =>
      Nat.blt 0 D && Nat.blt 0 wGoal &&
      @Prod.casesOn OB Bool (fun _=>Bool) (apu sh n x D) fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>Bool) (apu sh n y D) fun cy oy =>
        ox && oy && okNC_le0 B (addNC (scaleNatNC wGoal (subNC cx cy)) (dzJ arr row)))
    (fun x y D wGoal row =>
      Nat.blt 0 D && Nat.blt 0 wGoal &&
      @Prod.casesOn OB Bool (fun _=>Bool) (apu sh n x D) fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>Bool) (apu sh n y D) fun cy oy =>
        ox && oy && okNC_lt0 B (addNC (scaleNatNC wGoal (subNC cx cy)) (dzJ arr row)))
    (fun row=>okNC_lt0 B (dzJ arr row))
noncomputable def eo1 (sh n:Nat)(base:List (QR×Nat))(goals:List bBc):Bool :=
 let B:=Nat.shiftLeft 1 sh
 @Prod.casesOn (aw6 OB) Bool (fun _=>Bool) (byX sh n base (mkR 7 zNC) 0 true)
  fun arr ok =>
   ok && @List.rec bBc (fun _=>Bool) true (fun g _ ih=>eqm sh n B arr g && ih) goals
section Sound
private theorem coR(a b:Nat):Nat.add a b=a+b:=rfl
private theorem bEF(a b:Nat):Nat.mul a b=a*b:=rfl
private theorem hxL(a b:Nat):Nat.sub a b=a-b:=rfl
private theorem elC(k:Nat):Nat.shiftLeft 1 k=2^k:=by
 change 1 <<< k=2^k;rw [Nat.shiftLeft_eq,one_mul]
private def axO:List Int->List Int->Int
 | x ::xs,e ::es=>x*e+axO xs es
 | _,_=>0
private def dotQ:List Int->List ℚ->ℚ
 | x ::xs,e ::es=>(x:ℚ)*e+dotQ xs es
 | _,_=>0
private def amN:List Int->List Int->List Int
 | [],ys=>ys
 | x ::xs,[]=>x ::xs
 | x ::xs,y ::ys=>(x+y) ::amN xs ys
private def apJ(c:Int):List Int->List Int
 | []=>[]
 | x ::xs=>c*x ::apJ c xs
private def ayr:Nat->List Int
 | 0=>[1]
 | k+1=>0 ::ayr k
private def aBn(B:Int):Nat->Int->List Int
 | 0,_=>[]
 | k+1,p=>p ::aBn B k (p*B)
private def bbb(M:Nat)(xs:List Int):Prop := ∀ x∈xs,x.natAbs<=M
private theorem eqy : ∀ (xs ys env:List Int),axO (amN xs ys) env=axO xs env+axO ys env
 | [],ys,env=>by simp [amN,axO]
 | x ::xs,[],env=>by cases env<;>simp [amN,axO]
 | x ::xs,y ::ys,[]=>by simp [amN,axO]
 | x ::xs,y ::ys,e ::es=>by simp only[amN,axO,eqy xs ys es];ring
private theorem cbM(c:Int) : ∀ (xs env:List Int),axO (apJ c xs) env=c*axO xs env
 | [],env=>by simp [apJ,axO]
 | x ::xs,[]=>by simp [apJ,axO]
 | x ::xs,e ::es=>by simp only[apJ,axO,cbM c xs es];ring
private theorem bY7 : ∀ (xs ys:List Int)(env:List ℚ),dotQ (amN xs ys) env=dotQ xs env+dotQ ys env
 | [],ys,env=>by simp [amN,dotQ]
 | x ::xs,[],env=>by cases env<;>simp [amN,dotQ]
 | x ::xs,y ::ys,[]=>by simp [amN,dotQ]
 | x ::xs,y ::ys,e ::es=>by simp only[amN,dotQ,bY7 xs ys es];push_cast;ring
private theorem bmb(c:Int) : ∀ (xs:List Int)(env:List ℚ),dotQ (apJ c xs) env=(c:ℚ)*dotQ xs env
 | [],env=>by simp [apJ,dotQ]
 | x ::xs,[]=>by simp [apJ,dotQ]
 | x ::xs,e ::es=>by simp only[apJ,dotQ,bmb c xs es];push_cast;ring
private theorem fAn : ∀ (i:Nat)(env:List ℚ),dotQ (ayr i) env=getQ env i
 | 0,[]=>rfl
 | 0,e ::es=>by simp [ayr,dotQ,getQ]
 | k+1,[]=>by simp [ayr,dotQ,getQ]
 | k+1,e ::es=>by
  change ((0:Int):ℚ)*e+dotQ (ayr k) es=getQ es k
  simp [fAn k es]
private theorem fI8 : ∀ (env:List ℚ)(i:Nat),env.length<=i->getQ env i=0
 | [],_,_=>rfl
 | _ ::es,0,h=>by simp at h
 | _ ::es,i+1,h=>by
  change getQ es i=0
  exact fI8 es i (by simp at h;omega)
private theorem cRj(M:Nat):bbb M []:=by simp [bbb]
private theorem bGa{M:Nat}{x:Int}{xs:List Int} :
 bbb M (x ::xs)↔x.natAbs<=M/\bbb M xs:=by simp [bbb]
private theorem fQb{M N:Nat}{xs:List Int}(h:M<=N)(hx:bbb M xs):bbb N xs :=
 fun x hx'=>le_trans (hx x hx') h
private theorem eql{M N:Nat} : ∀ {xs ys:List Int},bbb M xs->bbb N ys->bbb (M+N) (amN xs ys)
 | [],ys,_,hy=>fQb (by omega) hy
 | x ::xs,[],hx,_=>fQb (by omega) hx
 | x ::xs,y ::ys,hx,hy=>by
  rw [bGa] at hx hy
  rw [amN,bGa]
  exact⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),eql hx.2 hy.2⟩
private theorem cbJ{M:Nat}(c:Int) : ∀ {xs:List Int},bbb M xs->bbb (c.natAbs*M) (apJ c xs)
 | [],_=>cRj _
 | x ::xs,hx=>by
  rw [bGa] at hx
  rw [apJ,bGa,Int.natAbs_mul]
  exact⟨Nat.mul_le_mul_left _ hx.1,cbJ c hx.2⟩
private theorem fNI : ∀ i:Nat,bbb 1 (ayr i)
 | 0=>by simp [bbb,ayr]
 | k+1=>by rw [ayr,bGa];exact⟨by simp,fNI k⟩
private theorem dvV(B:Int) : ∀ (k:Nat)(g:List Int)(p q:Int),
  axO g (aBn B k (p*q))=p*axO g (aBn B k q)
 | 0,g,p,q=>by cases g<;>simp [aBn,axO]
 | k+1,[],p,q=>by simp [aBn,axO]
 | k+1,x ::g,p,q=>by
  rw [aBn,aBn,axO,axO,mul_assoc,dvV B k g p (q*B)];ring
private theorem enO(B h a:Int)(M:Nat)(hB:2*(M:Int) < B)(ha:a.natAbs<=M)
    (hs:(a+B*h).natAbs<=M):h=0:=by
  rcases lt_trichotomy h 0 with hl | he | hg
  · have:B*h <=-B:=by nlinarith
    omega
  ·exact he
  · have:B<=B*h:=by nlinarith
    omega
private theorem elm(B:Int)(M:Nat)(hB:2*(M:Int) < B) :
  ∀ (k:Nat)(g:List Int),bbb M g->axO g (aBn B k 1)=0 ->
   ∀ e:List ℚ,e.length=k->dotQ g e=0
 | 0,g,_,_,e,he=>by rw [List.length_eq_zero_iff] at he;subst he;cases g<;>rfl
 | k+1,[],_,_,e,_=>by cases e<;>rfl
 | k+1,a ::g,hb,h0,e,he=>by
  rw [bGa] at hb
  rw [aBn,axO,mul_one,show (1:Int)*B=B*1 by ring,dvV] at h0
  have hz:=enO B (axO g (aBn B k 1)) a M hB hb.1 (by rw [h0];simp)
  rw [hz] at h0
  have ha:a=0:=by simpa using h0
  cases e with
  | nil=>simp at he
  | cons x e =>
   simp only[List.length_cons,Nat.add_right_cancel_iff] at he
   rw [dotQ,ha,elm B M hB k g hb.2 hz e he];simp
private theorem fBy(B:Int) :
    ∀ (n i:Nat)(p:Int),axO (ayr i) (aBn B n p)=if i < n then p*B^i else 0
  | 0,i,p=>by cases i<;>simp [aBn,ayr,axO]
  | n+1,0,p=>by simp [aBn,ayr,axO]
  | n+1,i+1,p=>by
    rw [aBn,ayr,axO,zero_mul,zero_add,fBy B n i (p*B)]
    by_cases h:i < n
    · have h':i+1 < n+1:=by omega
      rw [if_pos h,if_pos h',pow_succ'];ring
    · have h' : ¬(i+1 < n+1):=by omega
      rw [if_neg h,if_neg h']
private def aS8(sh n:Nat)(env:List ℚ)(c:OB)(val:ℚ):Prop :=
 ∃ f:List Int,bbb c.r f /\
  axO f (1 ::aBn ((2^sh:Nat):Int) n ((2^sh:Nat):Int))=(c.p:Int)-(c.n:Int) /\
  dotQ f (1 ::env)=val
private def a5v(sh n:Nat)(env:List ℚ)(c:OB):Prop :=
 ∃ v:ℚ,0<=v/\aS8 sh n env c v
private theorem dxU{sh n:Nat}{env:List ℚ}{a b:OB}{va vb:ℚ}
  (ha:aS8 sh n env a va)(hb:aS8 sh n env b vb):aS8 sh n env (addNC a b) (va+vb):=by
 obtain⟨fa,hra,hga,hqa⟩ := ha
 obtain⟨fb,hrb,hgb,hqb⟩ := hb
 cases a;cases b
 refine⟨amN fa fb,eql hra hrb, ?_, ?_⟩
 ·simp only[addNC,coR];rw [eqy,hga,hgb];push_cast;ring
 ·rw [bY7,hqa,hqb]
private theorem cbX{sh n:Nat}{env:List ℚ}{a b:OB}{va vb:ℚ}
  (ha:aS8 sh n env a va)(hb:aS8 sh n env b vb):aS8 sh n env (subNC a b) (va-vb):=by
 obtain⟨fa,hra,hga,hqa⟩ := ha
 obtain⟨fb,hrb,hgb,hqb⟩ := hb
 cases a;cases b
 refine⟨amN fa (apJ (-1) fb),by simpa [subNC,coR] using eql hra (cbJ (-1) hrb), ?_, ?_⟩
 ·simp only[subNC,coR];rw [eqy,cbM,hga,hgb];push_cast;ring
 ·rw [bY7,bmb,hqa,hqb];push_cast;ring
private theorem iBe{sh n:Nat}{env:List ℚ}{a:OB}{va:ℚ}
  (ha:aS8 sh n env a va):aS8 sh n env (negNC a) (-va):=by
 obtain⟨fa,hra,hga,hqa⟩ := ha
 cases a
 refine⟨apJ (-1) fa,by simpa [negNC] using cbJ (-1) hra, ?_, ?_⟩
 ·simp only[negNC];rw [cbM,hga];ring
 ·rw [bmb,hqa];push_cast;ring
private theorem fB7{sh n:Nat}{env:List ℚ}(c:Int){a:OB}{va:ℚ}
  (ha:aS8 sh n env a va):aS8 sh n env (scaleIntNC c a) ((c:ℚ)*va):=by
 obtain⟨fa,hra,hga,hqa⟩ := ha
 cases a with | mk p1 n1 r1 =>
 cases c with
 | ofNat k =>
  refine⟨apJ (k:Int) fa,by simpa [scaleIntNC,bEF] using cbJ (k:Int) hra, ?_, ?_⟩
  ·simp only[scaleIntNC,bEF,Int.ofNat_eq_natCast];rw [cbM,hga];push_cast;ring
  ·rw [bmb,hqa];rfl
 | negSucc k =>
  refine⟨apJ (Int.negSucc k) fa,by simpa [scaleIntNC,bEF,coR] using cbJ (Int.negSucc k) hra, ?_, ?_⟩
  ·simp only[scaleIntNC,bEF,coR,Int.negSucc_eq];rw [cbM,hga];push_cast;ring
  ·rw [bmb,hqa]
private theorem eme{sh n:Nat}{env:List ℚ}(w:Nat){a:OB}{va:ℚ}
  (ha:aS8 sh n env a va):aS8 sh n env (scaleNatNC w a) ((w:ℚ)*va):=by
 obtain⟨fa,hra,hga,hqa⟩ := ha
 cases a
 refine⟨apJ (w:Int) fa,by simpa [scaleNatNC,bEF] using cbJ (w:Int) hra, ?_, ?_⟩
 ·simp only[scaleNatNC,bEF];rw [cbM,hga];push_cast;ring
 ·rw [bmb,hqa];push_cast;rfl
private theorem fIo(sh n:Nat)(env:List ℚ):a5v sh n env zNC :=
 ⟨0,le_refl 0,[],cRj 0,by simp [axO,zNC],by simp [dotQ]⟩
private theorem cPl{sh n:Nat}{env:List ℚ}{a b:OB}
  (ha:a5v sh n env a)(hb:a5v sh n env b):a5v sh n env (addNC a b):=by
 obtain⟨va,hva,hra⟩ := ha;obtain⟨vb,hvb,hrb⟩ := hb
 exact⟨va+vb,add_nonneg hva hvb,dxU hra hrb⟩
private theorem cOc{sh n:Nat}{env:List ℚ}(w:Nat){a:OB}
  (ha:a5v sh n env a):a5v sh n env (scaleNatNC w a):=by
 obtain⟨va,hva,hra⟩ := ha
 exact⟨(w:ℚ)*va,mul_nonneg (Nat.cast_nonneg w) hva,eme w hra⟩
private theorem iV7(sh n i D:Nat) :
 apu sh n (.v i) D = @Bool.casesOn (fun _=>OB×Bool) (Nat.blt i n) (zNC,true)
  (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))),0,D⟩,true):=rfl
private theorem iV3(sh n:Nat)(c:Int)(D:Nat) :
 apu sh n (.k c) D = @Int.casesOn (fun _=>OB×Bool) c
  (fun m=>let v:=Nat.mul m D;(⟨v,0,v⟩,true))
  (fun m=>let v:=Nat.mul (Nat.add m 1) D;(⟨0,v,v⟩,true)):=rfl
private theorem iV1(sh n:Nat)(x y:QE)(D:Nat) :
    apu sh n (.a x y) D =
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n x D) (fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n y D) (fun cy oy =>
        (addNC cx cy,ox && oy))):=rfl
private theorem iV6(sh n:Nat)(x y:QE)(D:Nat) :
    apu sh n (.s x y) D =
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n x D) (fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n y D) (fun cy oy =>
        (subNC cx cy,ox && oy))):=rfl
private theorem iV4(sh n:Nat)(c:Int)(x:QE)(D:Nat) :
    apu sh n (.m c x) D =
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n x D) (fun cx ox =>
        (scaleIntNC c cx,ox)):=rfl
private theorem iMz(sh n:Nat)(x:QE)(c:Int)(D:Nat) :
    apu sh n (.mr x c) D =
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n x D) (fun cx ox =>
        (scaleIntNC c cx,ox)):=rfl
private theorem iV2(sh n:Nat)(x:QE)(q D:Nat) :
 apu sh n (.d x q) D =
  @Bool.casesOn (fun _=>OB×Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
   (zNC,false) (apu sh n x (Nat.div D q)):=rfl
private theorem iV5(sh n:Nat)(x:QE)(D:Nat) :
    apu sh n (.n x) D =
      @Prod.casesOn OB Bool (fun _=>OB×Bool) (apu sh n x D) (fun cx ox =>
        (negNC cx,ox)):=rfl
private theorem bFW{sh n:Nat}{env:List ℚ}(hlen:env.length=n) :
    ∀ (e:QE)(D:Nat),(apu sh n e D).2=true ->
      aS8 sh n env (apu sh n e D).1 ((D:ℚ)*apD env e):=by
  intro e
  induction e with
  | v i =>
    intro D _
    rw [iV7]
    by_cases h:i < n
    · have hb:Nat.blt i n=true:=Nat.blt_eq.mpr h
      rw [hb]
      refine⟨apJ (D:Int) (ayr (i+1)),by simpa using cbJ (D:Int) (fNI (i+1)), ?_, ?_⟩
      · rw [cbM]
        change (D:Int)*(0*1+axO (ayr i) (aBn ((2^sh:Nat):Int) n ((2^sh:Nat):Int)))=_
        rw [zero_mul,zero_add,fBy,if_pos h]
        simp only[bEF,elC,coR,Nat.cast_zero,sub_zero,Nat.mul_succ,Nat.pow_add,Nat.pow_mul]
        push_cast;ring
      · rw [bmb]
        change ((D:Int):ℚ)*(((0:Int):ℚ)*1+dotQ (ayr i) env)=(D:ℚ)*getQ env i
        simp [fAn]
    · have hb:Nat.blt i n=false:=Bool.eq_false_iff.mpr (fun ht=>h (Nat.blt_eq.mp ht))
      rw [hb]
      refine⟨[],cRj 0,by simp [axO,zNC], ?_⟩
      change 0=(D:ℚ)*getQ env i
      rw [fI8 env i (by omega),mul_zero]
  | k c =>
    intro D _
    rw [iV3]
    cases c with
    | ofNat m =>
      refine⟨[((m*D:Nat):Int)],by rw [bGa];exact⟨by rw [Int.natAbs_natCast];exact le_refl _,cRj _⟩, ?_, ?_⟩
      ·simp [axO,bEF]
      ·simp only[dotQ,apD,Int.ofNat_eq_natCast];push_cast;ring
    | negSucc m =>
      refine⟨[-(((m+1)*D:Nat):Int)],by rw [bGa];exact⟨by rw [Int.natAbs_neg,Int.natAbs_natCast];exact le_refl _,cRj _⟩, ?_, ?_⟩
      ·simp only[axO,bEF,coR];push_cast;ring
      ·simp only[dotQ,apD,Int.negSucc_eq];push_cast;ring
  | a x y ihx ihy =>
    intro D hok
    rw [iV1] at hok ⊢
    generalize hx:apu sh n x D=px at hok ⊢
    generalize hy:apu sh n y D=py at hok ⊢
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only[Bool.and_eq_true] at hok
    have hrx:=ihx D (by rw [hx];exact hok.1);rw [hx] at hrx
    have hry:=ihy D (by rw [hy];exact hok.2);rw [hy] at hry
    have h:=dxU hrx hry
    change aS8 sh n env (addNC cx cy) ((D:ℚ)*(apD env x+apD env y))
    rwa [mul_add]
  | s x y ihx ihy =>
    intro D hok
    rw [iV6] at hok ⊢
    generalize hx:apu sh n x D=px at hok ⊢
    generalize hy:apu sh n y D=py at hok ⊢
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only[Bool.and_eq_true] at hok
    have hrx:=ihx D (by rw [hx];exact hok.1);rw [hx] at hrx
    have hry:=ihy D (by rw [hy];exact hok.2);rw [hy] at hry
    have h:=cbX hrx hry
    change aS8 sh n env (subNC cx cy) ((D:ℚ)*(apD env x-apD env y))
    rwa [mul_sub]
  | m c x ihx =>
    intro D hok
    rw [iV4] at hok ⊢
    generalize hx:apu sh n x D=px at hok ⊢
    cases px with | mk cx ox =>
    have hrx:=ihx D (by rw [hx];exact hok);rw [hx] at hrx
    have h:=fB7 c hrx
    change aS8 sh n env (scaleIntNC c cx) ((D:ℚ)*((c:ℚ)*apD env x))
    rwa [show (D:ℚ)*((c:ℚ)*apD env x)=(c:ℚ)*((D:ℚ)*apD env x) by ring]
  | mr x c ihx =>
    intro D hok
    rw [iMz] at hok ⊢
    generalize hx:apu sh n x D=px at hok ⊢
    cases px with | mk cx ox =>
    have hrx:=ihx D (by rw [hx];exact hok);rw [hx] at hrx
    have h:=fB7 c hrx
    change aS8 sh n env (scaleIntNC c cx) ((D:ℚ)*(apD env x*(c:ℚ)))
    rwa [show (D:ℚ)*(apD env x*(c:ℚ))=(c:ℚ)*((D:ℚ)*apD env x) by ring]
  | d x q ihx =>
    intro D hok
    rw [iV2] at hok ⊢
    generalize hb:(Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)=b at hok ⊢
    cases b with
    | false=>exact absurd hok Bool.false_ne_true
    | true =>
      simp only[Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hb
      obtain⟨hq0,hmod⟩ := hb
      have hdiv:Nat.div D q*q=D:=by
        change (D/q)*q=D
        have hmod':D % q=0:=hmod
        rw [Nat.mul_comm, <- Nat.add_zero (q*(D/q)), <- hmod',Nat.div_add_mod]
      have hqne:(q:ℚ)≠0:=Nat.cast_ne_zero.mpr (by omega)
      have h:=ihx (Nat.div D q) hok
      change aS8 sh n env _ ((D:ℚ)*(apD env x/(q:ℚ)))
      have heq:(D:ℚ)*(apD env x/(q:ℚ))=((Nat.div D q:Nat):ℚ)*apD env x:=by
        have hDq:((Nat.div D q:Nat):ℚ)*(q:ℚ)=(D:ℚ):=by exact_mod_cast hdiv
        rw [<- hDq,mul_div_assoc',mul_assoc,mul_comm (q:ℚ), <- mul_assoc,mul_div_cancel_right₀ _ hqne]
      rwa [heq]
  | n x ihx =>
    intro D hok
    rw [iV5] at hok ⊢
    generalize hx:apu sh n x D=px at hok ⊢
    cases px with | mk cx ox =>
    have hrx:=ihx D (by rw [hx];exact hok);rw [hx] at hrx
    have h:=iBe hrx
    change aS8 sh n env (negNC cx) ((D:ℚ)*(-apD env x))
    rwa [mul_neg]
private theorem idI{sh n:Nat}{env:List ℚ}(hlen:env.length=n){c:OB}{v:ℚ}
  (hr:aS8 sh n env c v)(hv:0 < v)(hok:okNC_le0 (Nat.shiftLeft 1 sh) c=true):False:=by
 obtain⟨f,hbnd,hgeo,hq⟩ := hr
 cases c with | mk p n0 r =>
 change (Nat.ble p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh))=true at hok
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,hxL,bEF,elC] at hok
 obtain⟨⟨hle,a3M⟩,h2r⟩ := hok
 have hB:2*(r:Int) < ((2^sh:Nat):Int):=by exact_mod_cast h2r
 cases f with
 | nil=>simp only[dotQ] at hq;linarith
 | cons c0 g =>
  rw [bGa] at hbnd
  have hV:(p:Int)-(n0:Int)=c0+axO g (aBn ((2^sh:Nat):Int) n ((2^sh:Nat):Int)):=by
   rw [<- hgeo,axO,mul_one]
  have hmul:=dvV ((2^sh:Nat):Int) n g ((2^sh:Nat):Int) 1
  rw [mul_one] at hmul;rw [hmul] at hV
  have hz:=enO ((2^sh:Nat):Int) (axO g (aBn ((2^sh:Nat):Int) n 1))
   c0 r hB hbnd.1 (by rw [<- hV];omega)
  have hzero:=elm ((2^sh:Nat):Int) r hB n g hbnd.2 hz env hlen
  rw [dotQ,mul_one,hzero,add_zero] at hq
  rw [hz,mul_zero,add_zero] at hV
  have hc0:c0<=0:=by omega
  have hc0q:(c0:ℚ)<=0:=by exact_mod_cast hc0
  linarith
private theorem fBD{sh n:Nat}{env:List ℚ}(hlen:env.length=n){c:OB}{v:ℚ}
  (hr:aS8 sh n env c v)(hv:0<=v)(hok:okNC_lt0 (Nat.shiftLeft 1 sh) c=true):False:=by
 obtain⟨f,hbnd,hgeo,hq⟩ := hr
 cases c with | mk p n0 r =>
 change (Nat.blt p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh))=true at hok
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,hxL,bEF,elC] at hok
 obtain⟨⟨hlt,a3M⟩,h2r⟩ := hok
 have hB:2*(r:Int) < ((2^sh:Nat):Int):=by exact_mod_cast h2r
 cases f with
 | nil=>simp only[axO] at hgeo;omega
 | cons c0 g =>
  rw [bGa] at hbnd
  have hV:(p:Int)-(n0:Int)=c0+axO g (aBn ((2^sh:Nat):Int) n ((2^sh:Nat):Int)):=by
   rw [<- hgeo,axO,mul_one]
  have hmul:=dvV ((2^sh:Nat):Int) n g ((2^sh:Nat):Int) 1
  rw [mul_one] at hmul;rw [hmul] at hV
  have hz:=enO ((2^sh:Nat):Int) (axO g (aBn ((2^sh:Nat):Int) n 1))
   c0 r hB hbnd.1 (by rw [<- hV];omega)
  have hzero:=elm ((2^sh:Nat):Int) r hB n g hbnd.2 hz env hlen
  rw [dotQ,mul_one,hzero,add_zero] at hq
  rw [hz,mul_zero,add_zero] at hV
  have hc0:c0 < 0:=by omega
  have hc0q:(c0:ℚ) < 0:=by exact_mod_cast hc0
  linarith
private theorem fTL{α:Type}(P:α->Prop)(v:α)(hv:P v) :
    ∀ (d i:Nat),P (aMK (mkR d v) i)
  | 0,_=>hv
  | d+1,i=>by
    change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0)
      (aMK (mkR d v) (Nat.shiftRight i 1)) (aMK (mkR d v) (Nat.shiftRight i 1)))
    cases Nat.beq (Nat.land i 1) 0<;>exact fTL P v hv d _
private theorem crC{α:Type}(P:α->Prop) :
    ∀ (t:aw6 α)(j:Nat)(val:α),(∀ i,P (aMK t i))->P val -> ∀ i,P (aMK (a77 t j val) i)
  | .leaf _,_,val,_,ao9,_=>ao9
  | .node l r,j,val,ht,ao9,i=>by
    have hl : ∀ k,P (aMK l k):=fun k=>by
      have:=ht (2*k)
      have hb:Nat.beq (Nat.land (2*k) 1) 0=true:=by
        change ((2*k &&& 1) == 0)=true;rw [Nat.and_one_is_mod];simp [Nat.mul_mod_right]
      have hs:Nat.shiftRight (2*k) 1=k:=by
        change (2*k) >>> 1=k;rw [Nat.shiftRight_eq_div_pow];omega
      change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land (2*k) 1) 0)
        (aMK r (Nat.shiftRight (2*k) 1)) (aMK l (Nat.shiftRight (2*k) 1))) at this
      rw [hb,hs] at this;exact this
    have hr : ∀ k,P (aMK r k):=fun k=>by
      have:=ht (2*k+1)
      have hb:Nat.beq (Nat.land (2*k+1) 1) 0=false:=by
        change ((2*k+1 &&& 1) == 0)=false;rw [Nat.and_one_is_mod];simp [show (2*k+1) % 2=1 by omega]
      have hs:Nat.shiftRight (2*k+1) 1=k:=by
        change (2*k+1) >>> 1=k;rw [Nat.shiftRight_eq_div_pow];omega
      change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land (2*k+1) 1) 0)
        (aMK r (Nat.shiftRight (2*k+1) 1)) (aMK l (Nat.shiftRight (2*k+1) 1))) at this
      rw [hb,hs] at this;exact this
    change P (aMK (@Bool.casesOn (fun _=>aw6 α) (Nat.beq (Nat.land j 1) 0)
      (.node l (a77 r (Nat.shiftRight j 1) val))
      (.node (a77 l (Nat.shiftRight j 1) val) r)) i)
    cases Nat.beq (Nat.land j 1) 0
    · change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0) (aMK (a77 r _ val) _) (aMK l _))
      cases Nat.beq (Nat.land i 1) 0
      ·exact crC P r _ val hr ao9 _
      ·exact hl _
    · change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0) (aMK r _) (aMK (a77 l _ val) _))
      cases Nat.beq (Nat.land i 1) 0
      ·exact hr _
      ·exact crC P l _ val hl ao9 _
private theorem fH0(sh n:Nat)(x y:QE)(D:Nat)(rs:List (QR×Nat))
    (arr:aw6 OB)(idx:Nat)(ok:Bool) :
    byX sh n ((.le x y,D) ::rs) arr idx ok =
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) (fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) (fun cy oy =>
        byX sh n rs (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem fH1(sh n:Nat)(x y:QE)(D:Nat)(rs:List (QR×Nat))
    (arr:aw6 OB)(idx:Nat)(ok:Bool) :
    byX sh n ((.lt x y,D) ::rs) arr idx ok =
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) (fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) (fun cy oy =>
        byX sh n rs (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem fHZ(sh n:Nat)(x y:QE)(D:Nat)(rs:List (QR×Nat))
    (arr:aw6 OB)(idx:Nat)(ok:Bool) :
    byX sh n ((.eq x y,D) ::rs) arr idx ok =
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n x D) (fun cx ox =>
      @Prod.casesOn OB Bool (fun _=>aw6 OB×Bool) (apu sh n y D) (fun cy oy =>
        byX sh n rs (a77 (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (subNC cx cy))
          (Nat.add idx 2) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem cqU{sh n:Nat} :
  ∀ (rs:List (QR×Nat))(arr:aw6 OB)(idx:Nat),(byX sh n rs arr idx false).2=false
 | [],_,_=>rfl
 | (r,D) ::rs,arr,idx=>by
  cases r with
  | le x y =>
   rw [fH0];generalize apu sh n x D=px;generalize apu sh n y D=py
   cases px;cases py;simpa using cqU rs _ _
  | lt x y =>
   rw [fH1];generalize apu sh n x D=px;generalize apu sh n y D=py
   cases px;cases py;simpa using cqU rs _ _
  | eq x y =>
   rw [fHZ];generalize apu sh n x D=px;generalize apu sh n y D=py
   cases px;cases py;simpa using cqU rs _ _
private theorem dug{sh n:Nat}{env:List ℚ}(hlen:env.length=n) :
    ∀ (rs:List (QR×Nat))(arr:aw6 OB)(idx:Nat)(ok:Bool),
      AllQR env rs ->
      (∀ i,a5v sh n env (aMK arr i)) ->
      (byX sh n rs arr idx ok).2=true ->
      ∀ i,a5v sh n env (aMK (byX sh n rs arr idx ok).1 i)
  | [],arr,_,_,_,harr,_,i=>harr i
  | (r,D) ::rs,arr,idx,ok,⟨hr,hrs⟩,harr,hok,i=>by
    cases r with
    | le x y =>
      rw [fH0] at hok ⊢
      generalize hx:apu sh n x D=px at hok ⊢
      generalize hy:apu sh n y D=py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at hok
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        ·rw [hf,cqU] at hok;exact absurd hok Bool.false_ne_true
        ·rfl
      simp only[Bool.and_eq_true,Nat.blt_eq] at hflag
      obtain⟨⟨⟨_,hD⟩,hox⟩,hoy⟩ := hflag
      have hrx:=bFW hlen x D (by rw [hx];exact hox);rw [hx] at hrx
      have hry:=bFW hlen y D (by rw [hy];exact hoy);rw [hy] at hry
      have hnn:a5v sh n env (subNC cy cx) :=
        ⟨(D:ℚ)*apD env y-(D:ℚ)*apD env x,
          by have hle:apD env x<=apD env y:=hr
             have hDq:(0:ℚ)<=D:=Nat.cast_nonneg D
             rw [<- mul_sub];exact mul_nonneg hDq (sub_nonneg.mpr hle),
          cbX hry hrx⟩
      exact dug hlen rs (a77 arr idx (subNC cy cx)) (Nat.add idx 1) _ hrs
        (crC _ arr idx _ harr hnn) hok i
    | lt x y =>
      rw [fH1] at hok ⊢
      generalize hx:apu sh n x D=px at hok ⊢
      generalize hy:apu sh n y D=py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at hok
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        ·rw [hf,cqU] at hok;exact absurd hok Bool.false_ne_true
        ·rfl
      simp only[Bool.and_eq_true,Nat.blt_eq] at hflag
      obtain⟨⟨⟨_,hD⟩,hox⟩,hoy⟩ := hflag
      have hrx:=bFW hlen x D (by rw [hx];exact hox);rw [hx] at hrx
      have hry:=bFW hlen y D (by rw [hy];exact hoy);rw [hy] at hry
      have hnn:a5v sh n env (subNC cy cx) :=
        ⟨(D:ℚ)*apD env y-(D:ℚ)*apD env x,
          by have hlt:apD env x < apD env y:=hr
             have hDq:(0:ℚ)<=D:=Nat.cast_nonneg D
             rw [<- mul_sub];exact mul_nonneg hDq (sub_nonneg.mpr hlt.le),
          cbX hry hrx⟩
      exact dug hlen rs (a77 arr idx (subNC cy cx)) (Nat.add idx 1) _ hrs
        (crC _ arr idx _ harr hnn) hok i
    | eq x y =>
      rw [fHZ] at hok ⊢
      generalize hx:apu sh n x D=px at hok ⊢
      generalize hy:apu sh n y D=py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at hok
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        ·rw [hf,cqU] at hok;exact absurd hok Bool.false_ne_true
        ·rfl
      simp only[Bool.and_eq_true,Nat.blt_eq] at hflag
      obtain⟨⟨⟨_,hD⟩,hox⟩,hoy⟩ := hflag
      have hrx:=bFW hlen x D (by rw [hx];exact hox);rw [hx] at hrx
      have hry:=bFW hlen y D (by rw [hy];exact hoy);rw [hy] at hry
      have heq:apD env x=apD env y:=hr
      have hnn1:a5v sh n env (subNC cy cx) :=
        ⟨(D:ℚ)*apD env y-(D:ℚ)*apD env x,by rw [heq];linarith,cbX hry hrx⟩
      have hnn2:a5v sh n env (subNC cx cy) :=
        ⟨(D:ℚ)*apD env x-(D:ℚ)*apD env y,by rw [heq];linarith,cbX hrx hry⟩
      exact dug hlen rs (a77 (a77 arr idx (subNC cy cx)) (Nat.add idx 1) (subNC cx cy))
        (Nat.add idx 2) _ hrs
        (crC _ _ _ _ (crC _ arr idx _ harr hnn1) hnn2) hok i
private theorem cOf{sh n:Nat}{env:List ℚ}(arr:aw6 OB)
    (harr : ∀ i,a5v sh n env (aMK arr i)) : ∀ row:b5K,a5v sh n env (dzJ arr row)
  | .z=>fIo sh n env
  | .a i w tl=>cPl (cOc w (harr i)) (cOf arr harr tl)
  | .b i0 w0 i1 w1 i2 w2 i3 w3 tl =>
    cPl
      (cPl
        (cPl (cOc w0 (harr i0)) (cOc w1 (harr i1)))
        (cPl (cOc w2 (harr i2)) (cOc w3 (harr i3))))
      (cOf arr harr tl)
private theorem idm{sh n:Nat}{env:List ℚ}(hlen:env.length=n)
  (arr:aw6 OB)(harr : ∀ i,a5v sh n env (aMK arr i))
  (g:bBc)(hchk:eqm sh n (Nat.shiftLeft 1 sh) arr g=true):cRJ env g:=by
 cases g with
 | le x y D wGoal row =>
  change (Nat.blt 0 D && Nat.blt 0 wGoal && _)=true at hchk
  generalize hx:apu sh n x D=px at hchk
  generalize hy:apu sh n y D=py at hchk
  cases px with | mk cx ox =>
  cases py with | mk cy oy =>
  simp only[Bool.and_eq_true,Nat.blt_eq] at hchk
  obtain⟨⟨hD,hw⟩,⟨hox,hoy⟩,hok⟩ := hchk
  have hrx:=bFW hlen x D (by rw [hx];exact hox);rw [hx] at hrx
  have hry:=bFW hlen y D (by rw [hy];exact hoy);rw [hy] at hry
  obtain⟨vr,hvr_nn,hrr⟩ := cOf arr harr row
  by_contra hnot
  have hlt:apD env y < apD env x:=lt_of_not_ge hnot
  have hpos:0 < (wGoal:ℚ)*((D:ℚ)*apD env x-(D:ℚ)*apD env y)+vr:=by
   have hDq:(0:ℚ) < D:=Nat.cast_pos.mpr hD
   have hwq:(0:ℚ) < wGoal:=Nat.cast_pos.mpr hw
   have h1:0 < (D:ℚ)*apD env x-(D:ℚ)*apD env y:=by
    rw [<- mul_sub];exact mul_pos hDq (sub_pos.mpr hlt)
   have h2:0 < (wGoal:ℚ)*((D:ℚ)*apD env x-(D:ℚ)*apD env y):=mul_pos hwq h1
   linarith
  exact idI hlen (dxU (eme wGoal (cbX hrx hry)) hrr) hpos hok
 | lt x y D wGoal row =>
  change (Nat.blt 0 D && Nat.blt 0 wGoal && _)=true at hchk
  generalize hx:apu sh n x D=px at hchk
  generalize hy:apu sh n y D=py at hchk
  cases px with | mk cx ox =>
  cases py with | mk cy oy =>
  simp only[Bool.and_eq_true,Nat.blt_eq] at hchk
  obtain⟨⟨hD,hw⟩,⟨hox,hoy⟩,hok⟩ := hchk
  have hrx:=bFW hlen x D (by rw [hx];exact hox);rw [hx] at hrx
  have hry:=bFW hlen y D (by rw [hy];exact hoy);rw [hy] at hry
  obtain⟨vr,hvr_nn,hrr⟩ := cOf arr harr row
  by_contra hnot
  have hle:apD env y<=apD env x:=le_of_not_gt hnot
  have hnn:0<=(wGoal:ℚ)*((D:ℚ)*apD env x-(D:ℚ)*apD env y)+vr:=by
   have hDq:(0:ℚ)<=D:=Nat.cast_nonneg D
   have hwq:(0:ℚ)<=wGoal:=Nat.cast_nonneg wGoal
   have h1:0<=(D:ℚ)*apD env x-(D:ℚ)*apD env y:=by
    rw [<- mul_sub];exact mul_nonneg hDq (sub_nonneg.mpr hle)
   have h2:0<=(wGoal:ℚ)*((D:ℚ)*apD env x-(D:ℚ)*apD env y):=mul_nonneg hwq h1
   linarith
  exact fBD hlen (dxU (eme wGoal (cbX hrx hry)) hrr) hnn hok
 | fls row =>
  obtain⟨vr,hvr_nn,hrr⟩ := cOf arr harr row
  exact fBD hlen hrr hvr_nn hchk
end Sound
theorem iAK(env:List ℚ)(sh n:Nat)(base:List (QR×Nat))(goals:List bBc)
  (hlen:env.length=n)(hb:AllQR env base)(hc:eo1 sh n base goals=true) :
  AllGoals env goals:=by
 unfold eo1 at hc
 dsimp only at hc
 generalize hp:byX sh n base (mkR 7 zNC) 0 true=p at hc
 cases p with | mk arr ok =>
 simp only[Bool.and_eq_true] at hc
 obtain⟨hok,hgs⟩ := hc
 have harr : ∀ i,a5v sh n env (aMK arr i):=by
  have h1:=dug hlen base (mkR 7 zNC) 0 true hb
   (fTL (a5v sh n env) zNC (fIo sh n env) 7) (by rw [hp];exact hok)
  rw [hp] at h1;exact h1
 clear hp hok hb
 induction goals with
 | nil=>exact trivial
 | cons g gs ih =>
  change (eqm sh n (Nat.shiftLeft 1 sh) arr g && _)=true at hgs
  rw [Bool.and_eq_true] at hgs
  exact⟨idm hlen arr harr g hgs.1,ih hgs.2⟩
structure aZ0 where
 base:List (QR×Nat)
 goal:bBc
noncomputable def eqo (sh n:Nat)(it:aZ0):Bool :=
 @aZ0.casesOn (fun _=>Bool) it fun base g=>eo1 sh n base [g]
noncomputable def bF0 (sh n:Nat)(cs:List aZ0):Bool :=
 @List.rec aZ0 (fun _=>Bool) true (fun it _ ih=>eqo sh n it && ih) cs
private def iMs:aZ0:=⟨[], .le (.k 0) (.k 0) 1 1 .z⟩
@[reducible] noncomputable def getItem (cs:List aZ0)(i:Nat):aZ0 :=
 @List.rec aZ0 (fun _=>Nat->aZ0) (fun _=>iMs)
  (fun it _ ih i => @Nat.casesOn (fun _=>aZ0) i it (fun j=>ih j)) cs i
private theorem fAu(sh n:Nat) :
  ∀ (cs:List aZ0)(i:Nat),bF0 sh n cs=true ->
   i < cs.length->eqo sh n (getItem cs i)=true
 | [],_,_,hi=>absurd hi (Nat.not_lt_zero _)
 | it ::Tj,i,h,hi=>by
  have h':(eqo sh n it && bF0 sh n Tj)=true:=h
  rw [Bool.and_eq_true] at h'
  cases i with
  | zero=>exact h'.1
  | succ j=>exact fAu sh n Tj j h'.2 (Nat.lt_of_succ_lt_succ hi)
theorem fOw(env:List ℚ)(sh n:Nat)(cs:List aZ0)
  (h:bF0 sh n cs=true)(i:Nat)(hi:i < cs.length)
  (hlen:env.length=n)(hb:AllQR env (getItem cs i).base) :
  cRJ env (getItem cs i).goal:=by
 have hc:=fAu sh n cs i h hi
 revert hb hc
 cases getItem cs i with
 | mk base g =>
  intro hb hc
  exact(iAK env sh n base [g] hlen hb hc).1
end ProximityPrize.SubmissionBinaryLower.abj

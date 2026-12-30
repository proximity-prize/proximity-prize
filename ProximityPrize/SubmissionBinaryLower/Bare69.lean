import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table
structure Baz (x:ℕ->ℚ) (z:ℚ):Prop where
 row:DD2 x
 hz:z<=x 8
 Ac6:1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6
 Rl:1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6
 op1:uhL x z<293707
 op2:A0G x z<301874
 op3:A0H x z<299336
structure Ayu (x:ℕ->ℚ) (z:ℚ):Prop where
 low:x 4+x 5<=20272
 high:x 6<=23200
 den:194350<=z
 Ay6:x 4+x 5+x 6<=24100
 size:4*x 1+5*(x 4+x 5)<=1048577+z
 O1:x 1+(x 4+x 5)<=110229+z
 width:2*x 1+4*(x 4+x 5)<3*z+37100
 range:x 1+3*(x 4+x 5)<=348500
 Bjy:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5<=174500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 GWJ:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4194303+8*x 6 \/
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)<=3145727+6*x 6
structure BfK (x:ℕ->ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Baz x z
 tail:A1i.tail51 x z ee
 AAS:GSq x ix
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
 Cxj:du+9*dt<=back
theorem AZj.uBPO {x:ℕ->ℚ} {z:ℚ} (h:AZj x z) (oK:0<=x 6):Ayu x z:=
 ⟨h.low,h.high,h.den,h.Ay6,h.size,h.O1,h.width,h.range,h.Bjy,
  h.volume.trans (by norm_num),h.variation,h.GWJ⟩
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.QCert
inductive BXV (α:Type) where
  | leaf (v:α)
  | node (l r:BXV α)
structure AKO where
  p:Nat
  n:Nat
  r:Nat
inductive QE where
  | v (i:Nat)
  | k (c:Int)
  | a (x y:QE)
  | s (x y:QE)
  | m (c:Int) (x:QE)
  | mr (x:QE) (c:Int)
  | d (x:QE) (q:Nat)
  | n (x:QE)
inductive QR where
  | le (x y:QE)
  | lt (x y:QE)
  | eq (x y:QE)
inductive EvB where
  | z
  | a (i w:Nat) (tl:EvB)
  | b (i0 w0 i1 w1 i2 w2 i3 w3:Nat) (tl:EvB)
inductive D2b where
  | le (x y:QE) (D K6:Nat) (row:EvB)
  | lt (x y:QE) (D K6:Nat) (row:EvB)
  | fls (row:EvB)
noncomputable def getQ (l:List ℚ):Nat ->ℚ:=
  @List.rec ℚ (fun _=>Nat ->ℚ) (fun _=>0)
    (fun x _ ih i=>@Nat.casesOn (fun _=>ℚ) i x (fun j=>ih j)) l
noncomputable def BBL (env:List ℚ) (e:QE):ℚ:=
  @QE.rec (fun _=>ℚ)
    (fun i=>getQ env i)
    (fun c=>(c:ℚ))
    (fun _ _ x y=>x+y)
    (fun _ _ x y=>x -y)
    (fun c _ x=>(c:ℚ)*x)
    (fun _ c x=>x*(c:ℚ))
    (fun _ q x=>x/(q:ℚ))
    (fun _ x=> -x) e
noncomputable def O3M (env:List ℚ) (r:QR):Prop:=
  @QR.casesOn (fun _=>Prop) r
    (fun x y=>BBL env x<=BBL env y)
    (fun x y=>BBL env x<BBL env y)
    (fun x y=>BBL env x=BBL env y)
@[reducible] noncomputable def Inn (env:List ℚ) (rs:List (QR × Nat)):Prop:=
  @List.rec (QR × Nat) (fun _=>Prop) True (fun p _ ih=>O3M env p.1/\ ih) rs
noncomputable def Ieu (env:List ℚ) (g:D2b):Prop:=
  @D2b.casesOn (fun _=>Prop) g
    (fun x y _ _ _=>BBL env x<=BBL env y)
    (fun x y _ _ _=>BBL env x<BBL env y)
    (fun _=>False)
@[reducible] noncomputable def Okp (env:List ℚ) (gs:List D2b):Prop:=
  @List.rec D2b (fun _=>Prop) True (fun g _ ih=>Ieu env g/\ ih) gs
def zNC:AKO:=⟨0,0,0⟩
@[inline] def Dbe (a b:AKO):AKO:=
  @AKO.casesOn (fun _=>AKO) a fun p1 n1 r1=>
  @AKO.casesOn (fun _=>AKO) b fun p2 n2 r2=>
    ⟨Nat.add p1 p2,Nat.add n1 n2,Nat.add r1 r2⟩
@[inline] def CHb (a b:AKO):AKO:=
  @AKO.casesOn (fun _=>AKO) a fun p1 n1 r1=>
  @AKO.casesOn (fun _=>AKO) b fun p2 n2 r2=>
    ⟨Nat.add p1 n2,Nat.add n1 p2,Nat.add r1 r2⟩
@[inline] def FsG (a:AKO):AKO:=
  @AKO.casesOn (fun _=>AKO) a fun p1 n1 r1=>⟨n1,p1,r1⟩
@[inline] def Dzd (c:Int) (a:AKO):AKO:=
  @AKO.casesOn (fun _=>AKO) a fun p1 n1 r1=>
  @Int.casesOn (fun _=>AKO) c
    (fun m=>⟨Nat.mul m p1,Nat.mul m n1,Nat.mul m r1⟩)
    (fun m=>let k:=Nat.add m 1;⟨Nat.mul k n1,Nat.mul k p1,Nat.mul k r1⟩)
@[inline] def Dze (w:Nat) (a:AKO):AKO:=
  @AKO.casesOn (fun _=>AKO) a fun p1 n1 r1=>
    ⟨Nat.mul w p1,Nat.mul w n1,Nat.mul w r1⟩
noncomputable def BA1 (sh n:Nat) (e:QE):Nat ->AKO × Bool:=
  @QE.rec (fun _=>Nat ->AKO × Bool)
    (fun i D=>@Bool.casesOn (fun _=>AKO × Bool) (Nat.blt i n) (zNC,true)
      (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))),0,D⟩,true))
    (fun c D=>
      @Int.casesOn (fun _=>AKO × Bool) c
        (fun m=>let v:=Nat.mul m D;(⟨v,0,v⟩,true))
        (fun m=>let v:=Nat.mul (Nat.add m 1) D;(⟨0,v,v⟩,true)))
    (fun _ _ ihx ihy D=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihx D) fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihy D) fun cy oy=>
        (Dbe cx cy,ox && oy))
    (fun _ _ ihx ihy D=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihx D) fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihy D) fun cy oy=>
        (CHb cx cy,ox && oy))
    (fun c _ ihx D=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihx D) fun cx ox=>
        (Dzd c cx,ox))
    (fun _ c ihx D=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihx D) fun cx ox=>
        (Dzd c cx,ox))
    (fun _ q ihx D=>
      @Bool.casesOn (fun _=>AKO × Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
        (zNC,false)
        (ihx (Nat.div D q)))
    (fun _ ihx D=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (ihx D) fun cx ox=>
        (FsG cx,ox))
    e
noncomputable def CBF {α:Type} (t:BXV α) (i:Nat):α:=
  @BXV.rec α (fun _=>Nat ->α)
    (fun v _=>v)
    (fun _ _ ihl ihr idx=>
      @Bool.casesOn (fun _=>α) (Nat.beq (Nat.land idx 1) 0)
        (ihr (Nat.shiftRight idx 1))
        (ihl (Nat.shiftRight idx 1))) t i
noncomputable def C2c {α:Type} (t:BXV α) (i:Nat) (val:α):BXV α:=
  @BXV.rec α (fun _=>Nat ->BXV α)
    (fun _ _=> .leaf val)
    (fun l r ihl ihr idx=>
      @Bool.casesOn (fun _=>BXV α) (Nat.beq (Nat.land idx 1) 0)
        (.node l (ihr (Nat.shiftRight idx 1)))
        (.node (ihl (Nat.shiftRight idx 1)) r)) t i
noncomputable def mkR {α:Type} (d:Nat) (v:α):BXV α:=
  @Nat.rec (fun _=>BXV α) (.leaf v) (fun _ ih=> .node ih ih) d
noncomputable def Dzj (sh n:Nat) (rs:List (QR × Nat)):
    BXV AKO ->Nat ->Bool ->BXV AKO × Bool:=
  @List.rec (QR × Nat) (fun _=>BXV AKO ->Nat ->Bool ->BXV AKO × Bool)
    (fun arr _ ok=>(arr,ok))
    (fun p _ ih arr idx ok=>
      @Prod.casesOn QR Nat (fun _=>BXV AKO × Bool) p fun r D=>
      let MT:=Nat.blt 0 D
      @QR.casesOn (fun _=>BXV AKO × Bool) r
        (fun x y=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) fun cx ox=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) fun cy oy=>
            ih (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (ok && MT && ox && oy))
        (fun x y=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) fun cx ox=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) fun cy oy=>
            ih (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (ok && MT && ox && oy))
        (fun x y=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) fun cx ox=>
          @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) fun cy oy=>
            let P9:=C2c arr idx (CHb cy cx)
            let PL:=C2c P9 (Nat.add idx 1) (CHb cx cy)
            ih PL (Nat.add idx 2) (ok && MT && ox && oy)))
    rs
noncomputable def HUX (arr:BXV AKO) (row:EvB):AKO:=
  @EvB.rec (fun _=>AKO)
    zNC
    (fun i w _ ih=>Dbe (Dze w (CBF arr i)) ih)
    (fun i0 w0 i1 w1 i2 w2 i3 w3 _ ih=>
      Dbe (Dbe (Dbe (Dze w0 (CBF arr i0)) (Dze w1 (CBF arr i1)))
                   (Dbe (Dze w2 (CBF arr i2)) (Dze w3 (CBF arr i3)))) ih)
    row
@[inline] def LKR (B:Nat) (c:AKO):Bool:=
  @AKO.casesOn (fun _=>Bool) c fun p n r=>
    Nat.ble p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B
@[inline] def IfI (B:Nat) (c:AKO):Bool:=
  @AKO.casesOn (fun _=>Bool) c fun p n r=>
    Nat.blt p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B
noncomputable def Icy (sh n B:Nat) (arr:BXV AKO) (g:D2b):Bool:=
  @D2b.casesOn (fun _=>Bool) g
    (fun x y D K6 row=>
      Nat.blt 0 D && Nat.blt 0 K6 &&
      @Prod.casesOn AKO Bool (fun _=>Bool) (BA1 sh n x D) fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>Bool) (BA1 sh n y D) fun cy oy=>
        ox && oy && LKR B (Dbe (Dze K6 (CHb cx cy)) (HUX arr row)))
    (fun x y D K6 row=>
      Nat.blt 0 D && Nat.blt 0 K6 &&
      @Prod.casesOn AKO Bool (fun _=>Bool) (BA1 sh n x D) fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>Bool) (BA1 sh n y D) fun cy oy=>
        ox && oy && IfI B (Dbe (Dze K6 (CHb cx cy)) (HUX arr row)))
    (fun row=>IfI B (HUX arr row))
noncomputable def Ibn (sh n:Nat) (base:List (QR × Nat)) (goals:List D2b):Bool:=
  let B:=Nat.shiftLeft 1 sh
  @Prod.casesOn (BXV AKO) Bool (fun _=>Bool) (Dzj sh n base (mkR 7 zNC) 0 true)
    fun arr ok=>
      ok && @List.rec D2b (fun _=>Bool) true (fun g _ ih=>Icy sh n B arr g && ih) goals
section Sound
private theorem LL (a b:Nat):Nat.add a b=a+b:=rfl
private theorem Kj (a b:Nat):Nat.mul a b=a*b:=rfl
private theorem N8 (a b:Nat):Nat.sub a b=a -b:=rfl
private theorem M8 (k:Nat):Nat.shiftLeft 1 k=2 ^ k:=by
  change 1<<<k=2 ^ k;rw [Nat.shiftLeft_eq,one_mul]
private def K2:List Int ->List Int ->Int
  | x::xs,e::es=>x*e+K2 xs es
  | _,_=>0
private def BHV:List Int ->List ℚ ->ℚ
  | x::xs,e::es=>(x:ℚ)*e+BHV xs es
  | _,_=>0
private def BC0:List Int ->List Int ->List Int
  | [],ys=>ys
  | x::xs,[]=>x::xs
  | x::xs,y::ys=>(x+y)::BC0 xs ys
private def BBt (c:Int):List Int ->List Int
  | []=>[]
  | x::xs=>c*x::BBt c xs
private def BbI:Nat ->List Int
  | 0=>[1]
  | k+1=>0::BbI k
private def BiT (B:Int):Nat ->Int ->List Int
  | 0,_=>[]
  | k+1,p=>p::BiT B k (p*B)
private def K9 (M:Nat) (xs:List Int):Prop:=∀ x∈xs,x.natAbs<=M
private theorem MP:∀ (xs ys env:List Int),K2 (BC0 xs ys) env=K2 xs env+K2 ys env
  | [],ys,env=>by simp [BC0,K2]
  | x::xs,[],env=>by cases env<;>simp [BC0,K2]
  | x::xs,y::ys,[]=>by simp [BC0,K2]
  | x::xs,y::ys,e::es=>by simp only [BC0,K2,MP xs ys es];ring
private theorem LC (c:Int):∀ (xs env:List Int),K2 (BBt c xs) env=c*K2 xs env
  | [],env=>by simp [BBt,K2]
  | x::xs,[]=>by simp [BBt,K2]
  | x::xs,e::es=>by simp only [BBt,K2,LC c xs es];ring
private theorem Epz:∀ (xs ys:List Int) (env:List ℚ),BHV (BC0 xs ys) env=BHV xs env+BHV ys env
  | [],ys,env=>by simp [BC0,BHV]
  | x::xs,[],env=>by cases env<;>simp [BC0,BHV]
  | x::xs,y::ys,[]=>by simp [BC0,BHV]
  | x::xs,y::ys,e::es=>by simp only [BC0,BHV,Epz xs ys es];push_cast;ring
private theorem DZI (c:Int):∀ (xs:List Int) (env:List ℚ),BHV (BBt c xs) env=(c:ℚ)*BHV xs env
  | [],env=>by simp [BBt,BHV]
  | x::xs,[]=>by simp [BBt,BHV]
  | x::xs,e::es=>by simp only [BBt,BHV,DZI c xs es];push_cast;ring
private theorem Mc:∀ (i:Nat) (env:List ℚ),BHV (BbI i) env=getQ env i
  | 0,[]=>rfl
  | 0,e::es=>by simp [BbI,BHV,getQ]
  | k+1,[]=>by simp [BbI,BHV,getQ]
  | k+1,e::es=>by
    change ((0:Int):ℚ)*e+BHV (BbI k) es=getQ es k
    simp [Mc k es]
private theorem N4:∀ (env:List ℚ) (i:Nat),env.length<=i ->getQ env i=0
  | [],_,_=>rfl
  | _::es,0,h=>by simp at h
  | _::es,i+1,h=>by
    change getQ es i=0
    exact N4 es i (by simp at h;omega)
private theorem Lq (M:Nat):K9 M []:=by simp [K9]
private theorem L6 {M:Nat} {x:Int} {xs:List Int}:
    K9 M (x::xs)↔x.natAbs<=M/\ K9 M xs:=by simp [K9]
private theorem N6 {M N:Nat} {xs:List Int} (h:M<=N) (hx:K9 M xs):K9 N xs:=
  fun x hx'=>le_trans (hx x hx') h
private theorem MN {M N:Nat}:∀ {xs ys:List Int},K9 M xs ->K9 N ys ->K9 (M+N) (BC0 xs ys)
  | [],ys,_,hy=>N6 (by omega) hy
  | x::xs,[],hx,_=>N6 (by omega) hx
  | x::xs,y::ys,hx,hy=>by
    rw [L6] at hx hy
    rw [BC0,L6]
    exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),MN hx.2 hy.2⟩
private theorem L9 {M:Nat} (c:Int):∀ {xs:List Int},K9 M xs ->K9 (c.natAbs*M) (BBt c xs)
  | [],_=>Lq _
  | x::xs,hx=>by
    rw [L6] at hx
    rw [BBt,L6,Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul_left _ hx.1,L9 c hx.2⟩
private theorem N5:∀ i:Nat,K9 1 (BbI i)
  | 0=>by simp [K9,BbI]
  | k+1=>by rw [BbI,L6];exact ⟨by simp,N5 k⟩
private theorem Lw (B:Int):∀ (k:Nat) (g:List Int) (p q:Int),
    K2 g (BiT B k (p*q))=p*K2 g (BiT B k q)
  | 0,g,p,q=>by cases g<;>simp [BiT,K2]
  | k+1,[],p,q=>by simp [BiT,K2]
  | k+1,x::g,p,q=>by
    rw [BiT,BiT,K2,K2,mul_assoc,Lw B k g p (q*B)];ring
private theorem MM (B h a:Int) (M:Nat) (hB:2*(M:Int)<B) (ha:a.natAbs<=M)
    (hs:(a+B*h).natAbs<=M):h=0:=by
  rcases lt_trichotomy h 0 with hl | he | hg
  . have:B*h<= -B:=by nlinarith
    omega
  . exact he
  . have:B<=B*h:=by nlinarith
    omega
private theorem M5 (B:Int) (M:Nat) (hB:2*(M:Int)<B):
    ∀ (k:Nat) (g:List Int),K9 M g ->K2 g (BiT B k 1)=0 ->
      ∀ e:List ℚ,e.length=k ->BHV g e=0
  | 0,g,_,_,e,he=>by rw [List.length_eq_zero_iff] at he;subst he;cases g<;>rfl
  | k+1,[],_,_,e,_=>by cases e<;>rfl
  | k+1,a::g,hb,h0,e,he=>by
    rw [L6] at hb
    rw [BiT,K2,mul_one,show (1:Int)*B=B*1 by ring,Lw] at h0
    have hz:=MM B (K2 g (BiT B k 1)) a M hB hb.1 (by rw [h0];simp)
    rw [hz] at h0
    have ha:a=0:=by simpa using h0
    cases e with
    | nil=>simp at he
    | cons x e=>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at he
      rw [BHV,ha,M5 B M hB k g hb.2 hz e he];simp
private theorem Mo (B:Int):
    ∀ (n i:Nat) (p:Int),K2 (BbI i) (BiT B n p)=if i<n then p*B ^ i else 0
  | 0,i,p=>by cases i<;>simp [BiT,BbI,K2]
  | n+1,0,p=>by simp [BiT,BbI,K2]
  | n+1,i+1,p=>by
    rw [BiT,BbI,K2,zero_mul,zero_add,Mo B n i (p*B)]
    by_cases h:i<n
    . have h':i+1<n+1:=by omega
      rw [if_pos h,if_pos h',pow_succ'];ring
    . have h':¬(i+1<n+1):=by omega
      rw [if_neg h,if_neg h']
private def K4 (sh n:Nat) (env:List ℚ) (c:AKO) (val:ℚ):Prop:=
  ∃ f:List Int,K9 c.r f/\
    K2 f (1::BiT ((2 ^ sh:Nat):Int) n ((2 ^ sh:Nat):Int))=(c.p:Int) -(c.n:Int)/\
    BHV f (1::env)=val
private def K8 (sh n:Nat) (env:List ℚ) (c:AKO):Prop:=
  ∃ v:ℚ,0<=v/\ K4 sh n env c v
private theorem Lx {sh n:Nat} {env:List ℚ} {a b:AKO} {va vb:ℚ}
    (ha:K4 sh n env a va) (hb:K4 sh n env b vb):K4 sh n env (Dbe a b) (va+vb):=by
  obtain ⟨fa,hra,hga,hqa⟩:=ha
  obtain ⟨fb,hrb,hgb,hqb⟩:=hb
  cases a;cases b
  refine ⟨BC0 fa fb,MN hra hrb,?_,?_⟩
  . simp only [Dbe,LL];rw [MP,hga,hgb];push_cast;ring
  . rw [Epz,hqa,hqb]
private theorem LI {sh n:Nat} {env:List ℚ} {a b:AKO} {va vb:ℚ}
    (ha:K4 sh n env a va) (hb:K4 sh n env b vb):K4 sh n env (CHb a b) (va -vb):=by
  obtain ⟨fa,hra,hga,hqa⟩:=ha
  obtain ⟨fb,hrb,hgb,hqb⟩:=hb
  cases a;cases b
  refine ⟨BC0 fa (BBt (-1) fb),by simpa [CHb,LL] using MN hra (L9 (-1) hrb),?_,?_⟩
  . simp only [CHb,LL];rw [MP,LC,hga,hgb];push_cast;ring
  . rw [Epz,DZI,hqa,hqb];push_cast;ring
private theorem Nn {sh n:Nat} {env:List ℚ} {a:AKO} {va:ℚ}
    (ha:K4 sh n env a va):K4 sh n env (FsG a) (-va):=by
  obtain ⟨fa,hra,hga,hqa⟩:=ha
  cases a
  refine ⟨BBt (-1) fa,by simpa [FsG] using L9 (-1) hra,?_,?_⟩
  . simp only [FsG];rw [LC,hga];ring
  . rw [DZI,hqa];push_cast;ring
private theorem Mr {sh n:Nat} {env:List ℚ} (c:Int) {a:AKO} {va:ℚ}
    (ha:K4 sh n env a va):K4 sh n env (Dzd c a) ((c:ℚ)*va):=by
  obtain ⟨fa,hra,hga,hqa⟩:=ha
  cases a with | mk p1 n1 r1=>
  cases c with
  | ofNat k=>
    refine ⟨BBt (k:Int) fa,by simpa [Dzd,Kj] using L9 (k:Int) hra,?_,?_⟩
    . simp only [Dzd,Kj,Int.ofNat_eq_natCast];rw [LC,hga];push_cast;ring
    . rw [DZI,hqa];rfl
  | negSucc k=>
    refine ⟨BBt (Int.negSucc k) fa,by simpa [Dzd,Kj,LL] using L9 (Int.negSucc k) hra,?_,?_⟩
    . simp only [Dzd,Kj,LL,Int.negSucc_eq];rw [LC,hga];push_cast;ring
    . rw [DZI,hqa]
private theorem M9 {sh n:Nat} {env:List ℚ} (w:Nat) {a:AKO} {va:ℚ}
    (ha:K4 sh n env a va):K4 sh n env (Dze w a) ((w:ℚ)*va):=by
  obtain ⟨fa,hra,hga,hqa⟩:=ha
  cases a
  refine ⟨BBt (w:Int) fa,by simpa [Dze,Kj] using L9 (w:Int) hra,?_,?_⟩
  . simp only [Dze,Kj];rw [LC,hga];push_cast;ring
  . rw [DZI,hqa];push_cast;rfl
private theorem N2 (sh n:Nat) (env:List ℚ):K8 sh n env zNC:=
  ⟨0,le_refl 0,[],Lq 0,by simp [K2,zNC],by simp [BHV]⟩
private theorem Lo {sh n:Nat} {env:List ℚ} {a b:AKO}
    (ha:K8 sh n env a) (hb:K8 sh n env b):K8 sh n env (Dbe a b):=by
  obtain ⟨va,hva,hra⟩:=ha;obtain ⟨vb,hvb,hrb⟩:=hb
  exact ⟨va+vb,add_nonneg hva hvb,Lx hra hrb⟩
private theorem Lg {sh n:Nat} {env:List ℚ} (w:Nat) {a:AKO}
    (ha:K8 sh n env a):K8 sh n env (Dze w a):=by
  obtain ⟨va,hva,hra⟩:=ha
  exact ⟨(w:ℚ)*va,mul_nonneg (Nat.cast_nonneg w) hva,M9 w hra⟩
private theorem P7 (sh n i D:Nat):
    BA1 sh n (.v i) D=@Bool.casesOn (fun _=>AKO × Bool) (Nat.blt i n) (zNC,true)
      (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))),0,D⟩,true):=rfl
private theorem O2 (sh n:Nat) (c:Int) (D:Nat):
    BA1 sh n (.k c) D=@Int.casesOn (fun _=>AKO × Bool) c
      (fun m=>let v:=Nat.mul m D;(⟨v,0,v⟩,true))
      (fun m=>let v:=Nat.mul (Nat.add m 1) D;(⟨0,v,v⟩,true)):=rfl
private theorem Nz (sh n:Nat) (x y:QE) (D:Nat):
    BA1 sh n (.a x y) D=
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n x D) (fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n y D) (fun cy oy=>
        (Dbe cx cy,ox && oy))):=rfl
private theorem P6 (sh n:Nat) (x y:QE) (D:Nat):
    BA1 sh n (.s x y) D=
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n x D) (fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n y D) (fun cy oy=>
        (CHb cx cy,ox && oy))):=rfl
private theorem On (sh n:Nat) (c:Int) (x:QE) (D:Nat):
    BA1 sh n (.m c x) D=
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n x D) (fun cx ox=>
        (Dzd c cx,ox)):=rfl
private theorem Nt (sh n:Nat) (x:QE) (c:Int) (D:Nat):
    BA1 sh n (.mr x c) D=
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n x D) (fun cx ox=>
        (Dzd c cx,ox)):=rfl
private theorem O0 (sh n:Nat) (x:QE) (q D:Nat):
    BA1 sh n (.d x q) D=
      @Bool.casesOn (fun _=>AKO × Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
        (zNC,false) (BA1 sh n x (Nat.div D q)):=rfl
private theorem P5 (sh n:Nat) (x:QE) (D:Nat):
    BA1 sh n (.n x) D=
      @Prod.casesOn AKO Bool (fun _=>AKO × Bool) (BA1 sh n x D) (fun cx ox=>
        (FsG cx,ox)):=rfl
private theorem L5 {sh n:Nat} {env:List ℚ} (hlen:env.length=n):
    ∀ (e:QE) (D:Nat),(BA1 sh n e D).2=true ->
      K4 sh n env (BA1 sh n e D).1 ((D:ℚ)*BBL env e):=by
  intro e
  induction e with
  | v i=>
    intro D _
    rw [P7]
    by_cases h:i<n
    . have hb:Nat.blt i n=true:=Nat.blt_eq.mpr h
      rw [hb]
      refine ⟨BBt (D:Int) (BbI (i+1)),by simpa using L9 (D:Int) (N5 (i+1)),?_,?_⟩
      . rw [LC]
        change (D:Int)*(0*1+K2 (BbI i) (BiT ((2 ^ sh:Nat):Int) n ((2 ^ sh:Nat):Int)))=_
        rw [zero_mul,zero_add,Mo,if_pos h]
        simp only [Kj,M8,LL,Nat.cast_zero,sub_zero,Nat.mul_succ,Nat.pow_add,Nat.pow_mul]
        push_cast;ring
      . rw [DZI]
        change ((D:Int):ℚ)*(((0:Int):ℚ)*1+BHV (BbI i) env)=(D:ℚ)*getQ env i
        simp [Mc]
    . have hb:Nat.blt i n=false:=Bool.eq_false_iff.mpr (fun ht=>h (Nat.blt_eq.mp ht))
      rw [hb]
      refine ⟨[],Lq 0,by simp [K2,zNC],?_⟩
      change 0=(D:ℚ)*getQ env i
      rw [N4 env i (by omega),mul_zero]
  | k c=>
    intro D _
    rw [O2]
    cases c with
    | ofNat m=>
      refine ⟨[((m*D:Nat):Int)],by rw [L6];exact ⟨by rw [Int.natAbs_natCast];exact le_refl _,Lq _⟩,?_,?_⟩
      . simp [K2,Kj]
      . simp only [BHV,BBL,Int.ofNat_eq_natCast];push_cast;ring
    | negSucc m=>
      refine ⟨[-(((m+1)*D:Nat):Int)],by rw [L6];exact ⟨by rw [Int.natAbs_neg,Int.natAbs_natCast];exact le_refl _,Lq _⟩,?_,?_⟩
      . simp only [K2,Kj,LL];push_cast;ring
      . simp only [BHV,BBL,Int.negSucc_eq];push_cast;ring
  | a x y ihx ihy=>
    intro D RI
    rw [Nz] at RI ⊢
    generalize hx:BA1 sh n x D=px at RI ⊢
    generalize hy:BA1 sh n y D=py at RI ⊢
    cases px with | mk cx ox=>
    cases py with | mk cy oy=>
    simp only [Bool.and_eq_true] at RI
    have K3:=ihx D (by rw [hx];exact RI.1);rw [hx] at K3
    have K5:=ihy D (by rw [hy];exact RI.2);rw [hy] at K5
    have h:=Lx K3 K5
    change K4 sh n env (Dbe cx cy) ((D:ℚ)*(BBL env x+BBL env y))
    rwa [mul_add]
  | s x y ihx ihy=>
    intro D RI
    rw [P6] at RI ⊢
    generalize hx:BA1 sh n x D=px at RI ⊢
    generalize hy:BA1 sh n y D=py at RI ⊢
    cases px with | mk cx ox=>
    cases py with | mk cy oy=>
    simp only [Bool.and_eq_true] at RI
    have K3:=ihx D (by rw [hx];exact RI.1);rw [hx] at K3
    have K5:=ihy D (by rw [hy];exact RI.2);rw [hy] at K5
    have h:=LI K3 K5
    change K4 sh n env (CHb cx cy) ((D:ℚ)*(BBL env x -BBL env y))
    rwa [mul_sub]
  | m c x ihx=>
    intro D RI
    rw [On] at RI ⊢
    generalize hx:BA1 sh n x D=px at RI ⊢
    cases px with | mk cx ox=>
    have K3:=ihx D (by rw [hx];exact RI);rw [hx] at K3
    have h:=Mr c K3
    change K4 sh n env (Dzd c cx) ((D:ℚ)*((c:ℚ)*BBL env x))
    rwa [show (D:ℚ)*((c:ℚ)*BBL env x)=(c:ℚ)*((D:ℚ)*BBL env x) by ring]
  | mr x c ihx=>
    intro D RI
    rw [Nt] at RI ⊢
    generalize hx:BA1 sh n x D=px at RI ⊢
    cases px with | mk cx ox=>
    have K3:=ihx D (by rw [hx];exact RI);rw [hx] at K3
    have h:=Mr c K3
    change K4 sh n env (Dzd c cx) ((D:ℚ)*(BBL env x*(c:ℚ)))
    rwa [show (D:ℚ)*(BBL env x*(c:ℚ))=(c:ℚ)*((D:ℚ)*BBL env x) by ring]
  | d x q ihx=>
    intro D RI
    rw [O0] at RI ⊢
    generalize hb:(Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)=b at RI ⊢
    cases b with
    | false=>exact absurd RI Bool.false_ne_true
    | true=>
      simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hb
      obtain ⟨hq0,Axs⟩:=hb
      have hdiv:Nat.div D q*q=D:=by
        change (D/q)*q=D
        have P8:D % q=0:=Axs
        rw [Nat.mul_comm, <-Nat.add_zero (q*(D/q)), <-P8,Nat.div_add_mod]
      have Pe:(q:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
      have h:=ihx (Nat.div D q) RI
      change K4 sh n env _ ((D:ℚ)*(BBL env x/(q:ℚ)))
      have heq:(D:ℚ)*(BBL env x/(q:ℚ))=((Nat.div D q:Nat):ℚ)*BBL env x:=by
        have L7:((Nat.div D q:Nat):ℚ)*(q:ℚ)=(D:ℚ):=by exact_mod_cast hdiv
        rw [<-L7,mul_div_assoc',mul_assoc,mul_comm (q:ℚ), <-mul_assoc,mul_div_cancel_right₀ _ Pe]
      rwa [heq]
  | n x ihx=>
    intro D RI
    rw [P5] at RI ⊢
    generalize hx:BA1 sh n x D=px at RI ⊢
    cases px with | mk cx ox=>
    have K3:=ihx D (by rw [hx];exact RI);rw [hx] at K3
    have h:=Nn K3
    change K4 sh n env (FsG cx) ((D:ℚ)*(-BBL env x))
    rwa [mul_neg]
private theorem NL {sh n:Nat} {env:List ℚ} (hlen:env.length=n) {c:AKO} {v:ℚ}
    (hr:K4 sh n env c v) (hv:0<v) (RI:LKR (Nat.shiftLeft 1 sh) c=true):False:=by
  obtain ⟨f,hbnd,hgeo,hq⟩:=hr
  cases c with | mk p n0 r=>
  change (Nat.ble p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh))=true at RI
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,N8,Kj,M8] at RI
  obtain ⟨⟨hle,AQ2⟩,h2r⟩:=RI
  have hB:2*(r:Int)<((2 ^ sh:Nat):Int):=by exact_mod_cast h2r
  cases f with
  | nil=>simp only [BHV] at hq;linarith
  | cons c0 g=>
    rw [L6] at hbnd
    have hV:(p:Int) -(n0:Int)=c0+K2 g (BiT ((2 ^ sh:Nat):Int) n ((2 ^ sh:Nat):Int)):=by
      rw [<-hgeo,K2,mul_one]
    have hmul:=Lw ((2 ^ sh:Nat):Int) n g ((2 ^ sh:Nat):Int) 1
    rw [mul_one] at hmul;rw [hmul] at hV
    have hz:=MM ((2 ^ sh:Nat):Int) (K2 g (BiT ((2 ^ sh:Nat):Int) n 1))
      c0 r hB hbnd.1 (by rw [<-hV];omega)
    have hzero:=M5 ((2 ^ sh:Nat):Int) r hB n g hbnd.2 hz env hlen
    rw [BHV,mul_one,hzero,add_zero] at hq
    rw [hz,mul_zero,add_zero] at hV
    have hc0:c0<=0:=by omega
    have PR:(c0:ℚ)<=0:=by exact_mod_cast hc0
    linarith
private theorem Mp {sh n:Nat} {env:List ℚ} (hlen:env.length=n) {c:AKO} {v:ℚ}
    (hr:K4 sh n env c v) (hv:0<=v) (RI:IfI (Nat.shiftLeft 1 sh) c=true):False:=by
  obtain ⟨f,hbnd,hgeo,hq⟩:=hr
  cases c with | mk p n0 r=>
  change (Nat.blt p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh))=true at RI
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,N8,Kj,M8] at RI
  obtain ⟨⟨hlt,AQ2⟩,h2r⟩:=RI
  have hB:2*(r:Int)<((2 ^ sh:Nat):Int):=by exact_mod_cast h2r
  cases f with
  | nil=>simp only [K2] at hgeo;omega
  | cons c0 g=>
    rw [L6] at hbnd
    have hV:(p:Int) -(n0:Int)=c0+K2 g (BiT ((2 ^ sh:Nat):Int) n ((2 ^ sh:Nat):Int)):=by
      rw [<-hgeo,K2,mul_one]
    have hmul:=Lw ((2 ^ sh:Nat):Int) n g ((2 ^ sh:Nat):Int) 1
    rw [mul_one] at hmul;rw [hmul] at hV
    have hz:=MM ((2 ^ sh:Nat):Int) (K2 g (BiT ((2 ^ sh:Nat):Int) n 1))
      c0 r hB hbnd.1 (by rw [<-hV];omega)
    have hzero:=M5 ((2 ^ sh:Nat):Int) r hB n g hbnd.2 hz env hlen
    rw [BHV,mul_one,hzero,add_zero] at hq
    rw [hz,mul_zero,add_zero] at hV
    have hc0:c0<0:=by omega
    have PR:(c0:ℚ)<0:=by exact_mod_cast hc0
    linarith
private theorem N7 {α:Type} (P:α ->Prop) (v:α) (hv:P v):
    ∀ (d i:Nat),P (CBF (mkR d v) i)
  | 0,_=>hv
  | d+1,i=>by
    change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0)
      (CBF (mkR d v) (Nat.shiftRight i 1)) (CBF (mkR d v) (Nat.shiftRight i 1)))
    cases Nat.beq (Nat.land i 1) 0<;>exact N7 P v hv d _
private theorem LR {α:Type} (P:α ->Prop):
    ∀ (t:BXV α) (j:Nat) (val:α),(∀ i,P (CBF t i)) ->P val ->∀ i,P (CBF (C2c t j val) i)
  | .leaf _,_,val,_,AeF,_=>AeF
  | .node l r,j,val,ht,AeF,i=>by
    have hl:∀ k,P (CBF l k):=fun k=>by
      have:=ht (2*k)
      have hb:Nat.beq (Nat.land (2*k) 1) 0=true:=by
        change ((2*k &&& 1)==0)=true;rw [Nat.and_one_is_mod];simp [Nat.mul_mod_right]
      have hs:Nat.shiftRight (2*k) 1=k:=by
        change (2*k)>>>1=k;rw [Nat.shiftRight_eq_div_pow];omega
      change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land (2*k) 1) 0)
        (CBF r (Nat.shiftRight (2*k) 1)) (CBF l (Nat.shiftRight (2*k) 1))) at this
      rw [hb,hs] at this;exact this
    have hr:∀ k,P (CBF r k):=fun k=>by
      have:=ht (2*k+1)
      have hb:Nat.beq (Nat.land (2*k+1) 1) 0=false:=by
        change ((2*k+1 &&& 1)==0)=false;rw [Nat.and_one_is_mod];simp [show (2*k+1) % 2=1 by omega]
      have hs:Nat.shiftRight (2*k+1) 1=k:=by
        change (2*k+1)>>>1=k;rw [Nat.shiftRight_eq_div_pow];omega
      change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land (2*k+1) 1) 0)
        (CBF r (Nat.shiftRight (2*k+1) 1)) (CBF l (Nat.shiftRight (2*k+1) 1))) at this
      rw [hb,hs] at this;exact this
    change P (CBF (@Bool.casesOn (fun _=>BXV α) (Nat.beq (Nat.land j 1) 0)
      (.node l (C2c r (Nat.shiftRight j 1) val))
      (.node (C2c l (Nat.shiftRight j 1) val) r)) i)
    cases Nat.beq (Nat.land j 1) 0
    . change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0) (CBF (C2c r _ val) _) (CBF l _))
      cases Nat.beq (Nat.land i 1) 0
      . exact LR P r _ val hr AeF _
      . exact hl _
    . change P (@Bool.casesOn (fun _=>α) (Nat.beq (Nat.land i 1) 0) (CBF r _) (CBF (C2c l _ val) _))
      cases Nat.beq (Nat.land i 1) 0
      . exact hr _
      . exact LR P l _ val hl AeF _
private theorem N0 (sh n:Nat) (x y:QE) (D:Nat) (rs:List (QR × Nat))
    (arr:BXV AKO) (idx:Nat) (ok:Bool):
    Dzj sh n ((.le x y,D)::rs) arr idx ok=
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) (fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) (fun cy oy=>
        Dzj sh n rs (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem N1 (sh n:Nat) (x y:QE) (D:Nat) (rs:List (QR × Nat))
    (arr:BXV AKO) (idx:Nat) (ok:Bool):
    Dzj sh n ((.lt x y,D)::rs) arr idx ok=
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) (fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) (fun cy oy=>
        Dzj sh n rs (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem Mx (sh n:Nat) (x y:QE) (D:Nat) (rs:List (QR × Nat))
    (arr:BXV AKO) (idx:Nat) (ok:Bool):
    Dzj sh n ((.eq x y,D)::rs) arr idx ok=
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n x D) (fun cx ox=>
      @Prod.casesOn AKO Bool (fun _=>BXV AKO × Bool) (BA1 sh n y D) (fun cy oy=>
        Dzj sh n rs (C2c (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (CHb cx cy))
          (Nat.add idx 2) (ok && Nat.blt 0 D && ox && oy))):=rfl
private theorem LP {sh n:Nat}:
    ∀ (rs:List (QR × Nat)) (arr:BXV AKO) (idx:Nat),(Dzj sh n rs arr idx false).2=false
  | [],_,_=>rfl
  | (r,D)::rs,arr,idx=>by
    cases r with
    | le x y=>
      rw [N0];generalize BA1 sh n x D=px;generalize BA1 sh n y D=py
      cases px;cases py;simpa using LP rs _ _
    | lt x y=>
      rw [N1];generalize BA1 sh n x D=px;generalize BA1 sh n y D=py
      cases px;cases py;simpa using LP rs _ _
    | eq x y=>
      rw [Mx];generalize BA1 sh n x D=px;generalize BA1 sh n y D=py
      cases px;cases py;simpa using LP rs _ _
private theorem Ls {sh n:Nat} {env:List ℚ} (hlen:env.length=n):
    ∀ (rs:List (QR × Nat)) (arr:BXV AKO) (idx:Nat) (ok:Bool),
      Inn env rs ->
      (∀ i,K8 sh n env (CBF arr i)) ->
      (Dzj sh n rs arr idx ok).2=true ->
      ∀ i,K8 sh n env (CBF (Dzj sh n rs arr idx ok).1 i)
  | [],arr,_,_,_,K7,_,i=>K7 i
  | (r,D)::rs,arr,idx,ok,⟨hr,hrs⟩,K7,RI,i=>by
    cases r with
    | le x y=>
      rw [N0] at RI ⊢
      generalize hx:BA1 sh n x D=px at RI ⊢
      generalize hy:BA1 sh n y D=py at RI ⊢
      cases px with | mk cx ox=>
      cases py with | mk cy oy=>
      have L8:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at RI
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        . rw [hf,LP] at RI;exact absurd RI Bool.false_ne_true
        . rfl
      simp only [Bool.and_eq_true,Nat.blt_eq] at L8
      obtain ⟨⟨⟨_,hD⟩,hox⟩,hoy⟩:=L8
      have K3:=L5 hlen x D (by rw [hx];exact hox);rw [hx] at K3
      have K5:=L5 hlen y D (by rw [hy];exact hoy);rw [hy] at K5
      have hnn:K8 sh n env (CHb cy cx):=
        ⟨(D:ℚ)*BBL env y -(D:ℚ)*BBL env x,
          by have hle:BBL env x<=BBL env y:=hr
             have L7:(0:ℚ)<=D:=Nat.cast_nonneg D
             rw [<-mul_sub];exact mul_nonneg L7 (sub_nonneg.mpr hle),
          LI K5 K3⟩
      exact Ls hlen rs (C2c arr idx (CHb cy cx)) (Nat.add idx 1) _ hrs
        (LR _ arr idx _ K7 hnn) RI i
    | lt x y=>
      rw [N1] at RI ⊢
      generalize hx:BA1 sh n x D=px at RI ⊢
      generalize hy:BA1 sh n y D=py at RI ⊢
      cases px with | mk cx ox=>
      cases py with | mk cy oy=>
      have L8:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at RI
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        . rw [hf,LP] at RI;exact absurd RI Bool.false_ne_true
        . rfl
      simp only [Bool.and_eq_true,Nat.blt_eq] at L8
      obtain ⟨⟨⟨_,hD⟩,hox⟩,hoy⟩:=L8
      have K3:=L5 hlen x D (by rw [hx];exact hox);rw [hx] at K3
      have K5:=L5 hlen y D (by rw [hy];exact hoy);rw [hy] at K5
      have hnn:K8 sh n env (CHb cy cx):=
        ⟨(D:ℚ)*BBL env y -(D:ℚ)*BBL env x,
          by have hlt:BBL env x<BBL env y:=hr
             have L7:(0:ℚ)<=D:=Nat.cast_nonneg D
             rw [<-mul_sub];exact mul_nonneg L7 (sub_nonneg.mpr hlt.le),
          LI K5 K3⟩
      exact Ls hlen rs (C2c arr idx (CHb cy cx)) (Nat.add idx 1) _ hrs
        (LR _ arr idx _ K7 hnn) RI i
    | eq x y=>
      rw [Mx] at RI ⊢
      generalize hx:BA1 sh n x D=px at RI ⊢
      generalize hy:BA1 sh n y D=py at RI ⊢
      cases px with | mk cx ox=>
      cases py with | mk cy oy=>
      have L8:(ok && Nat.blt 0 D && ox && oy)=true:=by
        dsimp only at RI
        cases hf:(ok && Nat.blt 0 D && ox && oy)
        . rw [hf,LP] at RI;exact absurd RI Bool.false_ne_true
        . rfl
      simp only [Bool.and_eq_true,Nat.blt_eq] at L8
      obtain ⟨⟨⟨_,hD⟩,hox⟩,hoy⟩:=L8
      have K3:=L5 hlen x D (by rw [hx];exact hox);rw [hx] at K3
      have K5:=L5 hlen y D (by rw [hy];exact hoy);rw [hy] at K5
      have heq:BBL env x=BBL env y:=hr
      have Gp3:K8 sh n env (CHb cy cx):=
        ⟨(D:ℚ)*BBL env y -(D:ℚ)*BBL env x,by rw [heq];linarith,LI K5 K3⟩
      have Gp4:K8 sh n env (CHb cx cy):=
        ⟨(D:ℚ)*BBL env x -(D:ℚ)*BBL env y,by rw [heq];linarith,LI K3 K5⟩
      exact Ls hlen rs (C2c (C2c arr idx (CHb cy cx)) (Nat.add idx 1) (CHb cx cy))
        (Nat.add idx 2) _ hrs
        (LR _ _ _ _ (LR _ arr idx _ K7 Gp3) Gp4) RI i
private theorem Ln {sh n:Nat} {env:List ℚ} (arr:BXV AKO)
    (K7:∀ i,K8 sh n env (CBF arr i)):∀ row:EvB,K8 sh n env (HUX arr row)
  | .z=>N2 sh n env
  | .a i w tl=>Lo (Lg w (K7 i)) (Ln arr K7 tl)
  | .b i0 w0 i1 w1 i2 w2 i3 w3 tl=>
    Lo
      (Lo
        (Lo (Lg w0 (K7 i0)) (Lg w1 (K7 i1)))
        (Lo (Lg w2 (K7 i2)) (Lg w3 (K7 i3))))
      (Ln arr K7 tl)
private theorem N9 {sh n:Nat} {env:List ℚ} (hlen:env.length=n)
    (arr:BXV AKO) (K7:∀ i,K8 sh n env (CBF arr i))
    (g:D2b) (AM9:Icy sh n (Nat.shiftLeft 1 sh) arr g=true):Ieu env g:=by
  cases g with
  | le x y D K6 row=>
    change (Nat.blt 0 D && Nat.blt 0 K6 && _)=true at AM9
    generalize hx:BA1 sh n x D=px at AM9
    generalize hy:BA1 sh n y D=py at AM9
    cases px with | mk cx ox=>
    cases py with | mk cy oy=>
    simp only [Bool.and_eq_true,Nat.blt_eq] at AM9
    obtain ⟨⟨hD,hw⟩,⟨hox,hoy⟩,RI⟩:=AM9
    have K3:=L5 hlen x D (by rw [hx];exact hox);rw [hx] at K3
    have K5:=L5 hlen y D (by rw [hy];exact hoy);rw [hy] at K5
    obtain ⟨vr,hvr_nn,hrr⟩:=Ln arr K7 row
    by_contra hnot
    have hlt:BBL env y<BBL env x:=lt_of_not_ge hnot
    have AGG:0<(K6:ℚ)*((D:ℚ)*BBL env x -(D:ℚ)*BBL env y)+vr:=by
      have L7:(0:ℚ)<D:=Nat.cast_pos.mpr hD
      have MZ:(0:ℚ)<K6:=Nat.cast_pos.mpr hw
      have h1:0<(D:ℚ)*BBL env x -(D:ℚ)*BBL env y:=by
        rw [<-mul_sub];exact mul_pos L7 (sub_pos.mpr hlt)
      have h2:0<(K6:ℚ)*((D:ℚ)*BBL env x -(D:ℚ)*BBL env y):=mul_pos MZ h1
      linarith
    exact NL hlen (Lx (M9 K6 (LI K3 K5)) hrr) AGG RI
  | lt x y D K6 row=>
    change (Nat.blt 0 D && Nat.blt 0 K6 && _)=true at AM9
    generalize hx:BA1 sh n x D=px at AM9
    generalize hy:BA1 sh n y D=py at AM9
    cases px with | mk cx ox=>
    cases py with | mk cy oy=>
    simp only [Bool.and_eq_true,Nat.blt_eq] at AM9
    obtain ⟨⟨hD,hw⟩,⟨hox,hoy⟩,RI⟩:=AM9
    have K3:=L5 hlen x D (by rw [hx];exact hox);rw [hx] at K3
    have K5:=L5 hlen y D (by rw [hy];exact hoy);rw [hy] at K5
    obtain ⟨vr,hvr_nn,hrr⟩:=Ln arr K7 row
    by_contra hnot
    have hle:BBL env y<=BBL env x:=le_of_not_gt hnot
    have hnn:0<=(K6:ℚ)*((D:ℚ)*BBL env x -(D:ℚ)*BBL env y)+vr:=by
      have L7:(0:ℚ)<=D:=Nat.cast_nonneg D
      have MZ:(0:ℚ)<=K6:=Nat.cast_nonneg K6
      have h1:0<=(D:ℚ)*BBL env x -(D:ℚ)*BBL env y:=by
        rw [<-mul_sub];exact mul_nonneg L7 (sub_nonneg.mpr hle)
      have h2:0<=(K6:ℚ)*((D:ℚ)*BBL env x -(D:ℚ)*BBL env y):=mul_nonneg MZ h1
      linarith
    exact Mp hlen (Lx (M9 K6 (LI K3 K5)) hrr) hnn RI
  | fls row=>
    obtain ⟨vr,hvr_nn,hrr⟩:=Ln arr K7 row
    exact Mp hlen hrr hvr_nn AM9
end Sound
theorem OfI (env:List ℚ) (sh n:Nat) (base:List (QR × Nat)) (goals:List D2b)
    (hlen:env.length=n) (hb:Inn env base) (hc:Ibn sh n base goals=true):
    Okp env goals:=by
  unfold Ibn at hc
  dsimp only at hc
  generalize hp:Dzj sh n base (mkR 7 zNC) 0 true=p at hc
  cases p with | mk arr ok=>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨RI,hgs⟩:=hc
  have K7:∀ i,K8 sh n env (CBF arr i):=by
    have h1:=Ls hlen base (mkR 7 zNC) 0 true hb
      (N7 (K8 sh n env) zNC (N2 sh n env) 7) (by rw [hp];exact RI)
    rw [hp] at h1;exact h1
  clear hp RI hb
  induction goals with
  | nil=>exact trivial
  | cons g gs ih=>
    change (Icy sh n (Nat.shiftLeft 1 sh) arr g && _)=true at hgs
    rw [Bool.and_eq_true] at hgs
    exact ⟨N9 hlen arr K7 g hgs.1,ih hgs.2⟩
structure DoQ where
  base:List (QR × Nat)
  goal:D2b
noncomputable def Icz (sh n:Nat) (it:DoQ):Bool:=
  @DoQ.casesOn (fun _=>Bool) it fun base g=>Ibn sh n base [g]
noncomputable def Ibo (sh n:Nat) (cs:List DoQ):Bool:=
  @List.rec DoQ (fun _=>Bool) true (fun it _ ih=>Icz sh n it && ih) cs
private def Nr:DoQ:=⟨[], .le (.k 0) (.k 0) 1 1 .z⟩
@[reducible] noncomputable def HW7 (cs:List DoQ) (i:Nat):DoQ:=
  @List.rec DoQ (fun _=>Nat ->DoQ) (fun _=>Nr)
    (fun it _ ih i=>@Nat.casesOn (fun _=>DoQ) i it (fun j=>ih j)) cs i
private theorem Md (sh n:Nat):
    ∀ (cs:List DoQ) (i:Nat),Ibo sh n cs=true ->
      i<cs.length ->Icz sh n (HW7 cs i)=true
  | [],_,_,hi=>absurd hi (Nat.not_lt_zero _)
  | it::ADd,i,h,hi=>by
    have h':(Icz sh n it && Ibo sh n ADd)=true:=h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero=>exact h'.1
    | succ j=>exact Md sh n ADd j h'.2 (Nat.lt_of_succ_lt_succ hi)
theorem TF6 (env:List ℚ) (sh n:Nat) (cs:List DoQ)
    (h:Ibo sh n cs=true) (i:Nat) (hi:i<cs.length)
    (hlen:env.length=n) (hb:Inn env (HW7 cs i).base):
    Ieu env (HW7 cs i).goal:=by
  have hc:=Md sh n cs i h hi
  revert hb hc
  cases HW7 cs i with
  | mk base g=>
    intro hb hc
    exact (OfI env sh n base [g] hlen hb hc).1
end ProximityPrize.SubmissionBinaryLower.QCert

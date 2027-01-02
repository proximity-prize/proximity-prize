import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
open Int.Internal.Linear
open Lean (RArray)
def right(u:jE):Nat->jE
 | 0=>u
 | n+1=>pick true (right u n)
def get(g:axD)(i:Nat):jE:=
 let j:=i/128
 let u:=right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u
def HO(i:Nat):Nat:=bif Nat.ble 128 i then 1 <<< i else 0
def erase(x i:Nat):Nat:=x ^^^ (x &&& (1 <<< i))
def iV(c:Context)(g:axD)(x:Nat):Prop:=
 ∀ i,x.testBit i->seen c (get g i)
variable {c:Context}{g:axD}{x y:Nat}
lemma nux(a:known c g)(i:Nat)(h:iV c g (HO i)):
 seen c (get g i):=by
 by_cases b:128<=i
 · apply h
   simp[HO,b,Nat.shiftLeft_eq]
 have u:i/128=0:=by omega
 have v:i % 128=i:=by omega
 simpa [get,u,v,right] using a i
def node(i:Nat):=(i%128)+256*(i/128)
noncomputable def dz3 (u:Ck)(n:Nat):Ck:=
 @Nat.rec (fun _=>Ck) u (fun _ a=>aa9 true a) n
noncomputable def bdy (a:RArray Ck)(i:Nat):Ck:=
 let j:=Nat.shiftRight i 7
 let u:=dz3 (anp a (Nat.land i 127)) (Nat.shiftRight j 1)
 @Bool.casesOn (fun _=>Ck) (Nat.beq (Nat.land j 1) 0) (aa9 false u) u
noncomputable def bOW (a:RArray Ck)(i:Nat):Ck:=
 @Nat.casesOn (fun _=>Ck) i (bdy a 0) (fun j=>bdy a (Nat.succ j))
noncomputable def bn7 (i:Nat):Nat:=
 @Bool.casesOn (fun _=>Nat) (Nat.ble 128 i) 0 (Nat.shiftLeft 1 i)
noncomputable def ceA (x i:Nat):Nat:=
 Nat.xor x (Nat.land x (Nat.shiftLeft 1 i))
noncomputable def chh (i:Nat):Nat:=
 Nat.add (Nat.land i 127) (Nat.shiftLeft (Nat.shiftRight i 7) 8)
noncomputable def bO2 (m:RArray Ck)(b g n:Nat):
    Nat->Nat->Nat->Nat->Nat->Option Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Option Nat)
    (fun _ p d r f=>
      @Bool.casesOn (fun _=>Option Nat) (aui p d r) none (some f))
    (fun _ j c p d r f=>
      let a:=Nat.shiftRight (Nat.land c g) 12
      let s:=Nat.beq (Nat.land c 1) 1
      let h:=Nat.land (Nat.shiftRight c 1) 2047
      let e:=Nat.lor f (bn7 h)
      @OB.casesOn (fun _=>Option Nat) (ap9 s (bOW m h)) fun o k l=>
        @Bool.casesOn (fun _=>Option Nat) o
          (j (Nat.shiftRight c b) (Nat.add p (Nat.mul a k)) d (Nat.add r (Nat.mul a l)) e)
          (j (Nat.shiftRight c b) p (Nat.add d (Nat.mul a k)) (Nat.add r (Nat.mul a l)) e))
    n
noncomputable def a8S (e:RArray Ck)(p:Proof):Option Nat:=
  @Proof.rec (fun _=>Option Nat)
    (fun i _ _ a c=>
      @Option.casesOn Nat (fun _=>Option Nat) a none fun f=>
        @Option.casesOn Nat (fun _=>Option Nat) c none fun g=>
          let d:=chh i
          some (Nat.lor (bn7 d) (Nat.lor (ceA f (Nat.add d 128)) (ceA g (Nat.add d 256)))))
    (fun b n k=>bO2 e b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0)
    (fun h k=>let b:=Nat.add (Nat.add 11 (Nat.shiftRight h 17)) 1;bO2 e b (Nat.sub (Nat.shiftLeft 1 b) 1) (Nat.land h 127) (hCI 11 h k) 0 0 0 0)
    p
noncomputable def fH3 (a:RArray Ck)(p:Proof):Bool:=
 @Option.casesOn Nat (fun _=>Bool) (a8S a p) false (fun m=>Nat.beq m 0)
noncomputable def fQj (t:RArray jE)(p:Proof):Bool:=
 fH3 (awZ t) p
def azf(c:Context)(a:RArray Ck)(x:Nat):Prop:=
 ∀ i,x.testBit i->abL c (bdy a i)
lemma esq(i:Nat):bn7 i=HO i:=by
 unfold bn7 HO
 cases Nat.ble 128 i<;>rfl
lemma fQr(x i:Nat):ceA x i=erase x i:=rfl
lemma iNC(i:Nat):chh i=node i:=by
 unfold chh node
 change (i &&& 127)+((i >>> 7) <<< 8)=i % 128+256*(i/128)
 have a:i &&& 127=i % 128:=by
  have:=Nat.and_two_pow_sub_one_eq_mod i 7
  simpa using this
 have b:i >>> 7=i/128:=by rw[Nat.shiftRight_eq_div_pow]
 have c:(i/128) <<< 8=256*(i/128):=by rw[Nat.shiftLeft_eq];ring
 rw[a,b,c]
lemma fI7(a:RArray Ck)(i:Nat):bOW a i=bdy a i:=by
 cases i<;>rfl
lemma fOV{c:Context}{a:RArray Ck}{x i:Nat}
  (h:azf c a (erase x i))(s:abL c (bdy a i)):azf c a x:=by
 intro j d
 by_cases e:i=j
 ·exact e ▸ s
 apply h
 have b:(1 <<< i:Nat).testBit j=false:=by
  rw[Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp[erase,b,d]
lemma cbb{c:Context}{d:RArray Ck}(a:abX c d)(i:Nat)
    (h:azf c d (HO i)):abL c (bdy d i):=by
  by_cases b:128<=i
  · apply h
    simp[HO,b,Nat.shiftLeft_eq]
  have e:Nat.shiftRight i 7=0:=by
    change i >>> 7=0;rw[Nat.shiftRight_eq_div_pow];omega
  unfold bdy
  rw[e]
  exact aOL a _
lemma cOE{c:Context}{d:RArray Ck}(i:Nat)
  (s:abL c (bdy d (node i))):
  abL c (bdy d (node i+128))\/abL c (bdy d (node i+256)):=by
 have a: ∀ m:Nat,Nat.land m 127=m % 128:=fun m=>by
  change m &&& 127=m % 128;simpa using Nat.and_two_pow_sub_one_eq_mod m 7
 have b: ∀ m:Nat,Nat.land m 1=m % 2:=fun m=>by
  change m &&& 1=m % 2;simpa using Nat.and_two_pow_sub_one_eq_mod m 1
 have f: ∀ m:Nat,Nat.shiftRight m 7=m/128:=fun m=>by
  change m >>> 7=m/128;rw[Nat.shiftRight_eq_div_pow]
 have e: ∀ m:Nat,Nat.shiftRight m 1=m/2:=fun m=>by
  change m >>> 1=m/2;rw[Nat.shiftRight_eq_div_pow]
 have g:node i % 128=i % 128:=by unfold node;omega
 have h:(node i+128) % 128=i % 128:=by unfold node;omega
 have j:(node i+256) % 128=i % 128:=by unfold node;omega
 have k:node i/128=2*(i/128):=by unfold node;omega
 have l:(node i+128)/128=2*(i/128)+1:=by unfold node;omega
 have n:(node i+256)/128=2*(i/128)+2:=by unfold node;omega
 have o:(2*(i/128)+1) % 2=1:=by omega
 have p:(2*(i/128)+1)/2=i/128:=by omega
 have q:(2*(i/128)+2)/2=i/128+1:=by omega
 have r:(2*(i/128)+2) % 2=0:=by omega
 have t:(2*(i/128)) % 2=0:=by omega
 have u:(2*(i/128))/2=i/128:=by omega
 unfold bdy at s ⊢
 simp only[a,b,f,e,g,h,j,k,l,n,o,p,q,r,t,u] at s ⊢
 change abL c (dz3 (anp d (i % 128)) (i/128)) at s
 change abL c (aa9 false (dz3 (anp d (i % 128)) (i/128))) \/
  abL c (aa9 true (dz3 (anp d (i % 128)) (i/128)))
 exact aZh s
lemma imd(h:RArray Ck)(b c n d p f r g:Nat):
    bO2 h b c (n+1) d p f r g=
      let a:=Nat.shiftRight (Nat.land d c) 12
      let s:=Nat.beq (Nat.land d 1) 1
      let j:=Nat.land (Nat.shiftRight d 1) 2047
      let e:=Nat.lor g (bn7 j)
      @OB.casesOn (fun _=>Option Nat) (ap9 s (bOW h j)) (fun m k l=>
        @Bool.casesOn (fun _=>Option Nat) m
          (bO2 h b c n (Nat.shiftRight d b) (Nat.add p (Nat.mul a k)) f (Nat.add r (Nat.mul a l)) e)
          (bO2 h b c n (Nat.shiftRight d b) p (Nat.add f (Nat.mul a k)) (Nat.add r (Nat.mul a l)) e)):=rfl
lemma iil{c:Context}{k:RArray Ck}(A:abX c k)
    (b l n u p m r f M a e:Nat)(s:Bool)
    (B: ∀ (rem' p' neg' r' acc':Nat),
      bO2 k b l n rem' p' neg' r' acc'=some M ->
      (∀ i,acc'.testBit i->M.testBit i) /\
      (azf c k M->Can c ⟨(p':Int)-neg',r'⟩ -> False))
    (h:(@OB.casesOn (fun _=>Option Nat) (ap9 s (bOW k e)) fun y x z=>
      @Bool.casesOn (fun _=>Option Nat) y
        (bO2 k b l n (Nat.shiftRight u b) (Nat.add p (Nat.mul a x)) m (Nat.add r (Nat.mul a z)) (Nat.lor f (bn7 e)))
        (bO2 k b l n (Nat.shiftRight u b) p (Nat.add m (Nat.mul a x)) (Nat.add r (Nat.mul a z)) (Nat.lor f (bn7 e))))=some M):
    (∀ i,f.testBit i->M.testBit i) /\
    (azf c k M->Can c ⟨(p:Int)-m,r⟩ -> False):=by
  cases hv:ap9 s (bOW k e) with
  | mk y x z=>
    rw[hv] at h
    cases y with
    | false=>
      have g:=B _ _ _ _ _ h
      constructor
      · intro i q
        apply g.1
        change (f ||| bn7 e).testBit i=true
        simp[q]
      · intro t v
        have j:azf c k (HO e):=fun i q=>t i (g.1 i (by
          change (f ||| bn7 e).testBit i=true;rw[esq];simp[q]))
        have o:abL c (bOW k e):=by rw[fI7];exact cbb A e j
        have w:=brK o s
        have d:= @aMW c p m r a (ap9 s (bOW k e)) v w
        rw[hv] at d
        exact g.2 t (d.1 rfl)
    | true=>
      have g:=B _ _ _ _ _ h
      constructor
      · intro i q
        apply g.1
        change (f ||| bn7 e).testBit i=true
        simp[q]
      · intro t v
        have j:azf c k (HO e):=fun i q=>t i (g.1 i (by
          change (f ||| bn7 e).testBit i=true;rw[esq];simp[q]))
        have o:abL c (bOW k e):=by rw[fI7];exact cbb A e j
        have w:=brK o s
        have d:= @aMW c p m r a (ap9 s (bOW k e)) v w
        rw[hv] at d
        exact g.2 t (d.2 rfl)
lemma emT{c:Context}{g:RArray Ck}(j:abX c g)(b a:Nat):
  ∀ (n rem p neg r acc M:Nat),
   bO2 g b a n rem p neg r acc=some M ->
   (∀ i,acc.testBit i->M.testBit i) /\
   (azf c g M->Can c ⟨(p:Int)-neg,r⟩ -> False)
 | 0,_,p,neg,r,acc,M,h=>by
  change (@Bool.casesOn (fun _=>Option Nat) (aui p neg r) none (some acc))=some M at h
  cases ho:aui p neg r with
  | false=>rw[ho] at h;exact nomatch h
  | true=>
   rw[ho] at h
   have k:acc=M:=Option.some.inj h
   subst k
   exact⟨fun _ m=>m,fun _ l=>aIr l ho⟩
 | n+1,rem,p,neg,r,acc,M,h=>by
  rw[imd] at h
  exact iil j b a n rem p neg r acc M _ _ _
   (fun f o e q d=>emT j b a n f o e q d M) h
lemma ca0{c:Context}{a:RArray Ck}(m:abX c a):
    ∀ (p:Proof)(M:Nat),a8S a p=some M->azf c a M->False
  | .sum b n k,M,h,hM=>
    (emT m b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0 M h).2 hM (aqO c)
  | .c h1 k1,M,h,hM=>by
    unfold a8S at h
    exact(emT m _ _ _ _ 0 0 0 0 M h).2 hM (aqO c)
  | .step i l r,M,h,hM=>by
    change (@Option.casesOn Nat (fun _=>Option Nat) (a8S a l) none fun f=>
      @Option.casesOn Nat (fun _=>Option Nat) (a8S a r) none fun g=>
        let q:=chh i
        some (Nat.lor (bn7 q) (Nat.lor (ceA f (Nat.add q 128)) (ceA g (Nat.add q 256)))))=some M at h
    cases hl:a8S a l with
    | none=>rw[hl] at h;exact nomatch h
    | some f=>
      rw[hl] at h
      cases hr:a8S a r with
      | none=>rw[hr] at h;exact nomatch h
      | some g=>
        rw[hr] at h
        have o:=Option.some.inj h
        subst o
        have d:azf c a (HO (node i) ||| (erase f (node i+128) ||| erase g (node i+256))):=by
          intro j e
          apply hM j
          change (bn7 (chh i) ||| (ceA f (chh i+128) ||| ceA g (chh i+256))).testBit j=true
          rw[esq,fQr,fQr,iNC]
          exact e
        have v:azf c a (HO (node i)):=fun j e=>d j (by simp[e])
        have s:azf c a (erase f (node i+128)):=fun j e=>d j (by simp[e])
        have u:azf c a (erase g (node i+256)):=fun j e=>d j (by simp[e])
        exact(cOE i (cbb m _ v)).elim
          (fun t=>ca0 m l f hl (fOV s t))
          (fun t=>ca0 m r g hr (fOV u t))
lemma Ci(c:Context)(t:RArray jE)(p:Proof)
 (h:present c t)(a:fQj t p):False:=by
  unfold fQj fH3 at a
  cases hm:a8S (awZ t) p with
  | none=>rw[hm] at a;exact nomatch a
  | some M=>
   rw[hm] at a
   have b:M=0:=Nat.beq_eq.mp a
   subst b
   exact ca0 (aF1 h) p 0 hm (fun _ d=>by simp at d)

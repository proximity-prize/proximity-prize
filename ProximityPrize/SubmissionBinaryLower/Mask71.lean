import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
open Int.Internal.Linear
open Lean (RArray)
def right(u:Formula):Nat->Formula
 | 0=>u
 | n+1=>pick true (right u n)
def get(g:Store)(i:Nat):Formula :=
 let j:=i/128;let u:=right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u
def mark(i:Nat):Nat:=bif Nat.ble 128 i then 1 <<< i else 0
def erase(x i:Nat):Nat:=x ^^^ (x &&& (1 <<< i))
def holds(c:Context)(g:Store)(x:Nat):Prop :=
 ∀ i,x.testBit i->seen c (get g i)
variable {c:Context}{g:Store}{x y:Nat}
lemma union(h:holds c g (x ||| y)):holds c g x/\holds c g y :=
 ⟨fun i e=>h i (by simp [e]),fun i e=>h i (by simp [e])⟩
lemma restore{i:Nat}(h:holds c g (erase x i))(s:seen c (get g i)) :
 holds c g x:=by
 intro j hj
 by_cases e:i=j
 ·exact e ▸ s
 apply h
 have a:(1 <<< i:Nat).testBit j=false:=by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase,a,hj]
lemma obtain_one(a:known c g)(i:Nat)(h:holds c g (mark i)) :
 seen c (get g i):=by
 by_cases b:128<=i
 · apply h
   simp [mark,b,Nat.shiftLeft_eq]
 have u:i / 128=0:=by omega
 have v:i % 128=i:=by omega
 simpa [get,u,v,right] using a i
def node(i:Nat):=(i%128) + 256*(i/128)
lemma choose_one(i:Nat)(s:seen c (get g (node i))) :
 seen c (get g (node i + 128))\/seen c (get g (node i + 256)):=by
 have a : node i%128=i%128:=by unfold node;omega
 have b : (node i+128)%128=i%128:=by unfold node;omega
 have d : (node i+256)%128=i%128:=by unfold node;omega
 have e : node i/128=2*(i/128):=by unfold node;omega
 have f : (node i+128)/128=2*(i/128)+1:=by unfold node;omega
 have h : (node i+256)/128=2*(i/128)+2:=by unfold node;omega
 have j : (2*(i/128)+1)%2=1:=by omega
 have k : (2*(i/128)+1)/2=i/128:=by omega
 have l : (2*(i/128)+2)/2=i/128+1:=by omega
 have m : (2*(i/128)+2)%2=0:=by omega
 have n : 2*(i/128)%2=0:=by omega
 have o:2*(i/128)/2=i/128:=by omega
 simp only[get,a,b,d,e,f,h,j,k,l,m,n,o,right] at s ⊢;change seen c (right (g (i%128)) (i/128)) at s
 change seen c (pick false (right (g (i%128)) (i/128))) \/
  seen c (pick true (right (g (i%128)) (i/128)))
 generalize right (g (i%128)) (i/128)=u at *
 cases u <;> simp [pick,seen] at * <;> exact s
def addr(z:Nat):Nat:=z / 2 % 2048
def item(g:Store)(b z:Nat):Code :=
 mul (Int.ofNat ((z % (1 <<< b)) / 4096))
  (row (project (Nat.beq (z%2) 1) (get g (addr z))))
noncomputable def amount (g:Store)(b n k:Nat):Code :=
 Nat.rec (motive:=fun _=>Code) (atom 0)
  (fun i acc=>inc (item g b (k >>> (i*b))) acc) n
def need(b n k:Nat):Nat :=
 Nat.rec (motive:=fun _=>Nat) 0
  (fun i acc=>mark (addr (k >>> (i*b))) ||| acc) n
lemma avail(a:known c g)(b n k:Nat)(h:holds c g (need b n k)) :
 Can c (amount g b n k):=by
 induction n with
 | zero=>exact zero_ok _
 | succ n ih =>
  change holds c g (mark (addr (k >>> (n*b))) ||| need b n k) at h
  obtain ⟨u,v⟩:=union h;change Can c (inc (item g b (k >>> (n*b))) (amount g b n k));exact combine _ (extract (obtain_one a _ u) _) (ih v)
def required:Proof->Nat
 | .step i p q=>mark (node i) ||| (erase (required p) (node i+128) ||| erase (required q) (node i+256))
 | .sum b n k=>need b n k
 | .c h k=>need (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k)
noncomputable def check (g:Store):Proof->Bool
 | .step _ p q=>check g p && check g q
 | .sum b n k=>over (amount g b n k)
 | .c h k=>over (amount g (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k))
lemma no(a:known c g)(p:Proof)(h:holds c g (required p))(d:check g p):False:=by
 induction p with
 | sum b n k=>exact excess (avail a b n k h) d
 | c h0 k0=>exact excess (avail a _ _ _ h) d
 | step i p q hp hq =>
  rw [check,Bool.and_eq_true] at d;rw [required] at h;obtain ⟨u,v⟩:=union h;obtain ⟨l,r⟩:=union v
  exact (choose_one i (obtain_one a _ u)).elim
   (fun t=>hp (restore l t) d.1) (fun t=>hq (restore r t) d.2)
noncomputable def rightEnc (u:EncF)(n:Nat):EncF :=
 @Nat.rec (fun _=>EncF) u (fun _ ih=>pickEnc true ih) n
noncomputable def getEncM (a:RArray EncF)(i:Nat):EncF :=
 let j:=Nat.shiftRight i 7;let u:=rightEnc (rget a (Nat.land i 127)) (Nat.shiftRight j 1)
 @Bool.casesOn (fun _=>EncF) (Nat.beq (Nat.land j 1) 0) (pickEnc false u) u
noncomputable def getEncMC (a:RArray EncF)(i:Nat):EncF :=
 @Nat.casesOn (fun _=>EncF) i (getEncM a 0) (fun j=>getEncM a (Nat.succ j))
noncomputable def markF (i:Nat):Nat :=
 @Bool.casesOn (fun _=>Nat) (Nat.ble 128 i) 0 (Nat.shiftLeft 1 i)
noncomputable def eraseF (x i:Nat):Nat :=
 Nat.xor x (Nat.land x (Nat.shiftLeft 1 i))
noncomputable def nodeF (i:Nat):Nat :=
 Nat.add (Nat.land i 127) (Nat.shiftLeft (Nat.shiftRight i 7) 8)
noncomputable def payLoopM (f:RArray EncF)(b e n:Nat) :
    Nat->Nat->Nat->Nat->Nat->Option Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Option Nat)
    (fun _ p neg r acc =>
      @Bool.casesOn (fun _=>Option Nat) (overNat p neg r) none (some acc))
    (fun _ ih rem p neg r acc =>
      let a:=Nat.shiftRight (Nat.land rem e) 12;let s:=Nat.beq (Nat.land rem 1) 1;let d:=Nat.land (Nat.shiftRight rem 1) 2047;let c:=Nat.lor acc (markF d)
      @NCode.casesOn (fun _=>Option Nat) (projEnc s (getEncMC f d)) fun vn vm vr =>
        @Bool.casesOn (fun _=>Option Nat) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) c)
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) c))
    n
noncomputable def checkReqM (c:RArray EncF)(p:Proof):Option Nat :=
  @Proof.rec (fun _=>Option Nat)
    (fun i _ _ ihl ihr =>
      @Option.casesOn Nat (fun _=>Option Nat) ihl none fun ml =>
        @Option.casesOn Nat (fun _=>Option Nat) ihr none fun mr =>
          let a:=nodeF i
          some (Nat.lor (markF a) (Nat.lor (eraseF ml (Nat.add a 128)) (eraseF mr (Nat.add a 256)))))
    (fun b n k=>payLoopM c b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0)
    (fun h k=>let b:=Nat.add (Nat.add 11 (Nat.shiftRight h 17)) 1;payLoopM c b (Nat.sub (Nat.shiftLeft 1 b) 1) (Nat.land h 127) (uAWu 11 h k) 0 0 0 0)
    p
noncomputable def checkFastAux (a:RArray EncF)(p:Proof):Bool :=
 @Option.casesOn Nat (fun _=>Bool) (checkReqM a p) false (fun m=>Nat.beq m 0)
noncomputable def checkFast (t:RArray Formula)(p:Proof):Bool :=
 checkFastAux (encTree t) p
def holdsEnc(c:Context)(a:RArray EncF)(x:Nat):Prop :=
 ∀ i,x.testBit i->seenEnc c (getEncM a i)
lemma markF_eq(i:Nat):markF i=mark i:=by
 unfold markF mark
 cases Nat.ble 128 i <;> rfl
lemma eraseF_eq(x i:Nat):eraseF x i=erase x i:=rfl
lemma nodeF_eq(i:Nat):nodeF i=node i:=by
 unfold nodeF node;change (i &&& 127) + ((i >>> 7) <<< 8)=i % 128 + 256 * (i / 128)
 have h1:i &&& 127=i % 128:=by
  have:=Nat.and_two_pow_sub_one_eq_mod i 7;simpa using this
 have h2:i >>> 7=i / 128:=by rw [Nat.shiftRight_eq_div_pow]
 have h3:(i / 128) <<< 8=256 * (i / 128):=by rw [Nat.shiftLeft_eq];ring
 rw [h1,h2,h3]
lemma getEncMC_eq(a:RArray EncF)(i:Nat):getEncMC a i=getEncM a i:=by
 cases i <;> rfl
lemma restoreEnc{c:Context}{a:RArray EncF}{x i:Nat}(h:holdsEnc c a (erase x i))(s:seenEnc c (getEncM a i)):holdsEnc c a x:=by
 intro j hj
 by_cases e:i=j
 ·exact e ▸ s
 apply h
 have b:(1 <<< i:Nat).testBit j=false:=by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase,b,hj]
lemma obtain_one_enc{c:Context}{d:RArray EncF}(a:presentEnc c d)(i:Nat)(h:holdsEnc c d (mark i)):seenEnc c (getEncM d i):=by
  by_cases b:128<=i
  · apply h
    simp [mark,b,Nat.shiftLeft_eq]
  have e:Nat.shiftRight i 7=0:=by
    change i >>> 7=0;rw [Nat.shiftRight_eq_div_pow];omega
  unfold getEncM
  rw [e]
  exact rget_present a _
lemma choose_one_enc{c:Context}{a:RArray EncF}(i:Nat)(s:seenEnc c (getEncM a (node i))) :
  seenEnc c (getEncM a (node i + 128))\/seenEnc c (getEncM a (node i + 256)):=by
 have b : ∀ m:Nat,Nat.land m 127=m % 128:=fun m=>by
  change m &&& 127=m % 128;simpa using Nat.and_two_pow_sub_one_eq_mod m 7
 have land1 : ∀ m:Nat,Nat.land m 1=m % 2:=fun m=>by
  change m &&& 1=m % 2;simpa using Nat.and_two_pow_sub_one_eq_mod m 1
 have e : ∀ m:Nat,Nat.shiftRight m 7=m / 128:=fun m=>by
  change m >>> 7=m / 128;rw [Nat.shiftRight_eq_div_pow]
 have d : ∀ m:Nat,Nat.shiftRight m 1=m / 2:=fun m=>by
  change m >>> 1=m / 2;rw [Nat.shiftRight_eq_div_pow]
 have h0:node i % 128=i % 128:=by unfold node;omega
 have h1:(node i + 128) % 128=i % 128:=by unfold node;omega
 have h2:(node i + 256) % 128=i % 128:=by unfold node;omega
 have h3:node i / 128=2 * (i / 128):=by unfold node;omega
 have h4:(node i + 128) / 128=2 * (i / 128) + 1:=by unfold node;omega
 have h5:(node i + 256) / 128=2 * (i / 128) + 2:=by unfold node;omega
 have h6:(2 * (i / 128) + 1) % 2=1:=by omega
 have h7:(2 * (i / 128) + 1) / 2=i / 128:=by omega
 have h8:(2 * (i / 128) + 2) / 2=i / 128 + 1:=by omega
 have h9:(2 * (i / 128) + 2) % 2=0:=by omega
 have ha:(2 * (i / 128)) % 2=0:=by omega
 have f:(2 * (i / 128)) / 2=i / 128:=by omega
 unfold getEncM at s ⊢;simp only[b,land1,e,d,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ha,f] at s ⊢;change seenEnc c (rightEnc (rget a (i % 128)) (i / 128)) at s
 change seenEnc c (pickEnc false (rightEnc (rget a (i % 128)) (i / 128))) \/
  seenEnc c (pickEnc true (rightEnc (rget a (i % 128)) (i / 128)))
 exact pickEnc_sound s
lemma payLoopM_succ(e:RArray EncF)(b d n c p f r h:Nat) :
    payLoopM e b d (n + 1) c p f r h =
      let a:=Nat.shiftRight (Nat.land c d) 12;let s:=Nat.beq (Nat.land c 1) 1;let i:=Nat.land (Nat.shiftRight c 1) 2047;let g:=Nat.lor h (markF i)
      @NCode.casesOn (fun _=>Option Nat) (projEnc s (getEncMC e i)) (fun vn vm vr =>
        @Bool.casesOn (fun _=>Option Nat) vn
          (payLoopM e b d n (Nat.shiftRight c b) (Nat.add p (Nat.mul a vm)) f (Nat.add r (Nat.mul a vr)) g)
          (payLoopM e b d n (Nat.shiftRight c b) p (Nat.add f (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) g)):=rfl
lemma payStepM_sound{c:Context}{e:RArray EncF}(w:presentEnc c e)(b o n v p k r f M a d:Nat)(s:Bool)(x : ∀ (rem' p' neg' r' acc':Nat),
      payLoopM e b o n rem' p' neg' r' acc'=some M ->
      (∀ i,acc'.testBit i->M.testBit i) /\
      (holdsEnc c e M->Can c ⟨(p':Int) - neg',r'⟩ -> False))(h:(@NCode.casesOn (fun _=>Option Nat) (projEnc s (getEncMC e d)) fun vn vm vr =>
      @Bool.casesOn (fun _=>Option Nat) vn
        (payLoopM e b o n (Nat.shiftRight v b) (Nat.add p (Nat.mul a vm)) k (Nat.add r (Nat.mul a vr)) (Nat.lor f (markF d)))
        (payLoopM e b o n (Nat.shiftRight v b) p (Nat.add k (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) (Nat.lor f (markF d))))=some M) :
    (∀ i,f.testBit i->M.testBit i) /\
    (holdsEnc c e M->Can c ⟨(p:Int) - k,r⟩ -> False):=by
  cases hv:projEnc s (getEncMC e d) with
  | mk vn vm vr =>
    rw [hv] at h
    cases vn with
    | false =>
      have g:=x _ _ _ _ _ h
      constructor
      · intro i hi
        apply g.1
        change (f ||| markF d).testBit i=true
        simp [hi]
      · intro l hc
        have m:holdsEnc c e (mark d):=fun i hi=>l i (g.1 i (by
          change (f ||| markF d).testBit i=true;rw [markF_eq];simp [hi]))
        have q:seenEnc c (getEncMC e d):=by rw [getEncMC_eq];exact obtain_one_enc w d m
        have t:=projEnc_sound q s
        have j:=@combine_ncode c p k r a (projEnc s (getEncMC e d)) hc t
        rw [hv] at j
        exact g.2 l (j.1 rfl)
    | true =>
      have g:=x _ _ _ _ _ h
      constructor
      · intro i hi
        apply g.1
        change (f ||| markF d).testBit i=true
        simp [hi]
      · intro l hc
        have m:holdsEnc c e (mark d):=fun i hi=>l i (g.1 i (by
          change (f ||| markF d).testBit i=true;rw [markF_eq];simp [hi]))
        have q:seenEnc c (getEncMC e d):=by rw [getEncMC_eq];exact obtain_one_enc w d m
        have t:=projEnc_sound q s
        have j:=@combine_ncode c p k r a (projEnc s (getEncMC e d)) hc t
        rw [hv] at j
        exact g.2 l (j.2 rfl)
lemma payLoopM_sound{c:Context}{d:RArray EncF}(e:presentEnc c d)(b a:Nat) :
  ∀ (n rem p neg r acc M:Nat),
   payLoopM d b a n rem p neg r acc=some M ->
   (∀ i,acc.testBit i->M.testBit i) /\
   (holdsEnc c d M->Can c ⟨(p:Int) - neg,r⟩ -> False)
 | 0,_,p,neg,r,acc,M,h=>by
  change (@Bool.casesOn (fun _=>Option Nat) (overNat p neg r) none (some acc))=some M at h
  cases ho:overNat p neg r with
  | false=>rw [ho] at h;exact nomatch h
  | true =>
   rw [ho] at h;have f:acc=M:=Option.some.inj h;subst f;exact ⟨fun _ hi=>hi,fun _ hc=>overNat_sound hc ho⟩
 | n + 1,rem,p,neg,r,acc,M,h=>by
  rw [payLoopM_succ] at h
  exact payStepM_sound e b a n rem p neg r acc M _ _ _
   (fun rem' p' neg' r' acc'=>payLoopM_sound e b a n rem' p' neg' r' acc' M) h
lemma checkReqM_sound{c:Context}{a:RArray EncF}(d:presentEnc c a) :
    ∀ (p:Proof)(M:Nat),checkReqM a p=some M->holdsEnc c a M->False
  | .sum b n k,M,h,hM =>
    (payLoopM_sound d b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0 M h).2 hM (zero_ok c)
  | .c h1 k1,M,h,hM=>by
    unfold checkReqM at h;exact (payLoopM_sound d _ _ _ _ 0 0 0 0 M h).2 hM (zero_ok c)
  | .step i l r,M,h,hM=>by
    change (@Option.casesOn Nat (fun _=>Option Nat) (checkReqM a l) none fun ml =>
      @Option.casesOn Nat (fun _=>Option Nat) (checkReqM a r) none fun mr =>
        let f:=nodeF i
        some (Nat.lor (markF f) (Nat.lor (eraseF ml (Nat.add f 128)) (eraseF mr (Nat.add f 256)))))=some M at h
    cases hl:checkReqM a l with
    | none=>rw [hl] at h;exact nomatch h
    | some ml =>
      rw [hl] at h
      cases hr:checkReqM a r with
      | none=>rw [hr] at h;exact nomatch h
      | some mr =>
        rw [hr] at h;have g:=Option.some.inj h;subst g
        have e:holdsEnc c a (mark (node i) ||| (erase ml (node i + 128) ||| erase mr (node i + 256))):=by
          intro j hj;apply hM j;change (markF (nodeF i) ||| (eraseF ml (nodeF i + 128) ||| eraseF mr (nodeF i + 256))).testBit j=true
          rw [markF_eq,eraseF_eq,eraseF_eq,nodeF_eq];exact hj
        have q:holdsEnc c a (mark (node i)):=fun j hj=>e j (by simp [hj])
        have m:holdsEnc c a (erase ml (node i + 128)):=fun j hj=>e j (by simp [hj])
        have o:holdsEnc c a (erase mr (node i + 256)):=fun j hj=>e j (by simp [hj])
        exact (choose_one_enc i (obtain_one_enc d _ q)).elim
          (fun t=>checkReqM_sound d l ml hl (restoreEnc m t))
          (fun t=>checkReqM_sound d r mr hr (restoreEnc o t))
lemma sumFalse(c:Context)(t:RArray Formula)(p:Proof)(h:present c t)(a:checkFast t p):False:=by
  unfold checkFast checkFastAux at a
  cases hm:checkReqM (encTree t) p with
  | none=>rw [hm] at a;exact nomatch a
  | some M =>
   rw [hm] at a;have h0:M=0:=Nat.beq_eq.mp a;subst h0;exact checkReqM_sound (encTree_present h) p 0 hm (fun _ hi=>by simp at hi)
end ProximityPrize.SubmissionBinaryLower.IntSum67.M71

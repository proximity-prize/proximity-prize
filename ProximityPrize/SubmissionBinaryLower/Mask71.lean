import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
open Int.Internal.Linear
open Lean (RArray)

def right (u:Lh):Nat→Lh
 | 0=>u
 | n+1=>pick true (right u n)
def get (g:AZV) (i:Nat):Lh:=
 let j:=i/128
 let u:=right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u

def Ya (i:Nat):Nat:=bif Nat.ble 128 i then 1<<< i else 0
def erase (x i:Nat):Nat:=x ^^^ (x &&& (1<<< i))
def LW (c:Context) (g:AZV) (x:Nat):Prop:=
 ∀ i,x.testBit i→seen c (get g i)

variable {c:Context} {g:AZV} {x y:Nat}
theorem union (h:LW c g (x ||| y)):LW c g x∧LW c g y:=
 ⟨fun i e=>h i (by simp [e]),fun i e=>h i (by simp [e])⟩

theorem restore {i:Nat} (h:LW c g (erase x i)) (s:seen c (get g i)):
 LW c g x:=by
 intro j hj
 by_cases e:i=j
 · exact e ▸ s
 apply h
 have hi:(1<<< i:Nat).testBit j=false:=by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase,hi,hj]

theorem LHc (a:known c g) (i:Nat) (h:LW c g (Ya i)):
 seen c (get g i):=by
 by_cases b:128≤ i
 · apply h
   simp [Ya,b,Nat.shiftLeft_eq]
 have u:i/128=0:=by omega
 have v:i % 128=i:=by omega
 simpa [get,u,v,right] using a i

def node (i:Nat):=(i%128)+256*(i/128)
theorem OdU (i:Nat) (s:seen c (get g (node i))):
 seen c (get g (node i+128))∨seen c (get g (node i+256)):=by
 have h₀:node i%128=i%128:=by unfold node;omega
 have ACX:(node i+128)%128=i%128:=by unfold node;omega
 have AM1:(node i+256)%128=i%128:=by unfold node;omega
 have BNz:node i/128=2*(i/128):=by unfold node;omega
 have Dru:(node i+128)/128=2*(i/128)+1:=by unfold node;omega
 have K5:(node i+256)/128=2*(i/128)+2:=by unfold node;omega
 have K6:(2*(i/128)+1)%2=1:=by omega
 have K7:(2*(i/128)+1)/2=i/128:=by omega
 have GqC:(2*(i/128)+2)/2=i/128+1:=by omega
 have K8:(2*(i/128)+2)%2=0:=by omega
 have K9:2*(i/128)%2=0:=by omega
 have L6:2*(i/128)/2=i/128:=by omega
 simp only [get,h₀,ACX,AM1,BNz,Dru,K5,K6,K7,GqC,K8,K9,L6,right] at s ⊢
 change seen c (right (g (i%128)) (i/128)) at s
 change seen c (pick false (right (g (i%128)) (i/128)))∨
    seen c (pick true (right (g (i%128)) (i/128)))
 generalize right (g (i%128)) (i/128)=u at*
 cases u<;>simp [pick,seen] at* <;>exact s

def addr (z:Nat):Nat:=z/2 % 2048
def item (g:AZV) (b z:Nat):Code:=
 mul (Int.ofNat ((z % (1<<<b))/4096))
   (row (project (Nat.beq (z%2) 1) (get g (addr z))))
noncomputable def Ba7 (g:AZV) (b n k:Nat):Code:=
 Nat.rec (motive:=fun _=>Code) (atom 0)
  (fun i acc=>inc (item g b (k>>>(i*b))) acc) n
def BEI (b n k:Nat):Nat:=
 Nat.rec (motive:=fun _=>Nat) 0
  (fun i acc=>Ya (addr (k>>>(i*b))) ||| acc) n

theorem Lcx (a:known c g) (b n k:Nat) (h:LW c g (BEI b n k)):
 Can c (Ba7 g b n k):=by
 induction n with
 | zero=>exact BDq _
 | succ n ih=>
   change LW c g (Ya (addr (k>>>(n*b))) ||| BEI b n k) at h
   obtain ⟨u,v⟩:=union h
   change Can c (inc (item g b (k>>>(n*b))) (Ba7 g b n k))
   exact combine _ (extract (LHc a _ u) _) (ih v)
def required:Proof→Nat
 | .step i p q=>Ya (node i) ||| (erase (required p) (node i+128) ||| erase (required q) (node i+256))
 | .sum b n k=>BEI b n k
 | .c h k=>BEI (11+(h>>>17)+1) (h % 128) (GBf 11 h k)
noncomputable def check (g:AZV):Proof→Bool
 | .step _ p q=>check g p && check g q
 | .sum b n k=>over (Ba7 g b n k)
 | .c h k=>over (Ba7 g (11+(h>>>17)+1) (h % 128) (GBf 11 h k))
theorem no (a:known c g) (p:Proof) (h:LW c g (required p)) (ok:check g p):False:=by
 induction p with
 | sum b n k=>exact AKg (Lcx a b n k h) ok
 | c h0 k0=>exact AKg (Lcx a _ _ _ h) ok
 | step i p q hp hq=>
   rw [check,Bool.and_eq_true] at ok
   rw [required] at h
   obtain ⟨u,v⟩:=union h
   obtain ⟨l,r⟩:=union v
   exact (OdU i (LHc a _ u)).elim
    (fun t=>hp (restore l t) ok.1) (fun t=>hq (restore r t) ok.2)

/--Fast single-pass pre-encoded `Mask71` checker (pure `Nat`,pure recursors,zero `brecOn`). -/
noncomputable def HUu (u:AA2) (n:Nat):AA2:=
  @Nat.rec (fun _=>AA2) u (fun _ ih=>A4v true ih) n

noncomputable def D1J (et:RArray AA2) (i:Nat):AA2:=
  let j:=Nat.shiftRight i 7
  let u:=HUu (Biw et (Nat.land i 127)) (Nat.shiftRight j 1)
  @Bool.casesOn (fun _=>AA2) (Nat.beq (Nat.land j 1) 0) (A4v false u) u

noncomputable def EWy (et:RArray AA2) (i:Nat):AA2:=
  @Nat.casesOn (fun _=>AA2) i (D1J et 0) (fun j=>D1J et (Nat.succ j))

noncomputable def Dbu (i:Nat):Nat:=
  @Bool.casesOn (fun _=>Nat) (Nat.ble 128 i) 0 (Nat.shiftLeft 1 i)

noncomputable def FHi (x i:Nat):Nat:=
  Nat.xor x (Nat.land x (Nat.shiftLeft 1 i))

noncomputable def FKq (i:Nat):Nat:=
  Nat.add (Nat.land i 127) (Nat.shiftLeft (Nat.shiftRight i 7) 8)

noncomputable def EXI (et:RArray AA2) (b mask n:Nat):
    Nat→Nat→Nat→Nat→Nat→Option Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat→Option Nat)
    (fun _ p neg r acc=>
      @Bool.casesOn (fun _=>Option Nat) (Bjq p neg r) none (some acc))
    (fun _ ih rem p neg r acc=>
      let a:=Nat.shiftRight (Nat.land rem mask) 12
      let s:=Nat.beq (Nat.land rem 1) 1
      let ad:=Nat.land (Nat.shiftRight rem 1) 2047
      let K2:=Nat.lor acc (Dbu ad)
      @AKO.casesOn (fun _=>Option Nat) (BSD s (EWy et ad)) fun vn vm vr=>
        @Bool.casesOn (fun _=>Option Nat) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) K2)
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) K2))
    n

noncomputable def Epy (et:RArray AA2) (p:Proof):Option Nat:=
  @Proof.rec (fun _=>Option Nat)
    (fun i _ _ ihl ihr=>
      @Option.casesOn Nat (fun _=>Option Nat) ihl none fun ml=>
        @Option.casesOn Nat (fun _=>Option Nat) ihr none fun mr=>
          let ni:=FKq i
          some (Nat.lor (Dbu ni) (Nat.lor (FHi ml (Nat.add ni 128)) (FHi mr (Nat.add ni 256)))))
    (fun b n k=>EXI et b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0)
    (fun h k=>let b:=Nat.add (Nat.add 11 (Nat.shiftRight h 17)) 1;EXI et b (Nat.sub (Nat.shiftLeft 1 b) 1) (Nat.land h 127) (GBf 11 h k) 0 0 0 0)
    p

noncomputable def LFc (et:RArray AA2) (p:Proof):Bool:=
  @Option.casesOn Nat (fun _=>Bool) (Epy et p) false (fun m=>Nat.beq m 0)

noncomputable def LIL (t:RArray Lh) (p:Proof):Bool:=
  LFc (CCx t) p

def DaD (c:Context) (et:RArray AA2) (x:Nat):Prop:=
  ∀ i,x.testBit i→Ae3 c (D1J et i)

theorem IfC (i:Nat):Dbu i=Ya i:=by
  unfold Dbu Ya
  cases Nat.ble 128 i<;>rfl

theorem LIX (x i:Nat):FHi x i=erase x i:=rfl

theorem On8 (i:Nat):FKq i=node i:=by
  unfold FKq node
  change (i &&& 127)+((i>>>7)<<<8)=i % 128+256*(i/128)
  have h1:i &&& 127=i % 128:=by
    have:=Nat.and_two_pow_sub_one_eq_mod i 7
    simpa using this
  have h2:i>>>7=i/128:=by rw [Nat.shiftRight_eq_div_pow]
  have h3:(i/128)<<<8=256*(i/128):=by rw [Nat.shiftLeft_eq];ring
  rw [h1,h2,h3]

theorem LFx (et:RArray AA2) (i:Nat):EWy et i=D1J et i:=by
  cases i<;>rfl

theorem LHn {c:Context} {et:RArray AA2} {x i:Nat}
    (h:DaD c et (erase x i)) (s:Ae3 c (D1J et i)):DaD c et x:=by
  intro j hj
  by_cases e:i=j
  · exact e ▸ s
  apply h
  have hi:(1<<< i:Nat).testBit j=false:=by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
  simp [erase,hi,hj]

theorem IaD {c:Context} {et:RArray AA2} (a:Ad5 c et) (i:Nat)
    (h:DaD c et (Ya i)):Ae3 c (D1J et i):=by
  by_cases b:128≤ i
  · apply h
    simp [Ya,b,Nat.shiftLeft_eq]
  have hj:Nat.shiftRight i 7=0:=by
    change i>>>7=0;rw [Nat.shiftRight_eq_div_pow];omega
  unfold D1J
  rw [hj]
  exact CWN a _

theorem ONG {c:Context} {et:RArray AA2} (i:Nat)
    (s:Ae3 c (D1J et (node i))):
    Ae3 c (D1J et (node i+128))∨Ae3 c (D1J et (node i+256)):=by
  have K3:∀ m:Nat,Nat.land m 127=m % 128:=fun m=>by
    change m &&& 127=m % 128;simpa using Nat.and_two_pow_sub_one_eq_mod m 7
  have K4:∀ m:Nat,Nat.land m 1=m % 2:=fun m=>by
    change m &&& 1=m % 2;simpa using Nat.and_two_pow_sub_one_eq_mod m 1
  have L5:∀ m:Nat,Nat.shiftRight m 7=m/128:=fun m=>by
    change m>>>7=m/128;rw [Nat.shiftRight_eq_div_pow]
  have Kj:∀ m:Nat,Nat.shiftRight m 1=m/2:=fun m=>by
    change m>>>1=m/2;rw [Nat.shiftRight_eq_div_pow]
  have h0:node i % 128=i % 128:=by unfold node;omega
  have h1:(node i+128) % 128=i % 128:=by unfold node;omega
  have h2:(node i+256) % 128=i % 128:=by unfold node;omega
  have h3:node i/128=2*(i/128):=by unfold node;omega
  have h4:(node i+128)/128=2*(i/128)+1:=by unfold node;omega
  have h5:(node i+256)/128=2*(i/128)+2:=by unfold node;omega
  have h6:(2*(i/128)+1) % 2=1:=by omega
  have h7:(2*(i/128)+1)/2=i/128:=by omega
  have h8:(2*(i/128)+2)/2=i/128+1:=by omega
  have h9:(2*(i/128)+2) % 2=0:=by omega
  have ha:(2*(i/128)) % 2=0:=by omega
  have hb:(2*(i/128))/2=i/128:=by omega
  unfold D1J at s ⊢
  simp only [K3,K4,L5,Kj,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ha,hb] at s ⊢
  change Ae3 c (HUu (Biw et (i % 128)) (i/128)) at s
  change Ae3 c (A4v false (HUu (Biw et (i % 128)) (i/128)))∨
    Ae3 c (A4v true (HUu (Biw et (i % 128)) (i/128)))
  exact DO7 s

theorem OR9 (et:RArray AA2) (b mask n rem p neg r acc:Nat):
    EXI et b mask (n+1) rem p neg r acc=
      let a:=Nat.shiftRight (Nat.land rem mask) 12
      let s:=Nat.beq (Nat.land rem 1) 1
      let ad:=Nat.land (Nat.shiftRight rem 1) 2047
      let K2:=Nat.lor acc (Dbu ad)
      @AKO.casesOn (fun _=>Option Nat) (BSD s (EWy et ad)) (fun vn vm vr=>
        @Bool.casesOn (fun _=>Option Nat) vn
          (EXI et b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) K2)
          (EXI et b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) K2)):=rfl

theorem ONX {c:Context} {et:RArray AA2} (ha:Ad5 c et)
    (b mask n rem p neg r acc M a ad:Nat) (s:Bool)
    (ih:∀ (BMy p' neg' r' K2:Nat),
      EXI et b mask n BMy p' neg' r' K2=some M→
      (∀ i,K2.testBit i→M.testBit i)∧
      (DaD c et M→Can c ⟨(p':Int) -neg',r'⟩→False))
    (h:(@AKO.casesOn (fun _=>Option Nat) (BSD s (EWy et ad)) fun vn vm vr=>
      @Bool.casesOn (fun _=>Option Nat) vn
        (EXI et b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) (Nat.lor acc (Dbu ad)))
        (EXI et b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) (Nat.lor acc (Dbu ad))))=some M):
    (∀ i,acc.testBit i→M.testBit i)∧
    (DaD c et M→Can c ⟨(p:Int) -neg,r⟩→False):=by
  cases hv:BSD s (EWy et ad) with
  | mk vn vm vr=>
    rw [hv] at h
    cases vn with
    | false=>
      have hih:=ih _ _ _ _ _ h
      constructor
      · intro i hi
        apply hih.1
        change (acc ||| Dbu ad).testBit i=true
        simp [hi]
      · intro hM hc
        have D22:DaD c et (Ya ad):=fun i hi=>hM i (hih.1 i (by
          change (acc ||| Dbu ad).testBit i=true;rw [IfC];simp [hi]))
        have hef:Ae3 c (EWy et ad):=by rw [LFx];exact IaD ha ad D22
        have hp:=DO8 hef s
        have AZ0:=@Cwp c p neg r a (BSD s (EWy et ad)) hc hp
        rw [hv] at AZ0
        exact hih.2 hM (AZ0.1 rfl)
    | true=>
      have hih:=ih _ _ _ _ _ h
      constructor
      · intro i hi
        apply hih.1
        change (acc ||| Dbu ad).testBit i=true
        simp [hi]
      · intro hM hc
        have D22:DaD c et (Ya ad):=fun i hi=>hM i (hih.1 i (by
          change (acc ||| Dbu ad).testBit i=true;rw [IfC];simp [hi]))
        have hef:Ae3 c (EWy et ad):=by rw [LFx];exact IaD ha ad D22
        have hp:=DO8 hef s
        have AZ0:=@Cwp c p neg r a (BSD s (EWy et ad)) hc hp
        rw [hv] at AZ0
        exact hih.2 hM (AZ0.2 rfl)

theorem IaG {c:Context} {et:RArray AA2} (ha:Ad5 c et) (b mask:Nat):
    ∀ (n rem p neg r acc M:Nat),
      EXI et b mask n rem p neg r acc=some M→
      (∀ i,acc.testBit i→M.testBit i)∧
      (DaD c et M→Can c ⟨(p:Int) -neg,r⟩→False)
  | 0,_,p,neg,r,acc,M,h=>by
    change (@Bool.casesOn (fun _=>Option Nat) (Bjq p neg r) none (some acc))=some M at h
    cases ho:Bjq p neg r with
    | false=>rw [ho] at h;exact nomatch h
    | true=>
      rw [ho] at h
      have hM:acc=M:=Option.some.inj h
      subst hM
      exact ⟨fun _ hi=>hi,fun _ hc=>CcW hc ho⟩
  | n+1,rem,p,neg,r,acc,M,h=>by
    rw [OR9] at h
    exact ONX ha b mask n rem p neg r acc M _ _ _
      (fun BMy p' neg' r' K2=>IaG ha b mask n BMy p' neg' r' K2 M) h

theorem IZm {c:Context} {et:RArray AA2} (ha:Ad5 c et):
    ∀ (p:Proof) (M:Nat),Epy et p=some M→DaD c et M→False
  | .sum b n k,M,h,hM=>
    (IaG ha b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0 M h).2 hM (BDq c)
  | .c h1 k1,M,h,hM=>by
    unfold Epy at h
    exact (IaG ha _ _ _ _ 0 0 0 0 M h).2 hM (BDq c)
  | .step i l r,M,h,hM=>by
    change (@Option.casesOn Nat (fun _=>Option Nat) (Epy et l) none fun ml=>
      @Option.casesOn Nat (fun _=>Option Nat) (Epy et r) none fun mr=>
        let ni:=FKq i
        some (Nat.lor (Dbu ni) (Nat.lor (FHi ml (Nat.add ni 128)) (FHi mr (Nat.add ni 256)))))=some M at h
    cases hl:Epy et l with
    | none=>rw [hl] at h;exact nomatch h
    | some ml=>
      rw [hl] at h
      cases hr:Epy et r with
      | none=>rw [hr] at h;exact nomatch h
      | some mr=>
        rw [hr] at h
        have hEq:=Option.some.inj h
        subst hEq
        have hM':DaD c et (Ya (node i) ||| (erase ml (node i+128) ||| erase mr (node i+256))):=by
          intro j hj
          apply hM j
          change (Dbu (FKq i) ||| (FHi ml (FKq i+128) ||| FHi mr (FKq i+256))).testBit j=true
          rw [IfC,LIX,LIX,On8]
          exact hj
        have hU:DaD c et (Ya (node i)):=fun j hj=>hM' j (by simp [hj])
        have hL:DaD c et (erase ml (node i+128)):=fun j hj=>hM' j (by simp [hj])
        have hR:DaD c et (erase mr (node i+256)):=fun j hj=>hM' j (by simp [hj])
        exact (ONG i (IaD ha _ hU)).elim
          (fun t=>IZm ha l ml hl (LHn hL t))
          (fun t=>IZm ha r mr hr (LHn hR t))

theorem WO (c:Context) (t:RArray Lh) (p:Proof)
 (h:present c t) (cert:LIL t p):False:=by
  unfold LIL LFc at cert
  cases hm:Epy (CCx t) p with
  | none=>rw [hm] at cert;exact nomatch cert
  | some M=>
    rw [hm] at cert
    have h0:M=0:=Nat.beq_eq.mp cert
    subst h0
    exact IZm (CCe h) p 0 hm (fun _ hi=>by simp at hi)
end ProximityPrize.SubmissionBinaryLower.IntSum67.M71

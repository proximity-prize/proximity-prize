import ProximityPrize.SubmissionBinaryLower.SquareLarge67
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ udR
open ucF (MG)
open udH (AOD udb)
open uld (BW8 FWl)
open ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda
open udj (regular three)
open ueK (yY)
open ubx (Tg)
open udD (VJ)
open ucg (count)
open ucu (VF)
open ueS uzs
open scoped BigOperators Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
structure DQK {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) where
  Bmv:Finset I
  S1:Finset I
  S2:Finset I
  S4:Finset I
  S14:Finset I
  EzO:Bmv=S2 ∪ S14
  Ikr:Bmv.card=S2.card+S14.card
  IeD:S14.card=S1.card+S4.card
  Ifa:∀ {i},i∈S14 ->i ∉ S4 ->i∈S1
  FpC:∀ {i},i∈S2 ->f.k i=2/\ yN (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
  FnT:∀ {i},i∈S14 ->f.k i=1
  Ine:∀ {i},i∈S1 ->yN (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
  Ing:∀ {i},i∈S4 ->yN (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
  Iyk:∀ {H},UT q f.F<=H ->∀ i∈S1,
    ∃ L:AEG K,L ≠ 0/\ Bounds L 0 3 H/\
    (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K) ^ 1*L
  Iyl:∀ {H},UT q f.F<=H ->∀ i∈S2,
    ∃ r:ℕ,r<=5/\ ∃ L:AEG K,L ≠ 0/\ Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K) ^ r*L
  Iym:∀ {H},UT q f.F<=H ->∀ i∈S4,
    ∃ L:AEG K,L ≠ 0/\ Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K) ^ 1*L
structure SG where
  b:ℕ
  s:ℕ
  r:ℕ
  t:ℕ
  f:ℕ
  J:ℕ
  CZy:ℕ
  pWt:ℕ
  BSu:ℕ
  aux1:ℕ
  CHI:ℕ
  CHX:ℕ
  ALl:ℕ
  C6N:ℕ
  EYM:ℕ
  r4K:ℤ
  q1:AQc
  q2:AQc
  mS0:ℕ
  mS1:ℕ
  mS2:ℕ
  mS3:ℕ
  mS4:ℕ
  mS5:ℕ
  mS6:ℕ
  mS7:ℕ
  mC0:ℕ
  mC1:ℕ
  mC2:ℕ
  mC3:ℕ
  mC4:ℕ
  mC5:ℕ
  mC6:ℕ
  mC7:ℕ
  tV:ℕ
  oH:ℕ
  BtM:ℕ
  BtG:ℕ
  BeI:ℕ
  BeA:ℕ
  Cyj:ℕ
  Cyc:ℕ
  AsP:ℕ
  AsO:ℕ
  Efz:ℕ
  Eft:ℕ
  DF1:ℕ
  DFm:ℕ
  DF2:ℕ
  DFn:ℕ
  DF3:ℕ
  DFo:ℕ
  A7T:ℕ
  A7S:ℕ
  B5X:ℕ
  B5Q:ℕ
  BdL:ℕ
  BdJ:ℕ
def SG.usQ (c:SG) (q:ℕ):AQc:=if q=1 then c.q1 else c.q2
def SG.AZz (c:SG) (q:ℕ):ℕ:=c.aux1*q
def SG.Bci (c:SG) (q:ℕ):ℕ:=c.CHI*q
def SG.BYl (c:SG) (q:ℕ):ℕ:=c.CHX*q
def SG.ufrV (c:SG):ℤ:=(c.f:ℤ)*(c.s+c.f)
def SG.uf7V (c:SG):ℤ:=
  let s:ℤ:=c.s;let J:ℤ:=c.J;let f:ℤ:=c.f
  ((s+1)*(J+s+1)*f*6+
   (2*(J+s+1)+8*(s+1))*(f*(f -1))*3+
   16*(f*(f -1)*(2*f -1)))/6
def SG.uzaV (c:SG):ℤ:=
  let s:ℤ:=c.s;let J:ℤ:=c.J;let f:ℤ:=c.f
  ((s+1)*(J+s+1)*f*6+
   (2*(J+s+1)+6*(s+1))*(f*(f -1))*3+
   12*(f*(f -1)*(2*f -1)))/6
def SG.AWV (c:SG) (nReg ADw nFinite:ℕ):ℕ:=
  2*(c.b*ACO+(c.r*nReg+c.t*ADw)+c.f*nFinite) -1
noncomputable def SG.ABd (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (F:DQK f) (i:I) (D1n:Bool:=true):ℕ:=
  c.b+(if i∈regular f then c.r else 0)+(if i∈three f then c.t else 0)+(if i∈F.Bmv then c.f else 0)
noncomputable def SG.ATl (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (F:DQK f) (i:I) (D1n:Bool:=true):ℕ:=
  (if i∈regular f then c.r else 0)+(if i∈F.Bmv then c.f else 0)
noncomputable def SG.W (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (F:DQK f) (D1n:Bool:=true):ℕ:=
  c.AWV (regular f).card (three f).card F.Bmv.card
abbrev Ayx (LG AyX Ata:ℕ):=Fin LG ⊕ Fin AyX ⊕ Fin Ata
def ui7 {LG AyX Ata:ℕ}:Ayx LG AyX Ata ->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def SG.CLv (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (F:DQK f) (d:K[X][X])
    (s J T H:ℕ) (marks:Bool:=true):Prop:=
  (∑ i,Fintype.card (sS (c.ABd f F i marks) s q T))+
   (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) s c.r J q (T+s*H))+
   Fintype.card (ud2 (Ayx F.S1.card F.S2.card F.S4.card) s (J+s) T H (fun _=>c.f))+
   Fintype.card (AJh wY (c.W f F marks -f.WF) (s -1) q (T -UT q f.F) (J -4) d.natDegree (AND d))<
  Fintype.card (AJh wY (c.W f F marks) s q T J d.natDegree (AND d))+
   (∑ i,Fintype.card (sS (c.ABd f F i marks -f.k i) (s -1) q (T -H)))+
   Fintype.card (ud7 (Ayx F.S1.card F.S2.card F.S4.card) s (J+s) T H (fun _=>c.f) ui7)
def SG.AYk (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (F:DQK f) (d:K[X][X]) (marks:Bool:=true):Prop:=
  c.CLv f F d c.s c.J (c.AZz q) (UT q f.F) marks
def SG.AMd (c:SG) (q T H m k:ℕ):ℤ:=
  (Qc m c.s:ℤ)*(T+1) -q*Sv m c.s -
   ((Qc (m -k) (c.s -1):ℤ)*((T:ℤ) -H+1) -q*Sv (m -k) (c.s -1))
def SG.pcVal (rkS lmS rkC lmC:ℕ) (q T H:ℤ):ℤ:=
  (rkS:ℤ)*(T+1) -q*lmS -((rkC:ℤ)*(T -H+1) -q*lmC)
def SG.AA7 (c:SG) (n₀ LG Lc E f:ℤ):ℤ:=
  (2*(c.b*ACO+c.r*2097152) -1:ℕ) -2*(c.r:ℤ)*(n₀+LG+E)+
   (2*(c.t:ℤ) -2*c.r)*Lc+2*(c.f:ℤ)*f
def SG.AgX (c:SG) (q h:ℕ) (W MW:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  (W+1)*((T+1)*c.mS0 -q*c.mS1 -h*c.mS2) -
   (T+1)*c.mS3+q*c.mS4+h*c.mS5 -
   MW*((T+1)*c.mS2 -q*c.mS6 -h*c.mS7)
def SG.AgV (c:SG) (q H h:ℕ) (W WF MW:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  (W -WF+2)*((T -H+1)*c.mC0 -q*c.mC1 -h*c.mC2) -
   (T -H+1)*c.mC3+q*c.mC4+h*c.mC5 -
   MW*((T -H+1)*c.mC2 -q*c.mC6 -h*c.mC7)
def SG.affineDebtVal (c:SG) (q H:ℕ) (n₀ LG Lc nReg f Ts:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  let pcC:=SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H
  let pcA:=SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H
  let pc0:=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H
  let pc3:=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q T H
  let pcR:=SG.pcVal c.DF1 c.DFm c.Efz c.Eft q T H
  let FV9:=SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H
  2097152*pcC+n₀*(pc0 -pcC)+LG*(pcA -pcC)+
   Lc*(pc3 -pcC)+nReg*(pcR -pcC)+f*(FV9 -pcA)+
   nReg*((c.tV:ℤ)*(T+c.s*H+1) -c.oH*q)+
   f*(3*c.ufrV*(T+1)+c.uf7V*H) -Ts*(c.r4K*(T+1))
def SG.ACW (c:SG) (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
  let W:=c.AA7 n₀ LG Lc E f
  c.AgX q h W MW -c.AgV q H h W (t+5242874) MW -
   2*c.affineDebtVal q H n₀ LG Lc (2097152 -n₀ -LG -Lc -E) f Ts
def SG.AVA (c:SG) (q:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):Prop:=
  (1048575*((c.J:ℤ)+c.s)+c.s*MW<=c.AA7 n₀ LG Lc E f)/\
  (1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW<=c.AA7 n₀ LG Lc E f -(t+5242874))/\
  0<c.ACW q (5*q) 0 t n₀ LG Lc E f Ts MW/\
  0<c.ACW q (42*q) 0 t n₀ LG Lc E f Ts MW/\
  0<c.ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW
def SG.rmCoeffs (c:SG) (q H h:ℕ):ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ:=
  let T:ℤ:=c.aux1*q
  let sA:ℤ:=(T+1)*c.mS0 -q*c.mS1 -h*c.mS2
  let sB:ℤ:= -((T+1)*c.mS3)+q*c.mS4+h*c.mS5
  let EOX:ℤ:= -((T+1)*c.mS2 -q*c.mS6 -h*c.mS7)
  let cA:ℤ:=(T -H+1)*c.mC0 -q*c.mC1 -h*c.mC2
  let cB:ℤ:= -((T -H+1)*c.mC3)+q*c.mC4+h*c.mC5
  let ELw:ℤ:= -((T -H+1)*c.mC2 -q*c.mC6 -h*c.mC7)
  let w0:ℤ:=(2*(c.b*ACO+c.r*2097152) -1:ℕ)
  let wR:ℤ:= -(2*(c.r:ℤ))
  let w3:ℤ:=2*(c.t:ℤ) -2*c.r
  let wF:ℤ:=2*(c.f:ℤ)
  let dA:ℤ:=sA -cA
  let pcC:=SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H
  let pcA:=SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H
  let pc0:=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H
  let pc3:=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q T H
  let pcR:=SG.pcVal c.DF1 c.DFm c.Efz c.Eft q T H
  let FV9:=SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H
  let C2d:ℤ:=(pcR -pcC)+((c.tV:ℤ)*(T+c.s*H+1) -c.oH*q)
  let fK:ℤ:=(FV9 -pcA)+(3*c.ufrV*(T+1)+c.uf7V*H)
  let Kj:ℤ:= -(c.r4K*(T+1))
  let kC:=sA+sB -cA*(2 -5242874) -cB+dA*w0 -2*(2097152*pcC+2097152*C2d)
  let kT:=cA
  let kN0:=dA*wR -2*((pc0 -pcC) -C2d)
  let kN1:=dA*wR -2*((pcA -pcC) -C2d)
  let kN3:=dA*w3 -2*((pc3 -pcC) -C2d)
  let kE:=dA*wR -2*(-C2d)
  let kF:=dA*wF -2*fK
  let kR4:= -(2*Kj)
  let Cfo:=EOX -ELw
  (kC,kT,kN0,kN1,kN3,kE,kF,kR4,Cfo)
theorem GRO (c:SG) (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):
    let v:=c.rmCoeffs q H h
    c.ACW q H h t n₀ LG Lc E f Ts MW=
      v.1+v.2.1*t+v.2.2.1*n₀+v.2.2.2.1*LG+v.2.2.2.2.1*Lc+
      v.2.2.2.2.2.1*E+v.2.2.2.2.2.2.1*f+v.2.2.2.2.2.2.2.1*Ts+v.2.2.2.2.2.2.2.2*MW:=by
  dsimp only [SG.ACW,SG.AgX,SG.AgV,SG.affineDebtVal,SG.AA7,SG.rmCoeffs]
  ring
def SG.checkRM (c:SG) (q H h:ℕ) (kC kT k0 k1 k3 kE kF kR Cfo:ℤ):Bool:=
  let v:=c.rmCoeffs q H h
  v.1==kC && v.2.1==kT && v.2.2.1==k0 && v.2.2.2.1==k1 && v.2.2.2.2.1==k3 &&
  v.2.2.2.2.2.1==kE && v.2.2.2.2.2.2.1==kF && v.2.2.2.2.2.2.2.1==kR && v.2.2.2.2.2.2.2.2==Cfo
theorem UH {c:SG} {q H h:ℕ} {kC kT k0 k1 k3 kE kF kR Cfo:ℤ}
    (AM9:c.checkRM q H h kC kT k0 k1 k3 kE kF kR Cfo=true)
    (t n₀ LG Lc E f Ts MW:ℤ):
    c.ACW q H h t n₀ LG Lc E f Ts MW=
      kC+kT*t+k0*n₀+k1*LG+k3*Lc+kE*E+kF*f+kR*Ts+Cfo*MW:=by
  unfold SG.checkRM at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=AM9
  have heq:=GRO c q H h t n₀ LG Lc E f Ts MW
  dsimp only at heq
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9] at heq
  exact heq
def SG.awCoeffs (c:SG):ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ:=
  let w0:ℤ:=(2*(c.b*ACO+c.r*2097152) -1:ℕ)
  (1048575*((c.J:ℤ)+c.s),c.s,1048575*((c.J:ℤ)+c.s -5),(c.s:ℤ) -1,
   w0, -(2*(c.r:ℤ)),2*(c.t:ℤ) -2*c.r,2*(c.f:ℤ))
def SG.checkAW (c:SG) (l1 s1 l2 s2 w0 wR w3 wF:ℤ):Bool:=
  let v:=c.awCoeffs
  v.1==l1 && v.2.1==s1 && v.2.2.1==l2 && v.2.2.2.1==s2 &&
  v.2.2.2.2.1==w0 && v.2.2.2.2.2.1==wR && v.2.2.2.2.2.2.1==w3 && v.2.2.2.2.2.2.2==wF
theorem AVy {c:SG} {l1 s1 l2 s2 w0 wR w3 wF:ℤ}
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wF=true) {n₀ LG Lc E f MW:ℤ}
    (h:l1+s1*MW<=w0+wR*(n₀+LG+E)+w3*Lc+wF*f):
    1048575*((c.J:ℤ)+c.s)+c.s*MW<=c.AA7 n₀ LG Lc E f:=by
  unfold SG.checkAW at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩:=AM9
  have h1':1048575*((c.J:ℤ)+c.s)+c.s*MW -c.AA7 n₀ LG Lc E f=
      c.awCoeffs.1+c.awCoeffs.2.1*MW -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+LG+E)+
       c.awCoeffs.2.2.2.2.2.2.1*Lc+c.awCoeffs.2.2.2.2.2.2.2*f):=by
    dsimp only [SG.awCoeffs,SG.AA7];ring
  rw [h1,h2,h5,h6,h7,h8] at h1';linarith
theorem AVz {c:SG} {l1 s1 l2 s2 w0 wR w3 wF:ℤ}
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wF=true) {t n₀ LG Lc E f MW:ℤ}
    (h:l2+s2*MW<=w0+wR*(n₀+LG+E)+w3*Lc+wF*f -(t+5242874)):
    1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW<=c.AA7 n₀ LG Lc E f -(t+5242874):=by
  unfold SG.checkAW at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩:=AM9
  have h1':1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW -(c.AA7 n₀ LG Lc E f -(t+5242874))=
      c.awCoeffs.2.2.1+c.awCoeffs.2.2.2.1*MW -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+LG+E)+
       c.awCoeffs.2.2.2.2.2.2.1*Lc+c.awCoeffs.2.2.2.2.2.2.2*f -(t+5242874)):=by
    dsimp only [SG.awCoeffs,SG.AA7];ring
  rw [h3,h4,h5,h6,h7,h8] at h1';linarith
def SG.checksOk (c:SG):Bool:=
  decide (1<=c.b/\ 2<=c.s/\ 5<=c.J/\ 5<=c.J+c.s/\
    c.b+c.r+c.t+c.f<=12000/\
    30000<=c.aux1/\ c.aux1+c.s*42<=c.CHI/\
    c.J+43*c.s<=c.aux1/\ c.s+24000<=c.aux1/\ c.J+4*c.s<=c.CZy/\
    2*(c.b+c.r)<=c.J+c.s/\ c.r<=c.b+c.r/\
    2*(c.J+4*c.s)<=c.aux1+1/\
    c.tV=c.r*(c.J+c.s -2*(c.b+c.r)+1)+c.r*(c.r -1)/\
    2*(c.b*ACO+c.t*c.C6N+c.f*c.EYM) -1+c.s*(c.ALl -1048574)<=c.pWt/\
    2097152*42+c.CHX<=5940000000000000000 -500000000 -80000000000000 -4000000000000/\
    (c.CHX<=5940000000000000000 -500000000 -80000000000000 -4000000000000)/\
    (2:ℕ)*(2097152*42+c.CHX)<=2*5940000000000000000 -2*500000000 -160000000000000 -8000000000000/\
    (  let checkUzh (q H:ℕ):Prop:=
       let T:ℤ:=c.aux1*q
       SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
         (c.ufrV*(T+1)+c.uzaV*H)+c.r4K*(T+1)<=
       SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
         (3*c.ufrV*(T+1)+c.uf7V*H)
     checkUzh 1 0/\ checkUzh 1 42/\ checkUzh 2 0/\ checkUzh 2 84)/\
    (2<=c.b/\ 3<=c.b+c.t/\ 2<=c.b+c.f/\ 2<=c.b+c.r))
structure Cert (c:SG) where
  F1x:PU 1048575 c.s c.J (c.s+c.J+1)=![c.mS0,c.mS1,c.mS2,c.mS3,c.mS4,c.mS5,c.mS6,c.mS7]
  F1w:PU 1048575 (c.s -1) (c.J -4) (c.s -1+(c.J -4)+1)=![c.mC0,c.mC1,c.mC2,c.mC3,c.mC4,c.mC5,c.mC6,c.mC7]
  FnG:uhe.A1e c.b c.CZy c.pWt c.BSu 1 (c.Bci 1) (c.BYl 1) c.q1=true
  FnH:uhe.A1e c.b c.CZy c.pWt c.BSu 2 (c.Bci 2) (c.BYl 2) c.q2=true
  EeI:ubo.usd (c.b+c.r) c.s c.r c.J=6*c.oH
  RI:c.checksOk=true
  Gcb:Qc (c.b -2) (c.s -1)=c.BtM/\ Sv (c.b -2) (c.s -1)=c.BtG
  Gca:Qc (c.b -1) (c.s -1)=c.BeI/\ Sv (c.b -1) (c.s -1)=c.BeA
  EH0:Qc c.b (c.s -1)=c.Cyj/\ Sv c.b (c.s -1)=c.Cyc
  CRd:Qc c.b c.s=c.AsP/\ Sv c.b c.s=c.AsO
  Gcc:Qc (c.b+c.r -2) (c.s -1)=c.Efz/\ Sv (c.b+c.r -2) (c.s -1)=c.Eft
  EH1:Qc (c.b+c.r) c.s=c.DF1/\ Sv (c.b+c.r) c.s=c.DFm
  EH2:Qc (c.b+c.t) c.s=c.DF2/\ Sv (c.b+c.t) c.s=c.DFn
  EH3:Qc (c.b+c.t -3) (c.s -1)=c.DF3/\ Sv (c.b+c.t -3) (c.s -1)=c.DFo
  EYW:Qc (c.b+c.f) c.s=c.A7T/\ Sv (c.b+c.f) c.s=c.A7S
  GYh:Qc (c.b+c.f -2) (c.s -1)=c.B5X/\ Sv (c.b+c.f -2) (c.s -1)=c.B5Q
  GYg:Qc (c.b+c.f -1) (c.s -1)=c.BdL/\ Sv (c.b+c.f -1) (c.s -1)=c.BdJ
private theorem ErC (s f:ℕ):
    (∑ i∈Finset.range f,((s:ℤ)+2*i+1))=(f:ℤ)*(s+f):=by
  induction f with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih];push_cast;ring
private theorem GSg (s J f a:ℕ):
    6*(∑ i∈Finset.range f,((s:ℤ)+2*i+1)*((a:ℤ)*i+((J:ℤ)+s)+1))=
      (s+1)*(J+s+1)*f*6+
      (2*(J+s+1)+a*(s+1))*(f*((f:ℤ) -1))*3+
      (2*(a:ℤ))*(f*((f:ℤ) -1)*(2*f -1)):=by
  induction f with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast;ring
private theorem ErB (c:SG):
    (∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(3*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=c.uf7V:=by
  have h:=GSg c.s c.J c.f 8
  have heq:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(3*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=
      (∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*((8:ℕ)*(i:ℤ)+((c.J:ℤ)+c.s)+1)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [heq];unfold SG.uf7V;dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ) ≠ 0) (by rw [mul_comm,h];push_cast;ring)).symm
private theorem GW5 (c:SG):
    (∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(1*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=c.uzaV:=by
  have h:=GSg c.s c.J c.f 6
  have heq:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(1*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=
      (∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*((6:ℕ)*(i:ℤ)+((c.J:ℤ)+c.s)+1)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [heq];unfold SG.uzaV;dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ) ≠ 0) (by rw [mul_comm,h];push_cast;ring)).symm
private theorem FDs (c:SG) (k n T H:ℕ) (B:ℤ) (ht:H<=T) (hk:k<=c.J+c.s)
    (ACa:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(k*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*i+1)*H))=B):
    (Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.f)):ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.f) (fun _=>k))<=(n:ℤ)*B:=by
  have single:(∑ i:Fin c.f,(((ugH c.s (c.J+c.s) T H i.val).card:ℤ) -(ugN c.s (c.J+c.s) T H k i.val).card))<=B:=by
    rw [<-ACa, <-Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum;intro i _
    unfold ugH ugN;rw [BMC,BMC]
    have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
    have h2:k<=c.J+c.s+5*i.val:=hk.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
    have nn:0<=((c.s:ℤ)+3*(i:ℕ)+1)*((k:ℤ)*(H:ℤ)):=by positivity
    nlinarith only [nn]
  have hr:(Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.f)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.f,((ugH c.s (c.J+c.s) T H i.val).card:ℤ)):=by
    simp only [ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  have hc:(Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.f) (fun _=>k)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.f,((ugN c.s (c.J+c.s) T H k i.val).card:ℤ)):=by
    simp only [ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  rw [hr,hc, <-mul_sub, <-Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem Bcj (c:SG) (hJs:4<=c.J+c.s) (LG AyX Ata T H:ℕ) (ht:H<=T):
    (Fintype.card (ud2 (Ayx LG AyX Ata) c.s (c.J+c.s) T H (fun _=>c.f)):ℤ) -
     Fintype.card (ud7 (Ayx LG AyX Ata) c.s (c.J+c.s) T H (fun _=>c.f) ui7)<=
     LG*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
     AyX*(c.ufrV*((T:ℤ)+1)+c.uzaV*H)+
     Ata*(c.ufrV*((T:ℤ)+1)+c.uzaV*H):=by
  have hs3:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*i+1)*H))=
      3*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
    have hsp:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*i+1)*H))=
        (3*((T:ℤ)+1))*(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1))+
        (H:ℤ)*(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(3*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
      rw [Finset.mul_sum,Finset.mul_sum, <-Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [hsp,ErC,ErB];unfold SG.ufrV;ring
  have hs1:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*i+1)*H))=
      c.ufrV*((T:ℤ)+1)+c.uzaV*H:=by
    have hsp:(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*i+1)*H))=
        (1*((T:ℤ)+1))*(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1))+
        (H:ℤ)*(∑ i∈Finset.range c.f,((c.s:ℤ)+2*i+1)*(1*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
      rw [Finset.mul_sum,Finset.mul_sum, <-Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [hsp,ErC,GW5];unfold SG.ufrV;ring
  have a:=FDs c 3 LG T H _ ht (by omega) hs3
  have b:=FDs c 1 AyX T H _ ht (by omega) hs1
  have d:=FDs c 1 Ata T H _ ht (by omega) hs1
  conv_lhs=>rhs;rw [Fintype.card_sigma]
  conv_lhs=>lhs;rw [Fintype.card_sigma]
  rw [Fintype.card_sigma,Fintype.card_sigma] at a b d
  simp only [Ayx,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b d ⊢
  rw [add_sub_add_comm,add_sub_add_comm, <-add_assoc]
  exact add_le_add (add_le_add a b) d
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
    ∃ reg:Fin S.card ->J,(∀ r,reg r∈S)/\ ∀ i∈S,∃ r,reg r=i:=by
  let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem CHM:0<ACO:=by decide+kernel
private theorem uxb (c:SG) (hb:1<=c.b) {J:Type} [Fintype J] [DecidableEq J]
    (R F B A M:Finset J) (all:B ⊆ A) (full:∀ i,i ∉ A ->(i∈F↔i∈M)) (many:ACO<=A.card):
    c.AWV R.card B.card F.card<
     ∑ i,if i∈A then 2*(c.b+(if i∈R then c.r else 0)+(if i∈B then c.t else 0)+(if i∈F then c.f else 0))
      else 2*((if i∈R then c.r else 0)+(if i∈M then c.f else 0)):=by
  have h (i:J):
      (if i∈A then 2*(c.b+(if i∈R then c.r else 0)+(if i∈B then c.t else 0)+(if i∈F then c.f else 0))
       else 2*((if i∈R then c.r else 0)+(if i∈M then c.f else 0)))=
      ((if i∈A then 2*c.b else 0)+(if i∈R then 2*c.r else 0)+
       (if i∈B then 2*c.t else 0)+(if i∈F then 2*c.f else 0)):=by
    by_cases hi:i∈A
    . simp only [ite_eq_left hi];split_ifs<;>omega
    . have nb:i ∉ B:=fun h=>hi (all h)
      have nf:=full i hi
      simp only [ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
      split_ifs<;>omega
  simp only [h,Finset.sum_add_distrib, <-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,smul_eq_mul,SG.AWV]
  have hba:c.b*ACO<=c.b*A.card:=Nat.mul_le_mul_left c.b many
  have AGG:1<=c.b*ACO:=Nat.mul_pos hb CHM
  have hmA:A.card*(2*c.b)=2*(c.b*A.card):=by ring
  have hmR:R.card*(2*c.r)=2*(c.r*R.card):=by ring
  have hmB:B.card*(2*c.t)=2*(c.t*B.card):=by ring
  have hmF:F.card*(2*c.f)=2*(c.f*F.card):=by ring
  omega
private theorem BfO (b s k r t f l:ℕ) (hk:k<=3)
    (eq:ALw (b+r+t+f) k s<=l+2*r):
    (2*(b:ℤ))+2*t+2*f+s*(2*(k:ℤ) -1)<=l:=by
  interval_cases k<;>simp [ALw] at eq ⊢<;>omega
private theorem Dzr (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q} {F:DQK f}
    {Az:Finset I} (ACC:three f ⊆ Az) (Kw:∀ i,f.k i<=3)
    (L:I ->ℕ) (low:∀ i,ALw (c.ABd f F i marks) (f.k i) c.s<=
     L i+(if i∈regular f then 2*c.r else 0)):
    (2*(c.b:ℤ))*Az.card+2*c.t*(three f).card+
     2*c.f*(Az ∩ F.Bmv).card+c.s*(∑ i∈Az,(2*(f.k i:ℤ) -1))<=
     ∑ i∈Az,(L i:ℤ):=by
  have site (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0)+
       (if i∈F.Bmv then (2*(c.f:ℤ)) else 0)+c.s*(2*(f.k i:ℤ) -1)<=L i:=by
    have h:=BfO c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈F.Bmv then c.f else 0) (L i) (Kw i)
      (by simpa only [SG.ABd,mul_ite,mul_zero] using low i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [<-Finset.sum_filter, <-Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr ACC,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    <-Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h
private theorem ueH (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (F:DQK f)
    (i:I) (UZ:i∈regular f):f.k i=2/\
     yN (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0/\ c.ABd f F i marks=c.b+c.r/\ c.ATl f F i marks=c.r:=by
  obtain ⟨k2,nz⟩:=(Finset.mem_filter.mp UZ).2
  have nt:i ∉ three f:=fun h=>by have:=(Finset.mem_filter.mp h).2;omega
  have nf:i ∉ F.Bmv:=by
    intro h;rw [F.EzO] at h
    rcases Finset.mem_union.mp h with AM1 | ACX
    . exact nz (F.FpC AM1).2
    . have:=F.FnT ACX;omega
  refine ⟨k2,nz,?_,?_⟩<;>simp [SG.ABd,SG.ATl,UZ,nt,nf]
private theorem uyf (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (F:DQK f)
    (i:I) (UZ:i∈F.Bmv):c.ATl f F i marks=c.f:=by
  have nr:i ∉ regular f:=by
    intro h
    obtain ⟨k2,nz⟩:=(Finset.mem_filter.mp h).2
    rw [F.EzO] at UZ
    rcases Finset.mem_union.mp UZ with AM1 | ACX
    . exact nz (F.FpC AM1).2
    . have:=F.FnT ACX;omega
  simp [SG.ATl,nr,UZ]
private theorem uzc {T:Type*} [Fintype T] {a:T ->ℕ} {s c_r J q t:ℕ}
    (r:ℕ) (h:∀ i,a i=r):
    (∑ i:T,Fintype.card (ubo.ARz (a i) s c_r J q t))=
      Fintype.card T*Fintype.card (ubo.ARz r s c_r J q t):=by
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul]
private theorem uy5 (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (F:DQK f)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (vK:4<=J+s)
    (height:UT q f.F<=H) (wf:wY -1<=f.WF) (AN3:c.CLv f F d s J T H marks):
    ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q ≠ 0/\ Q.natDegree<=J+4*s/\
     E.card<=(regular f).card*H/\ (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
     Vi Q wY+2*c.r*(regular f).card<=c.W f F marks+s*(f.WF -(wY -1))/\
     (∀ i,ALw (c.ABd f F i marks) (f.k i) s<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+
      (if i∈regular f then 2*c.r else 0))/\
     ∀ z ∉ E,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=wY ->ABm (ZG f.F z) P=0 ->
      (∀ i,i∈AGy↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
      c.W f F marks<(∑ i,if i∈AGy then 2*c.ABd f F i marks else 2*c.ATl f F i marks) ->
      BCHKSSubstitutionVanish.triEval Q z P=0:=by
  obtain ⟨r,rmem,ronto⟩:=enum (regular f)
  obtain ⟨AdM,mem₁,onto₁⟩:=enum F.S1
  obtain ⟨e₄,mem₄,onto₄⟩:=enum F.S4
  obtain ⟨Af5,mem₂,onto₂⟩:=enum F.S2
  let e:Ayx F.S1.card F.S2.card F.S4.card ->I:=Sum.elim AdM (Sum.elim Af5 e₄)
  have tails (i:Ayx F.S1.card F.S2.card F.S4.card):
      ∃ r:ℕ,r<=5/\ ∃ L:AEG K,L ≠ 0/\ Bounds L 0 (ui7 i) H/\
       (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=(X:AEG K) ^ r*L:=by
    cases i with
    | inl a=>exact ⟨1,by decide,F.Iyk height (AdM a) (mem₁ a)⟩
    | inr t=>cases t with
      | inr cc=>exact ⟨1,by decide,F.Iym height (e₄ cc) (mem₄ cc)⟩
      | inl bb=>exact F.Iyl height (Af5 bb) (mem₂ bb)
  choose er erle L Ln Lb Lf using tails
  have budget:
      (∑ i,Fintype.card (sS (c.ABd f F i marks) s q T))+
       (∑ j,Fintype.card (ubo.ARz (c.ABd f F (r j) marks) s c.r J q (T+s*H)))+
       Fintype.card (ud2 (Ayx F.S1.card F.S2.card F.S4.card) s (J+s) T H (fun _=>c.f))+
       Fintype.card (AJh wY (c.W f F marks -AAE wY f.F) (s -1) q (T -UT q f.F) (J -4) d.natDegree (AND d))<
      Fintype.card (AJh wY (c.W f F marks) s q T J d.natDegree (AND d))+
       (∑ i,Fintype.card (sS (c.ABd f F i marks -f.k i) (s -1) q (T -H)))+
       Fintype.card (ud7 (Ayx F.S1.card F.S2.card F.S4.card) s (J+s) T H (fun _=>c.f) ui7):=by
    rw [uzc (c.b+c.r) (fun i=>(ueH c (marks:=marks) f F _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact AN3
  have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi;exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.ATl f F i marks ≠ 0):
      (∃ j,r j=i/\ c.r=c.ATl f F i marks) \/(∃ j,e j=i/\ c.f=c.ATl f F i marks):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr
      exact Or.inl ⟨j,hj,(ueH c (marks:=marks) f F i hr).2.2.2.symm⟩
    by_cases hf:i∈F.Bmv
    . have Bfi:=(uyf c (marks:=marks) f F i hf).symm
      rw [F.EzO] at hf
      rcases Finset.mem_union.mp hf with AM1 | ACX
      . obtain ⟨j,hj⟩:=onto₂ i AM1
        exact Or.inr ⟨Sum.inr (Sum.inl j),hj,Bfi⟩
      . by_cases t:i∈F.S4
        . obtain ⟨j,hj⟩:=onto₄ i t
          exact Or.inr ⟨Sum.inr (Sum.inr j),hj,Bfi⟩
        obtain ⟨j,hj⟩:=onto₁ i (F.Ifa ACX t)
        exact Or.inr ⟨Sum.inl j,hj,Bfi⟩
    . simp [SG.ATl,hr,hf] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩:=G2n
    (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k
    (fun i=>c.ABd f F i marks) (fun i=>c.ATl f F i marks)
    (fun _=>c.r) (fun _=>c.f) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun i=>(ueH c (marks:=marks) f F _ (rmem i)).1)
    (fun i=>(ueH c (marks:=marks) f F _ (rmem i)).2.1)
    L ui7 (fun i=>by cases i<;>simp [ui7]<;>omega) Ln erle Lb Lf
    (fun j=>by cases j with
      | inl a=>exact F.Ine (mem₁ a)
      | inr t=>cases t with
        | inl bb=>exact (F.FpC (mem₂ bb)).2
        | inr cc=>exact F.Ing (mem₄ cc))
    budget
  refine ⟨Q,E,qn,qd,?_,AAq,?_,ord,van⟩
  . simpa only [Fintype.card_fin] using XC
  . simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,f.fw,
      mul_comm (regular f).card,mul_assoc] using wt
private theorem uzF (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (F:DQK f)
    (T H:ℕ) (Kw:∀ i,f.k i<=3):
    (∑ i,c.AMd q T H (c.ABd f F i marks) (f.k i))=
      let cc:=c.AMd q T H c.b 2
      let aa:=c.AMd q T H c.b 1
      2097152*cc+(count f.k 0:ℤ)*(c.AMd q T H c.b 0 -cc)+
       (count f.k 1:ℤ)*(aa -cc)+
       (count f.k 3:ℤ)*(c.AMd q T H (c.b+c.t) 3 -cc)+
       ((regular f).card:ℤ)*(c.AMd q T H (c.b+c.r) 2 -cc)+
       (F.S2.card:ℤ)*(c.AMd q T H (c.b+c.f) 2 -cc)+
       (F.S14.card:ℤ)*(c.AMd q T H (c.b+c.f) 1 -aa):=by
  let cc:=c.AMd q T H c.b 2
  let aa:=c.AMd q T H c.b 1
  have term (i:I):
      c.AMd q T H (c.ABd f F i marks) (f.k i)=
      cc+(if f.k i=0 then c.AMd q T H c.b 0 -cc else 0)+
       (if f.k i=1 then aa -cc else 0)+(if f.k i=3 then c.AMd q T H (c.b+c.t) 3 -cc else 0)+
       (if i∈regular f then c.AMd q T H (c.b+c.r) 2 -cc else 0)+
       (if i∈F.S2 then c.AMd q T H (c.b+c.f) 2 -cc else 0)+
       (if i∈F.S14 then c.AMd q T H (c.b+c.f) 1 -aa else 0):=by
    have hi:=Kw i
    by_cases deep:i∈F.S2
    . obtain ⟨kd,ex⟩:=F.FpC deep
      have nr:i ∉ regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
      have ns:i ∉ F.S14:=fun h=>(by decide:(2:ℕ) ≠ 1) (kd.symm.trans (F.FnT h))
      simp [SG.ABd,F.EzO,three,kd,nr,deep,ns,cc]
    by_cases sh:i∈F.S14
    . have kd:=F.FnT sh
      simp [SG.ABd,F.EzO,three,regular,kd,deep,sh,cc,aa]<;>ring
    interval_cases k:f.k i<;>
      simp [SG.ABd,F.EzO,regular,three,deep,sh,k,cc,aa]<;>
      split_ifs<;>simp_all [Finset.mem_filter]
  simp only [term,Finset.sum_add_distrib, <-Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.AsL,count]
  rfl
private theorem uzH {Kc Kl:I ->K} {q:ℕ} {f:Model Kc Kl q} (Kw:∀ i,f.k i<=3):
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152:=by
  have Ctr:(regular f).card<=count f.k 2:=by
    unfold regular count
    apply Finset.card_le_card;intro i hi
    obtain ⟨hu,RI⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,RI.1⟩
  have part:=ucg.Cib (Finset.univ:Finset I) f.k Kw (fun _=>1)
  simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at part
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
  unfold VF;omega
private theorem uzJ (c:SG) (q H h:ℕ) (hq:q=1 \/q=2)
    (_lo:5*q<=H) (hi:H<=42*q) (AAq:h+5*q<=H)
    (t n₀ LG Lc E f Ts MW:ℤ) (positive:c.AVA q t n₀ LG Lc E f Ts MW):
    0<c.ACW q H h t n₀ LG Lc E f Ts MW:=by
  obtain ⟨_,_,p₀,AlY,A9Z⟩:=positive
  have eq:37*(q:ℤ)*c.ACW q H h t n₀ LG Lc E f Ts MW=
      (42*(q:ℤ) -H)*c.ACW q (5*q) 0 t n₀ LG Lc E f Ts MW+
      ((H:ℤ) -5*q -h)*c.ACW q (42*q) 0 t n₀ LG Lc E f Ts MW+
      h*c.ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW:=by
    unfold SG.ACW SG.AgX SG.AgV SG.affineDebtVal SG.pcVal
    push_cast;ring
  have qp:0<q:=by omega
  have a:0<=42*(q:ℤ) -H:=by omega
  have b:0<=(H:ℤ) -5*q -h:=by omega
  have cc:0<=(h:ℤ):=by omega
  by_contra! KG
  have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
  rcases (show 0<42*(q:ℤ) -H \/0<(H:ℤ) -5*q -h \/0<(h:ℤ) by omega) with e | e | e
  . have ap:=mul_pos e p₀;have bp:=mul_nonneg b AlY.le;have cp:=mul_nonneg cc A9Z.le;omega
  . have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e AlY;have cp:=mul_nonneg cc A9Z.le;omega
  . have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b AlY.le;have cp:=mul_pos e A9Z;omega
private theorem EqG (A b r t f n0 n1 n3 nE nF nR:ℕ) (hA:0<A) (hb:1<=b)
    (hp:n0+n1+n3+nR+nE=2097152):
    ((2*(b*A+(r*nR+t*n3)+f*nF) -1:ℕ):ℤ)=
    ((2*(b*A+r*2097152) -1:ℕ):ℤ) -2*(r:ℤ)*((n0:ℤ)+n1+nE)+
     (2*(t:ℤ) -2*r)*n3+2*(f:ℤ)*nF:=by
  have hba:1<=b*A:=Nat.mul_pos hb hA
  have AGG:1<=2*(b*A+(r*nR+t*n3)+f*nF):=by omega
  have GcX:1<=2*(b*A+r*2097152):=by omega
  rw [Nat.cast_sub AGG,Nat.cast_sub GcX]
  have hR:(nR:ℤ)=2097152 -n0 -n1 -n3 -nE:=by omega
  push_cast;rw [hR];ring
private theorem GTM (c:SG) (q T H M:ℤ) (hM:0<M) (h0:0<=H) (hH:H<=M)
    (hl:SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T 0 -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T 0+
      (c.ufrV*(T+1)+c.uzaV*0)+c.r4K*(T+1)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T 0 -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T 0+
      (3*c.ufrV*(T+1)+c.uf7V*0))
    (hr:SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T M -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T M+
      (c.ufrV*(T+1)+c.uzaV*M)+c.r4K*(T+1)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T M -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T M+
      (3*c.ufrV*(T+1)+c.uf7V*M)):
    SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H)+c.r4K*(T+1)<=
    SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H):=by
  have h1:=mul_nonneg (show 0<=M -H by omega) (sub_nonneg.mpr hl)
  have h2:=mul_nonneg h0 (sub_nonneg.mpr hr)
  have ACa:M*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H)+c.r4K*(T+1)))=
      (M -H)*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T 0 -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T 0+
      (3*c.ufrV*(T+1)+c.uf7V*0)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T 0 -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T 0+
      (c.ufrV*(T+1)+c.uzaV*0)+c.r4K*(T+1)))+
      H*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T M -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T M+
      (3*c.ufrV*(T+1)+c.uf7V*M)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T M -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T M+
      (c.ufrV*(T+1)+c.uzaV*M)+c.r4K*(T+1))):=by
    unfold SG.pcVal;ring
  have hnn:0<=M*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H)+c.r4K*(T+1))):=by
    rw [ACa];exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)
theorem uzX {c:SG} (P:Cert c) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (F:DQK f) (K4:ℤ) (hr4:K4*c.r4K=(F.S2.card:ℤ)*c.r4K)
    (ACs:5242874<=f.WF) (height:UT q f.F<=42*q)
    (Kw:∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass:c.AVA q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3)
      (VF f) F.Bmv.card K4 d.natDegree):c.AYk f F d marks:=by
  have RI:=of_decide_eq_true P.RI
  obtain ⟨hb1,hs2,hJ5,hJs5,hsum12,haux30,_,hJ43s,hs24k,_,h2br,hrle,hcapT,httA,_,_,_,_,huzhAll,hsub2⟩:=RI
  have hs1:1<=c.s:=by omega
  have hJ4:4<=c.J:=by omega
  have FRf:4<=c.J+c.s:=by omega
  let H:=UT q f.F
  let h:=AND d
  let T:=c.AZz q
  let MW:=d.natDegree
  let t:ℤ:=(f.WF:ℤ) -5242874
  let n₀:=count f.k 0;let LG:=count f.k 1;let Lc:=count f.k 3
  let nR:=(regular f).card;let nF:=F.Bmv.card
  let nE:=VF f;let wt:=c.W f F marks
  have part:n₀+LG+Lc+nR+nE=2097152:=uzH Kw
  have EXg:(n₀:ℤ)+LG+Lc+nR+nE=2097152:=by exact_mod_cast part
  have weight:(wt:ℤ)=c.AA7 n₀ LG Lc nE nF:=
    EqG ACO c.b c.r c.t c.f n₀ LG Lc nE nF nR CHM hb1 part
  have sr0:=pass.1
  have cr0:=pass.2.1
  rw [<-weight] at sr0 cr0
  have sr:1048575*(c.J+c.s)+c.s*MW<=wt:=by zify;linarith only [sr0]
  have hW:f.WF<=wt:=by
    zify
    have Gp3:(0:ℤ)<=1048575*((c.J:ℤ)+c.s -5):=by
      have:(0:ℤ)<=(c.J:ℤ)+c.s -5:=by omega
      positivity
    have Gp4:(0:ℤ)<=((c.s:ℤ) -1)*MW:=by
      have:(0:ℤ)<=(c.s:ℤ) -1:=by omega
      positivity
    linarith only [cr0,Gp3,Gp4]
  have cr:1048575*(c.J -4+(c.s -1))+(c.s -1)*MW<=wt -f.WF:=by
    zify [hJ4,hs1,hW];linarith only [cr0]
  have AAq:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
  have Hhi:H<=42*q:=height
  have hT:H<=T:=Hhi.trans (Nat.mul_le_mul_right q (by omega))
  have sT:q*(c.J+c.s)+h*c.s<=T+1:=by
    have hh:h<=42*q:=by omega
    have h1:h*c.s<=42*q*c.s:=Nat.mul_le_mul_right c.s hh
    have h2:q*(c.J+c.s)+42*q*c.s=(c.J+43*c.s)*q:=by ring
    have h3:(c.J+43*c.s)*q<=c.aux1*q:=Nat.mul_le_mul_right q hJ43s
    dsimp only [T,SG.AZz];omega
  have cT:q*(c.J -4+(c.s -1))+h*(c.s -1)<=T -H+1:=by
    have h1:q*(c.J -4+(c.s -1))<=q*(c.J+c.s):=Nat.mul_le_mul_left q (by omega)
    have h2:h*(c.s -1)+H<=42*q*c.s:=by
      have hhs:h*(c.s -1)<=(42*q)*(c.s -1):=Nat.mul_le_mul_right _ (by omega)
      have hmul:(42*q)*(c.s -1)+42*q=42*q*c.s:=by
        cases hcs:c.s with | zero=>omega | succ n=>simp [Nat.mul_succ]
      omega
    have h3:q*(c.J+c.s)+42*q*c.s=(c.J+43*c.s)*q:=by ring
    have h4:(c.J+43*c.s)*q<=c.aux1*q:=Nat.mul_le_mul_right q hJ43s
    dsimp only [T,SG.AZz];omega
  have src:=(ufl 1048575 wt c.s q T c.J MW h (by decide) (by simpa only [Nat.mul_comm MW] using sr) sT).1
  have cof:=(ufl 1048575 (wt -f.WF) (c.s -1) q (T -H) (c.J -4) MW h (by decide) (by simpa only [Nat.mul_comm MW] using cr) cT).2
  have I8d:AhM 1048575 wt c.s q T c.J MW h 1=c.AgX q h wt MW:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have CEo:c.s+c.J+1=c.J+c.s+1:=by omega
    rw [<-CEo,P.F1x]
    dsimp only [SG.AgX,T,SG.AZz]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_mul]
  have I8c:AhM 1048575 (wt -f.WF) (c.s -1) q (T -H) (c.J -4) MW h 2=c.AgV q H h wt f.WF MW:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have CEo:c.s -1+(c.J -4)+1=c.J -4+(c.s -1)+1:=by omega
    rw [<-CEo,P.F1w]
    dsimp only [SG.AgV]
    rw [Nat.cast_sub hW,Nat.cast_sub hT]
    dsimp only [T,SG.AZz]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_mul]
  rw [I8d] at src;rw [I8c] at cof
  have hseedEq (i:I):(Fintype.card (sS (c.ABd f F i marks) c.s q T):ℤ) -
      Fintype.card (sS (c.ABd f F i marks -f.k i) (c.s -1) q (T -H))=
      c.AMd q T H (c.ABd f F i marks) (f.k i):=by
    have hm:c.ABd f F i marks<=12000:=by unfold SG.ABd;split_ifs<;>omega
    have AQ2:=Nat.sub_le (c.ABd f F i marks) (f.k i)
    have hp1:q*(c.s+2*c.ABd f F i marks)<=T+1:=by
      have h1:q*(c.s+2*c.ABd f F i marks)<=q*(c.s+24000):=Nat.mul_le_mul_left q (by omega)
      have h2:q*(c.s+24000)<=q*c.aux1:=Nat.mul_le_mul_left q hs24k
      dsimp only [T,SG.AZz];rw [Nat.mul_comm c.aux1 q];omega
    have hp2:q*(c.s -1+2*(c.ABd f F i marks -f.k i))<=T -H+1:=by
      have h1:q*(c.s -1+2*(c.ABd f F i marks -f.k i))+42*q<=q*(c.s+24000)+42*q:=by
        have:=Nat.mul_le_mul_left q (show c.s -1+2*(c.ABd f F i marks -f.k i)<=c.s+24000 by omega)
        omega
      have h2:q*(c.s+24000)+42*q<=c.aux1*q:=by
        have h3:(c.s+24000+42)*q<=c.aux1*q:=by
          have:c.s+24000+42<=c.aux1:=by omega
          exact Nat.mul_le_mul_right q this
        have h4:q*(c.s+24000)+42*q=(c.s+24000+42)*q:=by ring
        omega
      dsimp only [T,SG.AZz];omega
    have a:=udb (c.ABd f F i marks) c.s q T hp1
    have b:=udb (c.ABd f F i marks -f.k i) (c.s -1) q (T -H) hp2
    unfold SG.AMd;zify [hT] at a b;omega
  have p:=uzF c (marks:=marks) f F T H Kw
  have IuY:((∑ i,Fintype.card (sS (c.ABd f F i marks) c.s q T):ℕ):ℤ) -
      ((∑ i,Fintype.card (sS (c.ABd f F i marks -f.k i) (c.s -1) q (T -H)):ℕ):ℤ)=
      ∑ i,c.AMd q T H (c.ABd f F i marks) (f.k i):=by
    simp only [Nat.cast_sum, <-Finset.sum_sub_distrib,hseedEq]
  rw [<-IuY] at p
  have ex:=Bcj c FRf F.S1.card F.S2.card F.S4.card T H hT
  have rr:(Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H)):ℤ)=
      (c.tV:ℤ)*((T:ℤ)+c.s*H+1) -c.oH*q:=by
    have FKF:q*(c.J+4*c.s)<=T+c.s*H+1:=by
      rcases hq with rfl | rfl<;>dsimp only [T,SG.AZz]<;>omega
    have G0X:=ubo.uvV (c.b+c.r) c.s c.r c.J q (T+c.s*H) h2br hrle FKF
    rw [P.EeI, <-httA] at G0X
    have Iuf:(6:ℤ)*(Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H)):ℤ)+
        (q:ℤ)*(6*(c.oH:ℤ))=6*((c.tV:ℤ)*((T:ℤ)+c.s*H+1)):=by
      exact_mod_cast G0X
    linarith only [Iuf]
  have positive:=uzJ c q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF K4 MW pass
  have I8S:c.AMd q T H c.b 2=SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.CRd.1,P.CRd.2,P.Gcb.1,P.Gcb.2]
  have I8R:c.AMd q T H c.b 1=SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.CRd.1,P.CRd.2,P.Gca.1,P.Gca.2]
  have F1u:c.AMd q T H c.b 0=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H:=by
    unfold SG.AMd SG.pcVal;simp only [Nat.sub_zero];rw [P.CRd.1,P.CRd.2,P.EH0.1,P.EH0.2]
  have FRs:c.AMd q T H (c.b+c.t) 3=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.EH2.1,P.EH2.2,P.EH3.1,P.EH3.2]
  have FRt:c.AMd q T H (c.b+c.r) 2=SG.pcVal c.DF1 c.DFm c.Efz c.Eft q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.EH1.1,P.EH1.2,P.Gcc.1,P.Gcc.2]
  have Iua:c.AMd q T H (c.b+c.f) 2=SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.EYW.1,P.EYW.2,P.GYh.1,P.GYh.2]
  have IuZ:c.AMd q T H (c.b+c.f) 1=SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H:=by
    unfold SG.AMd SG.pcVal;rw [P.EYW.1,P.EYW.2,P.GYg.1,P.GYg.2]
  rw [I8S,I8R,F1u,FRs,FRt,Iua,IuZ] at p
  have I8f:SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*((T:ℤ)+1)+c.uzaV*H)+c.r4K*((T:ℤ)+1)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
    obtain ⟨u10,FWP,u20,DJ8⟩:=huzhAll
    rcases hq with rfl | rfl
    . dsimp only [T,SG.AZz] at*;push_cast at*
      exact GTM c 1 (c.aux1*1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 FWP
    . dsimp only [T,SG.AZz] at*;push_cast at*
      exact GTM c 2 (c.aux1*2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 DJ8
  have CiM:=mul_le_mul_of_nonneg_left I8f (Int.natCast_nonneg F.S2.card)
  have Iid:c.uzaV<=c.uf7V:=by
    have h1:=ErB c;have h2:=GW5 c
    rw [<-h1, <-h2]
    apply Finset.sum_le_sum;intro i _
    have hs0:(0:ℤ)<=(c.s:ℤ)+2*i+1:=by positivity
    have hi0:(0:ℤ)<=(i:ℤ):=Int.natCast_nonneg i
    nlinarith only [hs0,hi0]
  have K9:0<=c.ufrV:=by unfold SG.ufrV;positivity
  have hn:=mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (sub_nonneg.mpr Iid) (Int.natCast_nonneg H))
  have ht4:=mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (by linarith only [K9]:0<=2*c.ufrV) (by positivity:(0:ℤ)<=(T:ℤ)+1))
  unfold SG.AYk SG.CLv
  rw [<-Int.ofNat_lt, <-sub_pos]
  simp only [Nat.cast_add,Nat.cast_mul,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  rw [rr]
  unfold SG.ACW SG.affineDebtVal at positive
  have Ilf:(2097152:ℤ) -n₀ -LG -Lc -nE=nR:=by omega
  have I8b:t+5242874=(f.WF:ℤ):=by dsimp only [t];ring
  rw [<-weight,Ilf,I8b] at positive
  have IiK:(nF:ℤ)=F.S2.card+F.S14.card:=by dsimp only [nF];rw [F.Ikr,Nat.cast_add]
  have IiN:(F.S14.card:ℤ)=F.S1.card+F.S4.card:=by rw [F.IeD,Nat.cast_add]
  rw [IiK] at positive
  have K8:K4*(c.r4K*((T:ℤ)+1))=(F.S2.card:ℤ)*(c.r4K*((T:ℤ)+1)):=by
    have:K4*(c.r4K*((T:ℤ)+1))=(K4*c.r4K)*((T:ℤ)+1):=by ring
    rw [this,hr4];ring
  have FGq:(F.S2.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      (F.S14.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H) -
      (F.S2.card:ℤ)*(c.r4K*((T:ℤ)+1))=
      (F.S2.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H) -
      (F.S2.card:ℤ)*(c.r4K*((T:ℤ)+1))+
      (F.S1.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      (F.S4.card:ℤ)*(c.ufrV*((T:ℤ)+1)+c.uzaV*H)+
      (F.S4.card:ℤ)*((2*c.ufrV)*((T:ℤ)+1))+
      (F.S4.card:ℤ)*((c.uf7V -c.uzaV)*H):=by
    rw [IiN];ring
  have FGo:((F.S2.card:ℤ)+F.S14.card)*
      (SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)=
      (F.S2.card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)+
      (F.S14.card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H):=add_mul ..
  have FGp:((F.S2.card:ℤ)+F.S14.card)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)=
      (F.S2.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      (F.S14.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=add_mul ..
  have FKH:(F.S2.card:ℤ)*
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
        (c.ufrV*((T:ℤ)+1)+c.uzaV*H)+c.r4K*((T:ℤ)+1))=
      (F.S2.card:ℤ)*(SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H)+
      (F.S2.card:ℤ)*(c.ufrV*((T:ℤ)+1)+c.uzaV*H)+
      (F.S2.card:ℤ)*(c.r4K*((T:ℤ)+1)):=by ring
  have FKI:(F.S2.card:ℤ)*
      (SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
        (3*c.ufrV*((T:ℤ)+1)+c.uf7V*H))=
      (F.S2.card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)+
      (F.S2.card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=mul_add ..
  dsimp only [T,H,h,MW,n₀,LG,Lc,nR,nF,nE,wt,SG.AZz,wY] at src cof p ex positive CiM hn ht4 K8 FGq FGo FGp FKH FKI ⊢
  push_cast at src cof p ex positive CiM hn ht4 K8 FGq FGo FGp FKH FKI ⊢
  linarith only [src,cof,p,ex,positive,CiM,hn,ht4,K8,FGq,FGo,FGp,FKH,FKI]
theorem DPj {c:SG} (P:Cert c) (gb:ℤ)
    (hgb:(c.s:ℤ)*(gb -1)+2*(c.f:ℤ)*c.EYM<=c.BSu+1)
    {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (F:DQK f) (ACs:5242874<=f.WF) (ALl:f.WF<=c.ALl)
    (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
    (Kw:∀ i,f.k i<=3) (C6N:(three f).card<=c.C6N) (EYM:F.Bmv.card<=c.EYM)
    (S:Finset K) (P_:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P_ z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<gb)
    (AN3:c.AYk f F den marks):
    AFe Kc Kl q S P_ Az
     (5940000000000000000*q -500000000*q -ASq q -ASp q):=by
  have RI:=of_decide_eq_true P.RI
  obtain ⟨hb1,hs2,hJ5,hJs5,_,haux30,AYG,_,_,FKR,_,_,_,_,hwtB,hbud1,_,hbud2,_,_⟩:=RI
  have hs1:1<=c.s:=by omega
  have FRf:4<=c.J+c.s:=by omega
  have many:∀ z∈S,ACO<=(Az z).card:=by
    intro z hz;obtain ⟨d⟩:=native z hz
    exact (by decide:ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
  let H:=UT q f.F
  have hT:H<=c.AZz q:=height.trans (Nat.mul_le_mul_right q (by omega))
  have wf:wY -1<=f.WF:=(by decide:wY -1<=5242874).trans ACs
  obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 c f F den red
    c.s c.J (c.AZz q) H hs1 hT FRf le_rfl wf AN3
  have qw':Vi Q' wY<=c.pWt:=by
    have CPN:=weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right ALl 1048574)) _)
    have AGG:1<=2*(c.b*ACO+(c.r*(regular f).card+c.t*(three f).card)+c.f*F.Bmv.card):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have GcX:1<=2*(c.b*ACO+c.t*c.C6N+c.f*c.EYM):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have hmt:c.t*(three f).card<=c.t*c.C6N:=Nat.mul_le_mul_left c.t C6N
    have hmf:c.f*F.Bmv.card<=c.f*c.EYM:=Nat.mul_le_mul_left c.f EYM
    have O9Y:2*c.r*(regular f).card=2*(c.r*(regular f).card):=by ring
    unfold SG.W SG.AWV at CPN;omega
  have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=c.Bci q:=by
    refine (zcap' j a).trans ?_
    unfold SG.AZz SG.Bci
    have h1:c.s*H<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h2:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    exact (Nat.add_le_add_left h1 _).trans (h2 ▸ Nat.mul_le_mul_right q AYG)
  have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P_ z)=0:=by
    obtain ⟨d⟩:=native z hz
    have pd:(P_ z).natDegree<=wY:=d.message ▸ d.D.Azg
    have onF:ABm (ZG f.F z) (P_ z)=0:=by
      rw [<-d.message, <-d.AV0];unfold ubY.Mt.F;exact d.D.A1m
    have SP (i:I):i∈Az z↔(P_ z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
      rw [ubx.udz, <-d.ARs,d.BR9,d.message,d.Atw]
    have hup:three f ⊆ Az z:=by
      intro i hi;rw [<-d.ARs];exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    exact root' z he (P_ z) (Az z) pd onF SP (uxb c hb1 (regular f) F.Bmv (three f) (Az z) F.Bmv hup (fun _ _=>Iff.rfl) (many z hz))
  have AFp (z:K) (hz:z∈S):
      (c.s:ℤ)*VJ f.WF f.k (Az z)+2*(c.f:ℤ)*((F.Bmv.card:ℤ) -(Az z ∩ F.Bmv).card)<=c.BSu+1:=by
    have hg1:VJ f.WF f.k (Az z)<=gb -1:=by have:=O1 z hz;omega
    have h1:(c.s:ℤ)*VJ f.WF f.k (Az z)<=(c.s:ℤ)*(gb -1):=
      mul_le_mul_of_nonneg_left hg1 (Int.natCast_nonneg c.s)
    have h2:2*(c.f:ℤ)*((F.Bmv.card:ℤ) -(Az z ∩ F.Bmv).card)<=2*(c.f:ℤ)*c.EYM:=by
      have hf1:(F.Bmv.card:ℤ) -(Az z ∩ F.Bmv).card<=(c.EYM:ℤ):=by omega
      exact mul_le_mul_of_nonneg_left hf1 (by positivity)
    linarith only [h1,h2,hgb]
  have deficit' (z:K) (hz:z∈S):
      (Vi Q' wY:ℤ) -(∑ i∈Az z,(YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
      2*(c.b:ℤ)*((Az z).card -(ubx.A:ℤ))<=c.BSu:=by
    obtain ⟨d⟩:=native z hz
    have ch:VJ f.WF f.k (Az z)=(f.WF:ℤ) -1048574 -∑ i∈Az z,(2*(f.k i:ℤ) -1):=uld.uz9 d Kw
    have ACC:three f ⊆ Az z:=by
      intro i hi;rw [<-d.ARs];exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have AdN:=Dzr c (marks:=marks) (F:=F) ACC Kw (fun i=>YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) order'
    have hsp:1<=2*(c.b*ACO+(c.r*(regular f).card+c.t*(three f).card)+c.f*F.Bmv.card):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have FRv:Vi Q' wY+2*c.r*(regular f).card<=c.W f F marks+c.s*(f.WF -1048574):=weight'
    unfold SG.W SG.AWV at FRv
    have I8h:1048574<=f.WF:=wf
    zify [hsp,I8h] at FRv
    have hcr:=AFp z hz
    have IiX:((2*((c.b:ℤ)*1476660+((c.r:ℤ)*(regular f).card+(c.t:ℤ)*(three f).card)+(c.f:ℤ)*F.Bmv.card) -1):ℤ)=
        2*(c.b:ℤ)*1476660+2*(c.r:ℤ)*(regular f).card+2*(c.t:ℤ)*(three f).card+2*(c.f:ℤ)*F.Bmv.card -1:=by ring
    have h2b:2*(c.b:ℤ)*(Az z).card -2*(c.b:ℤ)*1476660=2*(c.b:ℤ)*((Az z).card -(ACO:ℤ)):=by
      have:(ACO:ℤ)=1476660:=rfl;rw [this];ring
    have h2f:2*(c.f:ℤ)*F.Bmv.card -2*(c.f:ℤ)*(Az z ∩ F.Bmv).card=
        2*(c.f:ℤ)*((F.Bmv.card:ℤ) -(Az z ∩ F.Bmv).card):=by ring
    have hsc:(c.s:ℤ)*((f.WF:ℤ) -1048574) -(c.s:ℤ)*(∑ i∈Az z,(2*(f.k i:ℤ) -1))=
        (c.s:ℤ)*VJ f.WF f.k (Az z):=by rw [ch];ring
    have D7J:(Vi Q' wY:ℤ) -(∑ i∈Az z,(YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
        2*(c.b:ℤ)*((Az z).card -(ACO:ℤ))<=c.BSu:=by
      linarith only [FRv,IiX,h2b,h2f,hsc,hcr,AdN]
    have hA:(ACO:ℤ)<=(ubx.A:ℤ):=by decide
    have ATm:(0:ℤ)<=2*(c.b:ℤ):=by positivity
    nlinarith only [D7J,hA,ATm]
  have Ili:uhe.A1e c.b c.CZy c.pWt c.BSu q (c.Bci q) (c.BYl q) (c.usQ q)=true:=by
    rcases hq with rfl | rfl
    . exact P.FnG
    . exact P.FnH
  have AOE:AaN Kc Kl q (S \ E') P_ Az (c.BYl q):=
    AaN.lineOrder Q' c.b c.CZy (c.Bci q) c.pWt c.BSu (c.usQ q) Ili qn' (qd'.trans FKR) zc' qw'
      (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E',1,fun _=>S \ E',fun _=>c.BYl q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
  . intro z hz
    by_cases zz:z∈E'
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw [Fin.sum_univ_one]
    have BLY:(regular f).card<=2097152:=(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
    have I8O:E'.card<=2097152*(42*q):=loss'.trans (Nat.mul_le_mul BLY height)
    have I8e:2097152*(42*q)+c.BYl q<=
        5940000000000000000*q -500000000*q -ASq q -ASp q:=by
      unfold ASq ASp SG.BYl
      rcases hq with rfl | rfl<;>omega
    exact (Nat.add_le_add_right I8O _).trans I8e
theorem uyg {Kc Kl:I ->K} {q H:ℕ} (f:Model Kc Kl q)
    (height:UT q f.F<=H) (i:I) (hi:i∈Ccd f):
    ∃ L:AEG K,L ≠ 0/\ Bounds L 0 3 H/\
     (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K) ^ 1*L:=by
  have k:=(uir.mp hi).1
  obtain ⟨L,n,b,e⟩:=GAf f height i hi
  rw [k] at e
  exact ⟨L,n,b,e⟩
noncomputable def EWx {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):DQK f where
  Bmv:=uoD f
  S1:=uzf f
  S2:=upS f
  S4:=usc f
  S14:=uy4 f
  EzO:=MsL
  Ikr:=RsC
  IeD:=Se5
  Ifa ACX t:=Finset.mem_sdiff.mpr ⟨ACX,t⟩
  FpC h:=let ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp h).2;⟨kd,ex⟩
  FnT h:=(uir.mp (Finset.mem_inter.mp h).2).1
  Ine h:=(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  Ing h:=(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  Iyk height i hi:=uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  Iyl height i hi:=uxN f height i (Finset.mem_inter.mp hi).2
  Iym height i hi:=by
    have h2:=(Finset.mem_inter.mp hi).2
    obtain ⟨L,n,b,h⟩:=FWq f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L,n,b,h⟩
end ProximityPrize.SubmissionBinaryLower.ufn.SqCore
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVLow
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem EWW:
 PU 1048575 2725 5454 2726=
 ![3716901,6752370150,0,7080363153851175,14472262286471801700,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egd:
 PU 1048575 2725 5454 5454=
 ![11152065,37158474010,0,38963433380298175,149693092041699356500,0,0,0]:=AGB EWW (by decide+kernel)
private theorem Ege:
 PU 1048575 2725 5454 5455=
 ![11154790,37173336160,0,38979017455522975,149778087587975415700,0,0,0]:=AG9 Egd (by decide+kernel)
private theorem K6:
 PU 1048575 2725 5454 8179=
 ![14867602,60797338752,3374325944,63750549228487575,309001267988073514475,24119246110349170375,23001934059276,4598360360700]:=AI6 Ege (by decide+kernel)
private theorem L5:
 PU 1048575 2725 5454 8180=
 ![14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325]:=AG9 K6 (by decide+kernel)
theorem ufc:
 PU 1048575 2725 5454 8180=
 ![14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325]:=
 L5
private theorem EWV:
 PU 1048575 2724 5450 2725=
 ![3714175,6744941800,0,7072573975464100,14451036775367022325,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egb:
 PU 1048575 2724 5450 5451=
 ![11141162,37102751844,0,38905004528651512,149388714235232941219,0,0,0]:=AGB EWV (by decide+kernel)
private theorem Egc:
 PU 1048575 2724 5450 8175=
 ![14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800]:=AI6 Egb (by decide+kernel)
theorem ufa:
 PU 1048575 2724 5450 8175=
 ![14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800]:=
 Egc
private abbrev cfg:SqCore.SG:=
 ⟨1704,2725,1021,50,204,5454,16354,17334298846,211184591,749235141,749349591,5939900000000000000,5556493,34317,35124,271014,
  ⟨true,771,10667244308,104,155,427930,7926079619,18591226775,0,0⟩,⟨true,771,10667244308,104,155,427930,7926079619,33220495379,0,0⟩,
  14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325,
  14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800,
  3828750,55260997085,
  4770940876,10905762156276,4777030804,10922447813082,4783125160,10939150812150,4784577820,10944758563970,13471329074,38974869874227,13497311950,39072608443850,5095049895,11802639216420,5074573100,11743949032950,6122220270,14731848249555,6106366560,14683657992165,6113380506,14704104308391⟩
private theorem cert:SqCore.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
 cfg.AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (uoD f).card (upS f).card MW
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f (SqCore.EWx f) d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 SqCore.uzX cert hq f (SqCore.EWx f) ((upS f).card:ℤ) rfl ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8576294925 2725 8571052050 2724 9314841663 (-2042) (-1942) 408=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2923254065415516443261) 11127017635023950 17475946273905918 8343768374730510 (-9805830198640022) (-781774332756150) 375622001475908 406106425547976 (-2781746351263675)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2924202959727692044513) 11127017085527700 17476239197090554 8344061748897490 (-9805503892977946) (-781480507934498) 375348876514712 406106425547976 (-2781871064050347)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2924566030423309267025) 11126892372741028 17476519714963956 8344342266770892 (-9805237112512644) (-781199990061096) 375292827889664 406106425547976 (-2781621501102922)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5846508126929450707535) 22254035255196650 34951892524486730 16687536738324626 (-19611660384192180) (-1563548664468838) 751244002450384 812212850553924 (-5563492698814537)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5848405915553801910039) 22254034156204150 34952478370856002 16688123486658586 (-19611007772868028) (-1562961014825534) 750697752527992 812212850553924 (-5563742124387881)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5849132056945036355063) 22253784730630806 34953039406602806 16688684522405390 (-19610474211937424) (-1562399979078730) 750585655277896 812212850553924 (-5563242998493031)=true:=by decide+kernel
theorem EVi (q:ℕ) (hq:q=1\/q=2) (t k e n m v z ZJ f:ℤ)
 (hn:0<=n)
 (hm:0<=m)
 (hv:0<=v)
 (first:6*v<=k+e+4*(n+m))
 (pair:4*v+2*z<=k+e+6*(n+m))
 (AYb:6*v<=e+2*t+2*(n+m))
 (odd:5*v+z<=e+2*t+3*(n+m))
 (nf:0<=f)
 (O7:ZJ<=f)
 (US:k+5<=2*t)
 (BOJ:e<=2*t-1048576)
 (ef:1000000*t+1978040*n+988800*m-987960*v-163660*z<274041000000)
 (fc:f<=ZJ+m)
 (K2:ZJ<=3000)
 (K3:t+4*n+2*m-2*v-235680<=72240)
 (ratio:(t<240000) \/(2800<=4*t+3*(n+m)-z-1048576-4*v)):
 t<=313619/\
 v<=34317/\
 f<=35124/\
 t+4*n+2*m-2*v-235680<=72240/\
 cfg.AVA q t n m v ZJ f ZJ z:=by
 rcases ratio with tlo|gate
 . exfalso
   linarith only[hn,hv,AYb,BOJ,K3,tlo]
 . refine ⟨?_,?_,?_,?_,?_⟩
   . linarith only[hn,hm,first,pair,US,BOJ,ef]
   . linarith only[hn,first,pair,odd,US,BOJ,ef]
   . linarith only[hn,AYb,odd,BOJ,ef,fc,K2,K3]
   . linarith only[K3]
   . rcases hq with rfl|rfl
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,pair,odd,O7,US,BOJ,ef,K2,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,pair,odd,O7,US,BOJ,ef,K2,gate]
       . rw [SqCore.UH AKD]
         linarith only[hn,hv,AYb,O7,BOJ,K2,K3,gate]
       . rw [SqCore.UH AKE]
         linarith only[hn,hv,AYb,O7,BOJ,K2,K3,gate]
       . rw [SqCore.UH AKF]
         linarith only[hn,hv,AYb,nf,O7,BOJ,K3,gate]
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,pair,odd,O7,US,BOJ,ef,K2,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,pair,odd,O7,US,BOJ,ef,K2,gate]
       . rw [SqCore.UH AKG]
         linarith only[hn,hv,AYb,O7,BOJ,K2,K3,gate]
       . rw [SqCore.UH AKH]
         linarith only[hn,hv,AYb,O7,BOJ,K2,K3,gate]
       . rw [SqCore.UH AKI]
         linarith only[hn,hv,AYb,nf,O7,BOJ,K3,gate]
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5556493)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535)
  (C6N:(three f).card<=34317) (K5:(uoD f).card<=35124)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<72241)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 SqCore.DPj cert 72241 (by decide) hq f (SqCore.EWx f) ACs ALl height den red Kw C6N K5 S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uARVLow
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVHigh
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem EWW:
 PU 1048575 2590 5487 2591=
 ![3357936,5798036160,0,6079672867453920,11811284463246103080,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egd:
 PU 1048575 2590 5487 5487=
 ![10860024,36095219272,0,37848531935790520,145607732904853112320,0,0,0]:=AGB EWW (by decide+kernel)
private theorem Ege:
 PU 1048575 2590 5487 5488=
 ![10862614,36109430602,0,37863433577792515,145689498214518058885,0,0,0]:=AG9 Egd (by decide+kernel)
private theorem K6:
 PU 1048575 2590 5487 8078=
 ![14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560]:=AI6 Ege (by decide+kernel)
theorem ufc:
 PU 1048575 2590 5487 8078=
 ![14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560]:=
 K6
private theorem EWV:
 PU 1048575 2589 5483 2590=
 ![3355345,5791325470,0,6072636209042515,11793059517960564130,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egb:
 PU 1048575 2589 5483 5484=
 ![10849358,36040909668,0,37791584260333678,145311003647220632863,0,0,0]:=AGB EWV (by decide+kernel)
private theorem Egc:
 PU 1048575 2589 5483 8072=
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=AI6 Egb (by decide+kernel)
private theorem FXW:
 PU 1048575 2589 5483 8073=
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=AG9 Egc (by decide+kernel)
theorem ufa:
 PU 1048575 2589 5483 8073=
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=
 FXW
private abbrev cfg:SqCore.SG:=
 ⟨1732,2590,858,50,147,5487,15847,16674776973,218686173,723603465,723712245,5939900000000000000,5507171,4339,38866,158760,
  ⟨true,799,11116478464,96,149,427936,8206861628,19321242940,0,0⟩,⟨true,799,11116478464,96,149,427936,8206861628,34540135447,0,0⟩,
  14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560,
  14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090,
  3221790,44903134991,
  4740998395,10609473986790,4746979000,10625624052345,4752963926,10641790930911,4754464704,10647409843743,11565889754,31803124162917,11589361630,31887041393165,5059330254,11477802397743,5039147960,11420791066125,5682058420,13213663947170,5667034646,13169390690946,5673661169,13188125148507⟩
private theorem cert:SqCore.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
 cfg.AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (uoD f).card (upS f).card MW
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f (SqCore.EWx f) d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 SqCore.uzX cert hq f (SqCore.EWx f) ((upS f).card:ℤ) rfl ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8469340275 2590 8464097400 2589 8713863071 (-1716) (-1616) 294=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2715979252493234695424) 10275703742880540 16783241790774930 8121847789674290 (-9106058538279550) (-533292863942410) 305023297597900 229758572524320 (-2426980904125190)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2716716856391570352598) 10275703217450274 16783461797221146 8122068239005030 (-9105807166425250) (-533071972046900) 304850991742234 229758572524320 (-2427087981596460)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2716971824374317710583) 10275596139979004 16783674752563746 8122281194347630 (-9105606621067650) (-532859016704300) 304814506386334 229758572524320 (-2426873702554070)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5431958501233121057878) 20551407471560262 33566483558355820 16243695568124392 (-18212117063974708) (-1066585727147798) 610046594774204 459517144731120 (-4853961804896330)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5433433709029792372226) 20551406420699730 33566923571248252 16244136466785872 (-18211614320266108) (-1066143943356778) 609701983062872 459517144731120 (-4854175959838870)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5433943644995287088196) 20551192265757190 33567349481933452 16244562377471072 (-18211213229550908) (-1065718032671578) 609629012351072 459517144731120 (-4853747401754090)=true:=by decide+kernel
theorem EVi (q:ℕ) (hq:q=1\/q=2) (t k e n m v z ZJ f:ℤ)
 (hn:0<=n)
 (hv:0<=v)
 (AYb:6*v<=e+2*t+2*(n+m))
 (odd:5*v+z<=e+2*t+3*(n+m))
 (nf:0<=f)
 (O7:ZJ<=f)
 (BOJ:e<=2*t-1048576)
 (ef:1000000*t+1978040*n+988800*m-987960*v-163660*z<274041000000)
 (fc:f<=ZJ+m)
 (K2:ZJ<=3000)
 (glo:72240<=t+4*n+2*m-2*v-235680)
 (ratio:(t<240000) \/(2800<=4*t+3*(n+m)-z-1048576-4*v)):
 t<=264297/\
 v<=4339/\
 f<=38866/\
 t+4*n+2*m-2*v-235680<=80023/\
 cfg.AVA q t n m v ZJ f ZJ z:=by
 rcases ratio with tlo|gate
 . exfalso
   linarith only[hn,hv,AYb,odd,BOJ,ef,tlo]
 . refine ⟨?_,?_,?_,?_,?_⟩
   . linarith only[hn,hv,ef,glo,gate]
   . linarith only[hn,AYb,odd,BOJ,ef,glo]
   . linarith only[hn,hv,AYb,BOJ,ef,fc,K2,gate]
   . linarith only[hn,hv,AYb,BOJ,ef,gate]
   . rcases hq with rfl|rfl
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,hv,O7,ef,K2,glo,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,hv,O7,ef,K2,glo,gate]
       . rw [SqCore.UH AKD]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
       . rw [SqCore.UH AKE]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
       . rw [SqCore.UH AKF]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,hv,O7,ef,K2,glo,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,hv,O7,ef,K2,glo,gate]
       . rw [SqCore.UH AKG]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
       . rw [SqCore.UH AKH]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
       . rw [SqCore.UH AKI]
         linarith only[hn,hv,AYb,nf,O7,BOJ,glo,gate]
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5507171)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535)
  (C6N:(three f).card<=4339) (K5:(uoD f).card<=38866)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<80024)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 SqCore.DPj cert 80024 (by decide) hq f (SqCore.EWx f) ACs ALl height den red Kw C6N K5 S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uARVHigh
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVExc
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem EWW:
 PU 1048575 2607 5217 2608=
 ![3402136,5912912368,0,6200129129819416,12124352513361867988,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egd:
 PU 1048575 2607 5217 5218=
 ![10207711,32539725208,0,34120330534156471,125413159837021087108,0,0,0]:=AGB EWW (by decide+kernel)
private theorem Ege:
 PU 1048575 2607 5217 7824=
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=AI6 Egd (by decide+kernel)
private theorem K6:
 PU 1048575 2607 5217 7825=
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=AG9 Ege (by decide+kernel)
theorem ufc:
 PU 1048575 2607 5217 7825=
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=
 K6
private theorem EWV:
 PU 1048575 2606 5213 2607=
 ![3399528,5906113312,0,6192999813073744,12105766384605901084,0,0,0]:=
 AGC (by decide+kernel)
private theorem Egb:
 PU 1048575 2606 5213 5213=
 ![10192067,32461545184,0,34038352939275636,124998050449102133899,0,0,0]:=AGB EWV (by decide+kernel)
private theorem Egc:
 PU 1048575 2606 5213 5214=
 ![10194673,32475130262,0,34052597909045171,125072309476510719854,0,0,0]:=AG9 Egb (by decide+kernel)
private theorem FXW:
 PU 1048575 2606 5213 7820=
 ![13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440]:=AI6 Egc (by decide+kernel)
theorem ufa:
 PU 1048575 2606 5213 7820=
 ![13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440]:=
 FXW
private abbrev cfg:SqCore.SG:=
 ⟨1630,2607,977,470,488,5217,15645,16731012348,341317896,463994586,464104080,5939900000000000000,5556493,34317,135961,834724,
  ⟨true,1246,11038889246,97,100,427985,12797323422,23834115516,0,0⟩,⟨true,1246,11038889246,97,100,427985,12797323422,41270649808,0,0⟩,
  13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752,
  13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440,
  3504499,48388891172,
  4176034896,9131626288389,4181607705,9146232405750,4187184750,9160854393285,4188514015,9165763368930,11795244625,32646840735610,11819025680,32732421638796,7296878050,17980663117725,7271650167,17902134719493,7435937587,18402955914564,7418171232,18346699707471,7425930037,18370308620608⟩
private theorem cert:SqCore.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
 cfg.AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (uoD f).card (upS f).card MW
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f (SqCore.EWx f) d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 SqCore.uzX cert hq f (SqCore.EWx f) ((upS f).card:ℤ) rfl ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8204050800 2607 8198807925 2606 8911746607 (-1954) (-1014) 976=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-1656705243395984340706) 6305768263958922 9903556700357134 4728148617191824 (-5450803829634734) (-443328535615130) 1629500889496 774614835277976 (-1576736858123112)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-1657536244797198978101) 6305767761118155 9903813226867248 4728405556403268 (-5450302883244498) (-443071184015820) 776431826112 774614835277976 (-1576846058352240)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-1657854301716495711221) 6305658560889027 9904058911666000 4728651241202020 (-5450175388676466) (-442825499217068) 653715161024 774614835277976 (-1576627532159696)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-3313410483221538941980) 12611536514327553 19807113379370066 9456297224193536 (-10901607647521794) (-886657070274754) 3259001775088 1549229668886504 (-3153473712848000)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-3315072486023968216770) 12611535508646019 19807626432390294 9456811102616424 (-10900605754741322) (-886142367076134) 1552863648320 1549229668886504 (-3153692113306256)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-3315708599862561683010) 12611317108187763 19808117801987798 9457302472213928 (-10900350765605258) (-885650997478630) 1307430318144 1549229668886504 (-3153255060921168)=true:=by decide+kernel
theorem EVi (q:ℕ) (hq:q=1\/q=2) (t k e n m v z ZJ f:ℤ)
 (hn:0<=n)
 (hm:0<=m)
 (hv:0<=v)
 (first:6*v<=k+e+4*(n+m))
 (pair:4*v+2*z<=k+e+6*(n+m))
 (AYb:6*v<=e+2*t+2*(n+m))
 (odd:5*v+z<=e+2*t+3*(n+m))
 (AA0:4*ZJ<=t+2*(k+e+4*(n+m)-6*v))
 (O7:ZJ<=f)
 (US:k+5<=2*t)
 (BOJ:e<=2*t-1048576)
 (ef:1000000*t+1978040*n+988800*m-987960*v-163660*z<274041000000)
 (fc:f<=ZJ+m)
 (K7:3000<=ZJ)
 (ratio:(t<240000) \/(2800<=4*t+3*(n+m)-z-1048576-4*v)):
 t<=313619/\
 v<=34317/\
 f<=135961/\
 t+4*n+2*m-2*v-235680<=80023/\
 cfg.AVA q t n m v ZJ f ZJ z:=by
 rcases ratio with tlo|gate
 . exfalso
   linarith only[hn,hv,AYb,odd,BOJ,ef,tlo]
 . refine ⟨?_,?_,?_,?_,?_⟩
   . linarith only[hn,hm,first,pair,US,BOJ,ef]
   . linarith only[hn,first,pair,odd,US,BOJ,ef]
   . linarith only[hn,hv,pair,AA0,US,BOJ,ef,fc,gate]
   . linarith only[hn,hv,AYb,BOJ,ef,gate]
   . rcases hq with rfl|rfl
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,hv,pair,AA0,O7,US,BOJ,ef,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,hv,pair,AA0,O7,US,BOJ,ef,gate]
       . rw [SqCore.UH AKD]
         linarith only[hn,hv,AYb,O7,BOJ,ef,K7,gate]
       . rw [SqCore.UH AKE]
         linarith only[hn,hv,pair,O7,US,BOJ,ef,K7,gate]
       . rw [SqCore.UH AKF]
         linarith
     . unfold SqCore.SG.AVA
       refine ⟨?_,?_,?_,?_,?_⟩
       . apply SqCore.AVy _aw
         linarith only[hn,hv,pair,AA0,O7,US,BOJ,ef,gate]
       . apply SqCore.AVz _aw
         linarith only[hn,hv,pair,AA0,O7,US,BOJ,ef,gate]
       . rw [SqCore.UH AKG]
         linarith only[hn,hv,AYb,O7,BOJ,ef,K7,gate]
       . rw [SqCore.UH AKH]
         linarith only[hn,hv,pair,O7,US,BOJ,ef,K7,gate]
       . rw [SqCore.UH AKI]
         linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5556493)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535)
  (C6N:(three f).card<=34317) (K5:(uoD f).card<=135961)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<80024)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 SqCore.DPj cert 80024 (by decide) hq f (SqCore.EWx f) ACs ALl height den red Kw C6N K5 S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uARVExc

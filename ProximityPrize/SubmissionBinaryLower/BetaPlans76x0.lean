import ProximityPrize.SubmissionBinaryLower.BPFix77c
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.BP76Core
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
noncomputable def SG.ABd (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (D1n:Bool:=true):ℕ:=
  c.b+(if i∈regular f then c.r else 0)+(if i∈three f then c.t else 0)+(if i∈uhD f then c.f else 0)
noncomputable def SG.ATl (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (D1n:Bool:=true):ℕ:=
  (if i∈regular f then c.r else 0)+(if i∈uhD f then c.f else 0)
noncomputable def SG.W (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (D1n:Bool:=true):ℕ:=
  c.AWV (regular f).card (three f).card (uhD f).card
abbrev Ayx (LG AyX Ata:ℕ):=Fin LG ⊕ Fin AyX ⊕ Fin Ata
def ui7 {LG AyX Ata:ℕ}:Ayx LG AyX Ata ->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def SG.CLv (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X])
    (s J T H:ℕ) (marks:Bool:=true):Prop:=
  (∑ i,Fintype.card (sS (c.ABd f i marks) s q T))+
   (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) s c.r J q (T+s*H))+
   Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>c.f))+
   Fintype.card (AJh wY (c.W f marks -f.WF) (s -1) q (T -UT q f.F) (J -4) d.natDegree (AND d))<
  Fintype.card (AJh wY (c.W f marks) s q T J d.natDegree (AND d))+
   (∑ i,Fintype.card (sS (c.ABd f i marks -f.k i) (s -1) q (T -H)))+
   Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>c.f) ui7)
def SG.AYk (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
  c.CLv f d c.s c.J (c.AZz q) (UT q f.F) marks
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
   f*(3*c.ufrV*(T+1)+c.uf7V*H) -Ts*(2*c.ufrV*(T+1))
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
def SG.Aek (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (D1n:Bool:=true):Prop:=
  c.AVA q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3)
   (VF f) (uhD f).card (uh6 f).card MW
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
  let r4K:ℤ:= -(2*c.ufrV*(T+1))
  let kC:=sA+sB -cA*(2 -5242874) -cB+dA*w0 -2*(2097152*pcC+2097152*C2d)
  let kT:=cA
  let kN0:=dA*wR -2*((pc0 -pcC) -C2d)
  let kN1:=dA*wR -2*((pcA -pcC) -C2d)
  let kN3:=dA*w3 -2*((pc3 -pcC) -C2d)
  let kE:=dA*wR -2*(-C2d)
  let kF:=dA*wF -2*fK
  let kR4:= -(2*r4K)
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
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wF=true) (n₀ LG Lc E f MW:ℤ)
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
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wF=true) (t n₀ LG Lc E f MW:ℤ)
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
    2*(c.b*ACO+c.t*96471+c.f*45000) -1+c.s*(5671550 -1048574)<=c.pWt/\
    2097152*42+c.CHX<=5940000000000000000 -500000000 -80000000000000 -4000000000000/\
    (c.CHX<=5940000000000000000 -500000000 -80000000000000 -4000000000000)/\
    (2:ℕ)*(2097152*42+c.CHX)<=2*5940000000000000000 -2*500000000 -160000000000000 -8000000000000/\
    (  let checkUzh (q H:ℕ):Prop:=
       let T:ℤ:=c.aux1*q
       SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
         (c.ufrV*(T+1)+c.uzaV*H)<=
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
private theorem Dzr (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
    {Az:Finset I} (ACC:three f ⊆ Az) (Kw:∀ i,f.k i<=3)
    (L:I ->ℕ) (low:∀ i,ALw (c.ABd f i marks) (f.k i) c.s<=
     L i+(if i∈regular f then 2*c.r else 0)):
    (2*(c.b:ℤ))*Az.card+2*c.t*(three f).card+
     2*c.f*(Az ∩ uhD f).card+c.s*(∑ i∈Az,(2*(f.k i:ℤ) -1))<=
     ∑ i∈Az,(L i:ℤ):=by
  have site (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0)+
       (if i∈uhD f then (2*(c.f:ℤ)) else 0)+c.s*(2*(f.k i:ℤ) -1)<=L i:=by
    have h:=BfO c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈uhD f then c.f else 0) (L i) (Kw i)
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
private theorem ueH (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
    (i:I) (UZ:i∈regular f):f.k i=2/\
     yN (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0/\ c.ABd f i marks=c.b+c.r/\ c.ATl f i marks=c.r:=by
  have h:=(Finset.mem_filter.mp UZ).2
  have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ) ≠ 3) (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hs:i ∉ uhD f:=by
    intro hi
    rcases Finset.mem_union.mp (u2y hi) with ht | ACX
    . exact h.2 (ukj.mp ht).2.1
    . exact (by decide:(2:ℕ) ≠ 1) (h.1.symm.trans (uir.mp ACX).1)
  exact ⟨h.1,h.2,by simp [SG.ABd,UZ,hn,hs],by simp [SG.ATl,UZ,hs]⟩
private theorem uyf (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
    (i:I) (UZ:i∈uhD f):c.ATl f i marks=c.f:=by
  have ex:yY f i:=by
    rcases Finset.mem_union.mp (u2y UZ) with ht | ACX
    . exact (ukj.mp ht).2.1
    . exact (uir.mp ACX).2.1
  have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
  simp [SG.ATl,hr,UZ]
private theorem uyg {Kc Kl:I ->K} {q H:ℕ} (f:Model Kc Kl q)
    (height:UT q f.F<=H) (i:I) (hi:i∈Ccd f):
    ∃ L:AEG K,L ≠ 0/\ Bounds L 0 3 H/\
     (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K) ^ 1*L:=by
  have k:=(uir.mp hi).1
  obtain ⟨L,n,b,e⟩:=GAf f height i hi
  rw [k] at e
  exact ⟨L,n,b,e⟩
private theorem uy5 (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (vK:4<=J+s)
    (height:UT q f.F<=H) (wf:wY -1<=f.WF) (AN3:c.CLv f d s J T H marks):
    ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q ≠ 0/\ Q.natDegree<=J+4*s/\
     E.card<=(regular f).card*H/\ (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
     Vi Q wY+2*c.r*(regular f).card<=c.W f marks+s*(f.WF -(wY -1))/\
     (∀ i,ALw (c.ABd f i marks) (f.k i) s<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+
      (if i∈regular f then 2*c.r else 0))/\
     ∀ z ∉ E,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=wY ->ABm (ZG f.F z) P=0 ->
      (∀ i,i∈AGy↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
      c.W f marks<(∑ i,if i∈AGy then 2*c.ABd f i marks else 2*c.ATl f i marks) ->
      BCHKSSubstitutionVanish.triEval Q z P=0:=by
  obtain ⟨r,rmem,ronto⟩:=enum (regular f)
  obtain ⟨AdM,mem₁,onto₁⟩:=enum (ukc f)
  obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
  obtain ⟨Af5,mem₂,onto₂⟩:=enum (uiB f)
  let e:Ayx (ukc f).card (uiB f).card (uh6 f).card ->I:=Sum.elim AdM (Sum.elim Af5 e₄)
  have tails (i:Ayx (ukc f).card (uiB f).card (uh6 f).card):
      ∃ rr:ℕ,rr<=5/\ ∃ L:AEG K,L ≠ 0/\ Bounds L 0 (ui7 i) H/\
       (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=(X:AEG K) ^ rr*L:=by
    cases i with
    | inl a=>exact ⟨1,by decide,uyg f height (AdM a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
    | inr t=>cases t with
      | inr cc=>
        have hi:=(Finset.mem_inter.mp (mem₄ cc)).2
        obtain ⟨L,n,b,h⟩:=FWq f height (e₄ cc) hi
        rw [(uir.mp (Finset.mem_filter.mp hi).1).1] at h
        exact ⟨1,by decide,L,n,b,h⟩
      | inl bb=>exact uxN f height (Af5 bb) (Finset.mem_inter.mp (mem₂ bb)).2
  choose er erle L Ln Lb Lf using tails
  have K2:(∑ j:Fin (regular f).card,Fintype.card (ubo.ARz (c.ABd f (r j) marks) s c.r J q (T+s*H)))=
      (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) s c.r J q (T+s*H)):=by
    simp only [fun i=>(ueH c (marks:=marks) f _ (rmem i)).2.2.1,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have budget:
      (∑ i,Fintype.card (sS (c.ABd f i marks) s q T))+
       (∑ j,Fintype.card (ubo.ARz (c.ABd f (r j) marks) s c.r J q (T+s*H)))+
       Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>c.f))+
       Fintype.card (AJh wY (c.W f marks -AAE wY f.F) (s -1) q (T -UT q f.F) (J -4) d.natDegree (AND d))<
      Fintype.card (AJh wY (c.W f marks) s q T J d.natDegree (AND d))+
       (∑ i,Fintype.card (sS (c.ABd f i marks -f.k i) (s -1) q (T -H)))+
       Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>c.f) ui7):=by
    rw [K2,f.fw];exact AN3
  have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi;exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.ATl f i marks ≠ 0):
      (∃ j,r j=i/\ c.r=c.ATl f i marks) \/(∃ j,e j=i/\ c.f=c.ATl f i marks):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases hf:i∈uhD f
    . have Bfi:=(uyf c (marks:=marks) f i hf).symm
      rw [ur5] at hf
      rcases Finset.mem_union.mp hf with AM1 | ACX
      . obtain ⟨j,hj⟩:=onto₂ i AM1;exact Or.inr ⟨Sum.inr (Sum.inl j),hj,Bfi⟩
      . by_cases tt:i∈uh6 f
        . obtain ⟨j,hj⟩:=onto₄ i tt;exact Or.inr ⟨Sum.inr (Sum.inr j),hj,Bfi⟩
        obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨ACX,tt⟩);exact Or.inr ⟨Sum.inl j,hj,Bfi⟩
    . simp [SG.ATl,hr,hf] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩:=M8B (W:=c.W f marks)
    (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k
    (fun i=>c.ABd f i marks) (fun i=>c.ATl f i marks)
    (fun _=>c.r) (fun _=>c.f) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun i=>(ueH c (marks:=marks) f _ (rmem i)).1)
    (fun i=>(ueH c (marks:=marks) f _ (rmem i)).2.1)
    L ui7 (fun i=>by cases i<;>simp [ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (c.W f marks) (by simp)
    (by intro u ACX AM1;simp) (by
      intro i
      cases i with
      | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
      | inr tt=>cases tt with
        | inr cc=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ cc)).2).1).2.1
        | inl bb=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ bb)).2).2.1)
    (by
      have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
        Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
      simpa only [empty,add_zero] using budget)
  rw [Fintype.card_fin] at XC
  refine ⟨Q,E,qn,qd,XC,AAq,wt,ord,?_⟩
  intro z hz P AGy hp hf UZ load
  exact van z hz P AGy hp hf UZ isCoprime_one_left load
private theorem uzF (c:SG) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (T H:ℕ)
    (Kw:∀ i,f.k i<=3):
    (∑ i,c.AMd q T H (c.ABd f i marks) (f.k i))=
      let cc:=c.AMd q T H c.b 2
      let aa:=c.AMd q T H c.b 1
      2097152*cc+(count f.k 0:ℤ)*(c.AMd q T H c.b 0 -cc)+(count f.k 1:ℤ)*(aa -cc)+
       (count f.k 3:ℤ)*(c.AMd q T H (c.b+c.t) 3 -cc)+
       ((regular f).card:ℤ)*(c.AMd q T H (c.b+c.r) 2 -cc)+
       ((uiB f).card:ℤ)*(c.AMd q T H (c.b+c.f) 2 -cc)+
       ((uno f).card:ℤ)*(c.AMd q T H (c.b+c.f) 1 -aa):=by
  let cc:=c.AMd q T H c.b 2
  let aa:=c.AMd q T H c.b 1
  have term (i:I):
      c.AMd q T H (c.ABd f i marks) (f.k i)=
      cc+(if f.k i=0 then c.AMd q T H c.b 0 -cc else 0)+
       (if f.k i=1 then aa -cc else 0)+(if f.k i=3 then c.AMd q T H (c.b+c.t) 3 -cc else 0)+
       (if i∈regular f then c.AMd q T H (c.b+c.r) 2 -cc else 0)+
       (if i∈uiB f then c.AMd q T H (c.b+c.f) 2 -cc else 0)+
       (if i∈uno f then c.AMd q T H (c.b+c.f) 1 -aa else 0):=by
    have hi:=Kw i
    by_cases deep:i∈uiB f
    . obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
      have nr:i ∉ regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
      have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ) ≠ 1) (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
      simp [SG.ABd,ur5,three,kd,nr,deep,ns,cc]
    by_cases sh:i∈uno f
    . obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
      simp [SG.ABd,ur5,three,regular,kd,deep,sh,cc,aa]<;>ring
    interval_cases k:f.k i<;>
      simp [SG.ABd,ur5,regular,three,deep,sh,k,cc,aa]<;>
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
      (c.ufrV*(T+1)+c.uzaV*0)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T 0 -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T 0+
      (3*c.ufrV*(T+1)+c.uf7V*0))
    (hr:SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T M -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T M+
      (c.ufrV*(T+1)+c.uzaV*M)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T M -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T M+
      (3*c.ufrV*(T+1)+c.uf7V*M)):
    SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H)<=
    SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H):=by
  have h1:=mul_nonneg (show 0<=M -H by omega) (sub_nonneg.mpr hl)
  have h2:=mul_nonneg h0 (sub_nonneg.mpr hr)
  have ACa:M*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H)))=
      (M -H)*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T 0 -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T 0+
      (3*c.ufrV*(T+1)+c.uf7V*0)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T 0 -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T 0+
      (c.ufrV*(T+1)+c.uzaV*0)))+
      H*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T M -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T M+
      (3*c.ufrV*(T+1)+c.uf7V*M)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T M -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T M+
      (c.ufrV*(T+1)+c.uzaV*M))):=by
    unfold SG.pcVal;ring
  have hnn:0<=M*((SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*(T+1)+c.uf7V*H)) -
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
      (c.ufrV*(T+1)+c.uzaV*H))):=by
    rw [ACa];exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)
theorem uzX {c:SG} (P:Cert c) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (height:UT q f.F<=42*q)
    (Kw:∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass:c.Aek f d.natDegree marks):c.AYk f d marks:=by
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
  let nR:=(regular f).card;let Ata:=(uh6 f).card;let nF:=(uhD f).card
  let nE:=VF f;let wt:=c.W f marks
  have part:n₀+LG+Lc+nR+nE=2097152:=uzH Kw
  have EXg:(n₀:ℤ)+LG+Lc+nR+nE=2097152:=by exact_mod_cast part
  have weight:(wt:ℤ)=c.AA7 n₀ LG Lc nE nF:=
    EqG ACO c.b c.r c.t c.f n₀ LG Lc nE nF nR CHM hb1 part
  have sr0:=pass.1
  have cr0:=pass.2.1
  rw [<-weight] at sr0 cr0
  have sr:1048575*(c.J+c.s)+c.s*MW<=wt:=by
    zify;linarith only [sr0]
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
    have hh:h+42<=h+42:=le_rfl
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
  have hseedEq (i:I):(Fintype.card (sS (c.ABd f i marks) c.s q T):ℤ) -
      Fintype.card (sS (c.ABd f i marks -f.k i) (c.s -1) q (T -H))=
      c.AMd q T H (c.ABd f i marks) (f.k i):=by
    have hm:c.ABd f i marks<=12000:=by unfold SG.ABd;split_ifs<;>omega
    have AQ2:=Nat.sub_le (c.ABd f i marks) (f.k i)
    have hp1:q*(c.s+2*c.ABd f i marks)<=T+1:=by
      have h1:q*(c.s+2*c.ABd f i marks)<=q*(c.s+24000):=Nat.mul_le_mul_left q (by omega)
      have h2:q*(c.s+24000)<=q*c.aux1:=Nat.mul_le_mul_left q hs24k
      dsimp only [T,SG.AZz];rw [Nat.mul_comm c.aux1 q];omega
    have hp2:q*(c.s -1+2*(c.ABd f i marks -f.k i))<=T -H+1:=by
      have h1:q*(c.s -1+2*(c.ABd f i marks -f.k i))+42*q<=q*(c.s+24000)+42*q:=by
        have:=Nat.mul_le_mul_left q (show c.s -1+2*(c.ABd f i marks -f.k i)<=c.s+24000 by omega)
        omega
      have h2:q*(c.s+24000)+42*q<=c.aux1*q:=by
        have h3:(c.s+24000+42)*q<=c.aux1*q:=by
          have:c.s+24000+42<=c.aux1:=by omega
          exact Nat.mul_le_mul_right q this
        have h4:q*(c.s+24000)+42*q=(c.s+24000+42)*q:=by ring
        omega
      dsimp only [T,SG.AZz];omega
    have a:=udb (c.ABd f i marks) c.s q T hp1
    have b:=udb (c.ABd f i marks -f.k i) (c.s -1) q (T -H) hp2
    unfold SG.AMd;zify [hT] at a b;omega
  have p:=uzF c (marks:=marks) f T H Kw
  have IuY:((∑ i,Fintype.card (sS (c.ABd f i marks) c.s q T):ℕ):ℤ) -
      ((∑ i,Fintype.card (sS (c.ABd f i marks -f.k i) (c.s -1) q (T -H)):ℕ):ℤ)=
      ∑ i,c.AMd q T H (c.ABd f i marks) (f.k i):=by
    simp only [Nat.cast_sum, <-Finset.sum_sub_distrib,hseedEq]
  rw [<-IuY] at p
  have ex:=Bcj c FRf (ukc f).card (uiB f).card (uh6 f).card T H hT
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
  have positive:=uzJ c q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF Ata MW pass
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
      (c.ufrV*((T:ℤ)+1)+c.uzaV*H)<=
      SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
      (3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
    obtain ⟨u10,FWP,u20,DJ8⟩:=huzhAll
    rcases hq with rfl | rfl
    . dsimp only [T,SG.AZz] at*;push_cast at*
      exact GTM c 1 (c.aux1*1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 FWP
    . dsimp only [T,SG.AZz] at*;push_cast at*
      exact GTM c 2 (c.aux1*2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 DJ8
  have CiM:=mul_le_mul_of_nonneg_left I8f (Int.natCast_nonneg (uiB f).card)
  have Iid:c.uzaV<=c.uf7V:=by
    have h1:=ErB c;have h2:=GW5 c
    rw [<-h1, <-h2]
    apply Finset.sum_le_sum;intro i _
    have hs0:(0:ℤ)<=(c.s:ℤ)+2*i+1:=by positivity
    have hi0:(0:ℤ)<=(i:ℤ):=Int.natCast_nonneg i
    nlinarith only [hs0,hi0]
  have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (mul_nonneg (sub_nonneg.mpr Iid) (Int.natCast_nonneg H))
  unfold SG.AYk SG.CLv
  rw [<-Int.ofNat_lt, <-sub_pos]
  simp only [Nat.cast_add,Nat.cast_mul,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  rw [rr]
  unfold SG.ACW SG.affineDebtVal at positive
  have Ilf:(2097152:ℤ) -n₀ -LG -Lc -nE=nR:=by omega
  have I8b:t+5242874=(f.WF:ℤ):=by dsimp only [t];ring
  rw [<-weight,Ilf,I8b] at positive
  have IiK:(nF:ℤ)=(uiB f).card+(uno f).card:=by
    dsimp only [nF];rw [HCo,Nat.cast_add]
  have IiN:((uno f).card:ℤ)=(ukc f).card+(uh6 f).card:=by
    rw [HC0,Nat.cast_add]
  rw [IiK] at positive
  have FGq:((uiB f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      ((uno f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H) -
      ((uh6 f).card:ℤ)*(2*c.ufrV*((T:ℤ)+1))=
      ((uiB f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      ((ukc f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      ((uh6 f).card:ℤ)*(c.ufrV*((T:ℤ)+1)+c.uzaV*H)+
      ((uh6 f).card:ℤ)*((c.uf7V -c.uzaV)*H):=by
    rw [IiN];ring
  have FGo:(((uiB f).card:ℤ)+(uno f).card)*
      (SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)=
      ((uiB f).card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)+
      ((uno f).card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H):=add_mul ..
  have FGp:(((uiB f).card:ℤ)+(uno f).card)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)=
      ((uiB f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H)+
      ((uno f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=add_mul ..
  have FKH:((uiB f).card:ℤ)*
      (SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H+
        (c.ufrV*((T:ℤ)+1)+c.uzaV*H))=
      ((uiB f).card:ℤ)*(SG.pcVal c.A7T c.A7S c.B5X c.B5Q q T H -SG.pcVal c.AsP c.AsO c.BtM c.BtG q T H)+
      ((uiB f).card:ℤ)*(c.ufrV*((T:ℤ)+1)+c.uzaV*H):=mul_add ..
  have FKI:((uiB f).card:ℤ)*
      (SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H+
        (3*c.ufrV*((T:ℤ)+1)+c.uf7V*H))=
      ((uiB f).card:ℤ)*(SG.pcVal c.A7T c.A7S c.BdL c.BdJ q T H -SG.pcVal c.AsP c.AsO c.BeI c.BeA q T H)+
      ((uiB f).card:ℤ)*(3*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=mul_add ..
  dsimp only [T,H,h,MW,n₀,LG,Lc,nR,nF,Ata,nE,wt,SG.AZz,wY] at src cof p ex positive CiM hn FGq FGo FGp FKH FKI ⊢
  push_cast at src cof p ex positive CiM hn FGq FGo FGp FKH FKI ⊢
  linarith only [src,cof,p,ex,positive,CiM,hn,FGq,FGo,FGp,FKH,FKI]
theorem Dmd {c:SG} (P:Cert c) {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
    (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
    (K3:count f.k 1<=262535)
    (S:Finset K) (P_:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P_ z) (Az z)))
    (AFp:∀ z∈S,(c.s:ℤ)*VJ f.WF f.k (Az z)+
      2*(c.f:ℤ)*(((uhD f).card:ℤ) -(Az z ∩ uhD f).card)<=c.BSu+1)
    (AN3:c.AYk f den marks):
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
  obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 c f den red
    c.s c.J (c.AZz q) H hs1 hT FRf le_rfl wf AN3
  have comb:(uhD f).card<=45000:=by rw [u2x];exact min_le_left _ _
  have qw':Vi Q' wY<=c.pWt:=by
    have CPN:=weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right ALl 1048574)) _)
    have AGG:1<=2*(c.b*ACO+(c.r*(regular f).card+c.t*(three f).card)+c.f*(uhD f).card):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have GcX:1<=2*(c.b*ACO+c.t*96471+c.f*45000):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have h3:(three f).card<=96471:=by omega
    have hmt:c.t*(three f).card<=c.t*96471:=Nat.mul_le_mul_left c.t h3
    have hmf:c.f*(uhD f).card<=c.f*45000:=Nat.mul_le_mul_left c.f comb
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
    exact root' z he (P_ z) (Az z) pd onF SP (uxb c hb1 (regular f) (uhD f) (three f) (Az z) (uhD f) hup (fun _ _=>Iff.rfl) (many z hz))
  have deficit' (z:K) (hz:z∈S):
      (Vi Q' wY:ℤ) -(∑ i∈Az z,(YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
      2*(c.b:ℤ)*((Az z).card -(ubx.A:ℤ))<=c.BSu:=by
    obtain ⟨d⟩:=native z hz
    have ch:VJ f.WF f.k (Az z)=(f.WF:ℤ) -1048574 -∑ i∈Az z,(2*(f.k i:ℤ) -1):=uld.uz9 d Kw
    have ACC:three f ⊆ Az z:=by
      intro i hi;rw [<-d.ARs];exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have AdN:=Dzr c (marks:=marks) ACC Kw (fun i=>YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) order'
    have hsp:1<=2*(c.b*ACO+(c.r*(regular f).card+c.t*(three f).card)+c.f*(uhD f).card):=by
      have:1<=c.b*ACO:=Nat.mul_pos hb1 CHM;omega
    have FRv:Vi Q' wY+2*c.r*(regular f).card<=c.W f marks+c.s*(f.WF -1048574):=weight'
    unfold SG.W SG.AWV at FRv
    have I8h:1048574<=f.WF:=wf
    zify [hsp,I8h] at FRv
    have hcr:=AFp z hz
    have IiX:((2*((c.b:ℤ)*1476660+((c.r:ℤ)*(regular f).card+(c.t:ℤ)*(three f).card)+(c.f:ℤ)*(uhD f).card) -1):ℤ)=
        2*(c.b:ℤ)*1476660+2*(c.r:ℤ)*(regular f).card+2*(c.t:ℤ)*(three f).card+2*(c.f:ℤ)*(uhD f).card -1:=by ring
    have h2b:2*(c.b:ℤ)*(Az z).card -2*(c.b:ℤ)*1476660=2*(c.b:ℤ)*((Az z).card -(ACO:ℤ)):=by
      have:(ACO:ℤ)=1476660:=rfl;rw [this];ring
    have h2f:2*(c.f:ℤ)*(uhD f).card -2*(c.f:ℤ)*(Az z ∩ uhD f).card=
        2*(c.f:ℤ)*(((uhD f).card:ℤ) -(Az z ∩ uhD f).card):=by ring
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
theorem DPj {c:SG} (P:Cert c) (gb:ℤ) (hgb:(c.s:ℤ)*(gb -1)+2*(c.f:ℤ)*45000<=c.BSu+1)
    {Kc Kl:I ->K} {q:ℕ} {marks:Bool} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
    (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
    (BIY:count f.k 1<=262535)
    (S:Finset K) (P_:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P_ z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<gb)
    (AN3:c.AYk f den marks):
    AFe Kc Kl q S P_ Az
     (5940000000000000000*q -500000000*q -ASq q -ASp q):=by
  have comb:(uhD f).card<=45000:=by rw [u2x];exact min_le_left _ _
  refine Dmd P hq f ACs ALl height den red Kw ev BIY S P_ Az native ?_ AN3
  intro z hz
  have hg:VJ f.WF f.k (Az z)<=gb -1:=by have:=O1 z hz;omega
  have hf1:((uhD f).card:ℤ) -(Az z ∩ uhD f).card<=45000:=by
    have:(uhD f).card<=45000:=comb;omega
  have hs0:(0:ℤ)<=c.s:=Int.natCast_nonneg c.s
  have hf0:(0:ℤ)<=2*(c.f:ℤ):=by positivity
  nlinarith only [hg,hf1,hs0,hf0,hgb]
end ProximityPrize.SubmissionBinaryLower.ufn.BP76Core
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfLow76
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
private theorem Bcu:
  PU 1048575 3316 6440 3317=![5502903,12165084232,0,12755997116027284,31727353826838862129,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 3316 6440 6441=![15863649,62709984374,0,65756098606897862,299123856090283649681,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 3316 6440 9757=![21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 3316 6440 9757=![21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856]:=
 Bcw
private theorem Bcq:
  PU 1048575 3315 6436 3316=![5499586,12154085060,0,12744463664746970,31689108902393340905,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 3315 6436 6436=![15843946,62588013020,0,65628202532212970,298322735241647912705,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 3315 6436 6437=![15847261,62609348360,0,65650574230860515,298466719494143512325,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 3315 6436 9751=![21341873,104046963101,6074291909,109101008964812070,629665630470960278000,51551913029104557695,49163796705579,10069653979255]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 3315 6436 9752=![21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 3315 6436 9752=![21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1990,3316,1331,1,253,6440,19704,21229858157,122249999,1291865293,1292004565,5939915999411919616,
  ⟨true,447,11046364535,123,260,427825,4597032618,15641300001,0,0⟩,⟨true,447,11046364535,123,260,427825,4597032618,28985172761,0,0⟩,
  21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856,
  21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480,
  5916295,103035678130,
  7865427570,21502713153285,7874000160,21530687543235,7882578055,21558686553690,7884559100,21567882564580,24363185870,85859676854855,24401745997,86036367769451,7893144292,21595916772386,7865427570,21502713153285,10228488226,29480552875499,10206072756,29399192142750,10216019389,29433805184643⟩
private theorem cert:BP76Core.Cert cfg:=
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
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 10229897700 3316 10224654825 3315 11459725423 (-2662) (-2660) 506=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-7215095294443666642156) 27570722175838734 42038997672561958 19876084064209558 (-24403982850232730) (-2273122902667562) 945757148275126 4665995241097432 (-7102540885661360)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-7216912482137735885698) 27570721386189396 42039566955134792 19876653981546622 (-24403410719225330) (-2272552350958838) 945262499031070 4665995241097432 (-7102765634584648)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-7217634096749143476640) 27570496637266108 42040108468055224 19877195494467054 (-24402869613151570) (-2272010838038406) 945159566823054 4665995241097432 (-7102315933314736)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-14430190583302385127134) 55141444330335594 84077995312582548 39752168113033538 (-48807965681574880) (-4546245803575522) 1891514295818070 9331990478583036 (-14205081765824792)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-14433824958690523614218) 55141442751036918 84079133877728216 39753307947707666 (-48806821419560080) (-4545104700158074) 1890524997329958 9331990478583036 (-14205531263671368)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-14435268187913338796102) 55140993253190342 84080216903569080 39754390973548530 (-48805739207412560) (-4544021674317210) 1890319132913926 9331990478583036 (-14204631861131544)=true:=by decide+kernel
theorem OR7 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=265680)
  (CRw:3997610*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E)
  (hX0:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6231389*n₀+3014636*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+273582*f+609342*Ts)
  (hX2:3936928*Lc+383376*E+1013588*MW+1048566601344<=4000146*t+6241389*n₀+3024636*LG+113582*f+449342*Ts)
  (hB0:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+215806*f+853750*Ts)
  (hB1:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+215806*f+853750*Ts)
  (hB2:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+215806*f+853750*Ts)
  (hB3:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+11358*f+44934*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem OUJ (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=265680)
  (CRw:3997610*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E)
  (hX0:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hF0:393693*Lc+38338*E+1250056*MW+1101013489280<=4000000*t+11839362*n₀+5727531*LG+11358*f+853750*Ts)
  (hF1:393693*Lc+728414*E+700141*MW+1101014800000<=4000000*t+11839362*n₀+3071589*LG+11358*f+853750*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem OR8 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=265680)
  (CRw:3997610*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E)
  (hX0:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+280376*E+989188*MW+1050266343040<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hB0:393693*Lc+586210*E+1659760*MW+1101014013568<=4000000*t+11839362*n₀+4862060*LG+215806*f+853750*Ts)
  (hB1:393693*Lc+38338*E+763068*MW+1101014013568<=4000000*t+6350769*n₀+2779489*LG+11358*f+44934*Ts)
  (hB2:393693*Lc+38338*E+1689698*MW+1101014800000<=4000000*t+7440737*n₀+5727531*LG+215806*f+853750*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem OXc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=265680)
  (CRw:3997610*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E)
  (hX0:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+153582*f+489342*Ts)
  (hX2:3936928*Lc+271000*E+979588*MW+1051105203840<=4000250*t+6291493*n₀+3014740*LG+113582*f+449342*Ts)
  (hX3:3856928*Lc+194000*E+1083588*MW+1049008051840<=4000250*t+6371493*n₀+3094740*LG+113582*f+449342*Ts)
  (hB0:393693*Lc+728414*E+1782685*MW+1101015586432<=4000000*t+7271588*n₀+4827139*LG+11358*f+44934*Ts)
  (hF0:39369*Lc+72841*E+611755*MW+1101014013568<=4000000*t+13816017*n₀+1850983*LG+1136*f+85374*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem OR6 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=265680)
  (CRw:3997610*262144+10000000+1003588*MW<=4000000*t+6291243*n₀+3002490*LG-3936928*Lc+113582*f+449342*Ts-283376*E)
  (hX0:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+113582*f+449342*Ts)
  (hX1:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+153582*f+489342*Ts)
  (hX2:3936928*Lc+383376*E+954588*MW+1048483763840<=4000125*t+6226368*n₀+2925615*LG+153582*f+489342*Ts)
  (hX3:3936928*Lc+158376*E+1173588*MW+1048483763840<=4000125*t+6226368*n₀+3144615*LG+113582*f+449342*Ts)
  (hB0:4364467*Lc+38338*E+1088896*MW+1048580494976<=4000000*t+5816317*n₀+2909609*LG+215806*f+853750*Ts)
  (hB1:393693*Lc+728414*E+1906817*MW+1048580757120<=4000000*t+6939399*n₀+4130273*LG+215806*f+44934*Ts)
  (hF0:39369*Lc+1383987*E+190682*MW+1048583640704<=4000000*t+13184858*n₀+2103729*LG+21580*f+85374*Ts)
  (hF1:39369*Lc+1383987*E+190682*MW+1048583640704<=4000000*t+5059036*n₀+2103729*LG+21580*f+85374*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<30001)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 30001 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfLow76
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfMid76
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
private theorem Bcu:
  PU 1048575 2862 5320 2863=![4099816,7822448928,0,8202420473453136,17608546151385519708,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2862 5320 5321=![11135841,36610345830,0,38388679400674710,144830203733805649005,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2862 5320 8183=![15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2862 5320 8183=![15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705]:=
 Bcw
private theorem Bcq:
  PU 1048575 2861 5316 2862=![4096953,7814255022,0,8193828552566139,17583956073806934294,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2861 5316 5316=![11119074,36524197344,0,38298346279468422,144361459495998440691,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2861 5316 5317=![11121935,36539406420,0,38314294132243892,144446238281352839211,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2861 5316 8177=![15214595,62201065300,3905078320,65222460286273052,315116411122836917116,27626361566665063345,26346584598620,5587188249500]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2861 5316 8178=![15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2861 5316 8178=![15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1612,2862,1250,1,183,5320,16768,18008372093,159569999,990779238,990899442,5939915999411919616,
  ⟨true,583,10771286265,107,201,427884,5993998443,16763187556,0,0⟩,⟨true,583,10771286265,107,201,427884,5993998443,30530458815,0,0⟩,
  15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705,
  15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821,
  4635000,68803186875,
  4407145575,10130275625820,4413053112,10146382340991,4418965122,10162506263793,4420265200,10167623370801,15608042450,47428694543945,15636703950,47541931650801,4426183297,10183771728354,4407145575,10130275625820,5578820510,13420536186645,5563718446,13375106769739,5570461195,13394541317950⟩
private theorem cert:BP76Core.Cert cfg:=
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
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 8579440650 2862 8574197775 2861 10003631839 (-2500) (-2498) 366=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3925510201308744194383) 15074243569425987 21871759609873050 10156798379317974 (-13243097631991866) (-1549299374625000) 494195163843976 2208387476976660 (-4057732473114015)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3926775782216891640441) 15074243006485935 21872161888845322 10157201095778986 (-13242693352493012) (-1548896221006250) 493947498485248 2208387476976660 (-4057876961117712)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3927294688549974632940) 15074098518482238 21872540724630322 10157579931563986 (-13242314819776640) (-1548517385221250) 493892036926324 2208387476976660 (-4057587833576004)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-7851020398655507871838) 30148487123637378 43743519197670756 20313596748384624 (-26486195250617322) (-3098598747686250) 988390327189094 4416774951724380 (-8115464942132508)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-7853551560471802763954) 30148485997757274 43744323755615300 20314402181306648 (-26485386691619614) (-3097792440448750) 987894996471638 4416774951724380 (-8115753918139902)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-7854589373137968748952) 30148197021749880 43745081427185300 20315159852876648 (-26484629626186870) (-3097034768878750) 987784073353790 4416774951724380 (-8115175663056486)=true:=by decide+kernel
theorem Oja (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (hf:0<=f) (hr:0<=Ts)
  (BDv:Ts<=f) (BzL:f<=45000) (Dbl:f<=LG+E)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (hG:t+4*n₀+2*LG-2*Lc<=285680)
  (C1K:2097176+E+16*Lc<=8*t+12*n₀+7*LG)
 (bound:3936928*Lc+383376*E+1003588*MW+1048566601344<=
    4000146*t+6231389*n₀+3014636*LG+56791*f+224671*Ts)
 (Dmp:3936928*Lc+283376*E+1003588*MW+1048566601344<=
    4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
 (EWe:3936928*Lc+383376*E+1013588*MW+1048566601344<=
    4000146*t+6241389*n₀+3024636*LG+56791*f+224671*Ts)
 (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
 (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
 (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
 (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts) 
 (BNX:3999926*262144+10000000+1003588*MW<=4000146*t+
    6251389*n₀+3014636*LG-3936928*Lc+56791*f+224671*Ts-383376*E):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<50001)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 50001 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfMid76
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1076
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
private theorem Bcu:
  PU 1048575 2728 4084 2729=![3725085,6774687920,0,7103764998370040,14536079127914694350,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2728 4084 4085=![7424931,19378213658,0,20319501953428238,60149946094948717370,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2728 4084 6813=![11145923,37960228450,3385483464,39804131346705066,159066091303153459260,19340918766062176338,18444961678792,4618647211816]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2728 4084 6813=![11145923,37960228450,3385483464,39804131346705066,159066091303153459260,19340918766062176338,18444961678792,4618647211816]:=
 Bcw
private theorem Bcq:
  PU 1048575 2727 4080 2728=![3722356,6767243208,0,7095958663206996,14514783445589910318,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2727 4080 4080=![7409936,19317922076,0,20256281730126492,59894940893824909578,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2727 4080 4081=![7412663,19329048236,0,20267948339631591,59942540660605713498,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2727 4080 6807=![11130927,37881325101,3381759745,39721395293545014,158616288750338572674,19303684517766093336,18409452288951,4611872529351]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2727 4080 6808=![11130928,37881331908,3381762472,39721402431192312,158616337336303730160,19303703982130274982,18409470851640,4611879965880]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2727 4080 6808=![11130928,37881331908,3381762472,39721402431192312,158616337336303730160,19303703982130274982,18409470851640,4611879965880]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1225,2728,1493,321,157,4084,14996,16305359909,172353999,917533353,917647929,5939915999411919616,
  ⟨true,630,10540836720,99,186,427899,6472518278,17011257846,0,0⟩,⟨true,630,10540836720,99,186,427899,6472518278,30787336229,0,0⟩,
  11145923,37960228450,3385483464,39804131346705066,159066091303153459260,19340918766062176338,18444961678792,4618647211816,
  11130928,37881331908,3381762472,39721402431192312,158616337336303730160,19303703982130274982,18409470851640,4611879965880,
  4283417,57537039910,
  2346721752,4726971361674,2350809300,4736523257550,2354900800,4746087797850,2355651725,4748749076050,13404629238,38742959338083,13430533128,38840279025900,3879275764,8526407767241,3861857432,8479625808474,3047895968,6414114216382,3037495690,6387311718105,3042215948,6398962480413⟩
private theorem cert:BP76Core.Cert cfg:=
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
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 7142892900 2728 7137650025 2727 9879912871 (-2986) (-2344) 314=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-2602474641499931437172) 10212959763985964 12935096817806134 5426940552019734 (-8817747709132632) (-2073963555465018) 289503903216880 1662368580110120 (-3414115687952376)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-2603771172249830244924) 10212959352141628 12935549432479874 5427393469464474 (-8817142205185948) (-2073510335541726) 289332403587070 1662368580110120 (-3414240813163840)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-2604410474677177924712) 10212834226930164 12935960535118018 5427804572102618 (-8816819490991772) (-2073099232903582) 289289173102014 1662368580110120 (-3413990425064208)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-5204949280163540254046) 20425919516841000 25870193621514574 10853881098124774 (-17635495408654934) (-4147927108669634) 579007806118190 3324737158408460 (-6828231372183760)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-5207542341663337869550) 20425918693152328 25871098850862054 10854786933014254 (-17634284400761566) (-4147020668823050) 578664806858570 3324737158408460 (-6828481622606688)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-5208820946518033229126) 20425668442729400 25871921056138342 10855609138290542 (-17633638972373214) (-4146198463546762) 578578345888458 3324737158408460 (-6827980846407424)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+285680<=t+4*n₀+2*LG)
  (Fov:2*E<=t+MW)
  (hG:t+4*n₀+2*LG<=2*Lc+293680)
  (K6:MW<=0+75000)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=Ts)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6251389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<58001)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 58001 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1176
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
private theorem Bcu:
  PU 1048575 2968 6018 2969=![4408965,8723872080,0,9147629804349960,20364910851934098450,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2968 6018 6019=![13462890,49407684830,0,51807645324919610,219417303793732133250,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2968 6018 8987=![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2968 6018 8987=![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=
 Bcw
private theorem Bcq:
  PU 1048575 2967 6014 2968=![4405996,8715060088,0,9138389774244556,20337486442581259378,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2967 6014 6014=![13445001,49304712802,0,51699671461722559,218787147674745288004,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2967 6014 6015=![13447968,49322556340,0,51718381745180848,218899671319463438050,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2967 6014 8981=![17849512,80148768261,4355326305,84041968203989391,447535079316026264418,34241359033288248766,32655145053461,6462212655191]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2967 6014 8982=![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2967 6014 8982=![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1862,2968,1106,647,80,6018,17890,19352108081,179343999,881848638,881973294,5939915999411919616,
  ⟨true,655,11058282496,112,181,427904,6734213381,17790398725,0,0⟩,⟨true,655,11058282496,112,181,427904,6734213381,32214776247,0,0⟩,
  17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336,
  17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280,
  4596536,72457242515,
  6209282330,15482235695985,6216536508,15503922502173,6223795515,15525629952336,6225529968,15532929686862,17408108003,54859203737508,17438932168,54985497266210,11981164975,34456914168755,11946253613,34329546610863,6822137248,17338178817842,6804958370,17283366379965,6812602028,17306741353833⟩
private theorem cert:BP76Core.Cert cfg:=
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
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 9422494950 2968 9417252075 2967 10137982063 (-2212) (-918) 160=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-4136167977669746151906) 15740488507838000 24517124991894746 11714477592502196 (-13583407397267092) (-1079652954071132) 278352467478480 860119888535040 (-3884082046572168)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-4137404269255798807046) 15740487847406019 24517501301871638 11714854439645606 (-13582599950206038) (-1079275570118550) 278246112417040 860119888535040 (-3884243193755232)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-4137858905306892869562) 15740326700222955 24517861784751766 11715214922525734 (-13582450346551446) (-1078915087238422) 278220037706000 860119888535040 (-3883920736422160)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-8272335950649230685914) 31480976997826487 49034249955987464 23428955171720378 (-27166814779130760) (-2159305906917922) 556704934641280 1720239776094720 (-7768164088739824)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-8274808533821335996194) 31480975676962525 49035002575941248 23429708866007198 (-27165199885008652) (-2158551139012758) 556492224518400 1720239776094720 (-7768486383105952)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-8275717805923524121226) 31480653382596397 49035723541701504 23430429831767454 (-27164900677699468) (-2157830173252502) 556440075096320 1720239776094720 (-7767841468439808)=true:=by decide+kernel
theorem Cww (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (BzL:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+285680<=t+4*n₀+2*LG)
  (Dbl:f<=LG+E)
  (hG:t+4*n₀+2*LG<=2*Lc+293680)
  (K7:0+75000<=MW)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hE:0<=E)
  (BNX:3936928*Lc+383376*E+1003588*MW+1048566601344<=4000146*t+6251389*n₀+3014636*LG+56791*f+224671*Ts)
  (Etx:3936928*Lc+283376*E+1003588*MW+1048566601344<=4002646*t+6253889*n₀+2947136*LG+136791*f+304671*Ts)
  (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*f+426875*Ts)
  (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*f+426875*Ts)
  (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*f+426875*Ts)
  (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<58001)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 58001 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1176
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
theorem ObW (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:Id7 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+5761439:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,RF,Uw,⟨Vu,f27_1⟩,⟨f29,f29_1⟩,WH,ZC,Pl,⟨ALO,_⟩,ANa,⟨AT7,f113_1⟩,⟨A2t,f114_1⟩,⟨gdv,_⟩,⟨g1,g1_1⟩,⟨g7,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-5761440:=OC lY
 rcases Uw with Uw|Uw|Uw<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>linarith);linarith]);(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO x8 2<;>[(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>linarith);(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x4 1<;>[linarith;(cases KO x6 2<;>linarith)])]);linarith;linarith])])])]);(cases KO x3 0<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO x8 2<;>[(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>linarith);(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x6 2<;>linarith)]);linarith;linarith])])])])]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO x8 2<;>[(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>linarith);(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x3 3<;>[(cases KO x4 1<;>[linarith;(cases KO x5 1<;>linarith)]);(cases KO x2 0<;>[(cases KO x4 2<;>[(cases KO t 4<;>linarith);linarith]);linarith])])]);linarith;linarith])])])]);(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 0<;>[(rcases OO with OO|OO|OO<;>linarith);linarith])]);(cases KO x6 1<;>[linarith;(cases KO x8 2<;>[(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>linarith);(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 3<;>[(cases KO x4 1<;>linarith);(cases KO x3 3<;>[(cases KO x5 1<;>linarith);(cases KO x4 2<;>linarith)])]);linarith;linarith])])])])])]);(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);(cases KO x1 2<;>linarith);(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO x6 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])])]);(cases KO x4 1<;>[linarith;(cases KO x6 2<;>linarith)]);(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[(cases KO x8 1<;>linarith);(cases KO x6 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])])]);(cases KO x8 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x4 1<;>[linarith;(cases KO x6 2<;>linarith)])])]);(cases KO x2 1<;>[(cases KO x4 0<;>[linarith;(cases KO x5 0<;>linarith)]);linarith]);(cases KO x2 0<;>[(cases KO x6 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);(cases KO x1 2<;>linarith);(cases KO x3 0<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO x6 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])])]);(cases KO x6 2<;>linarith);(cases KO x3 0<;>[linarith;(cases KO x5 0<;>[(cases KO x8 1<;>linarith);(cases KO x6 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])])]);(cases KO x8 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x6 2<;>linarith)])]);(cases KO x2 1<;>[(cases KO x3 0<;>[linarith;(cases KO x5 0<;>linarith)]);linarith]);(cases KO x2 0<;>[(cases KO x6 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith])]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);(cases KO x1 2<;>linarith);(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO x3 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])])]);(cases KO x3 3<;>[(cases KO x4 1<;>[linarith;(cases KO x5 1<;>linarith)]);(cases KO x2 0<;>[(cases KO x4 2<;>[(cases KO t 4<;>linarith);linarith]);linarith])]);(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[(cases KO x8 1<;>linarith);(cases KO x3 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])])]);(cases KO x8 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x3 3<;>[(cases KO x4 1<;>[linarith;(cases KO x5 1<;>linarith)]);(cases KO x2 0<;>[(cases KO x4 2<;>[(cases KO t 4<;>linarith);linarith]);linarith])])])]);(cases KO x2 1<;>[(cases KO x4 0<;>[linarith;(cases KO x5 0<;>linarith)]);linarith]);(cases KO x2 0<;>[(cases KO x6 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(cases KO t 1<;>[(cases KO x3 (-1)<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO ρ 1<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x1 2<;>linarith);(cases KO x1 3<;>[linarith;(cases KO x3 (-4)<;>linarith)]);linarith])])]);(cases KO x4 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])]);(cases KO x6 1<;>[linarith;(cases KO x8 2<;>[(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;(cases KO x1 2<;>linarith);linarith;linarith;(cases KO x8 1<;>linarith);linarith;linarith;linarith;linarith;linarith]);(cases KO t 3<;>[(cases KO x4 1<;>linarith);(cases KO x3 3<;>[(cases KO x5 1<;>linarith);(cases KO x4 2<;>linarith)])])])])])])])]
theorem Obr {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(SB 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+5761439:=by
 have hL:=ObW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ol0 s dv info OA)
 linarith only[hL]
theorem ObY (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:Id9 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0-728414*xA+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,Mv,_,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨WH,f36_1⟩,Pl,⟨AZZ,f110_1⟩,⟨ALO,_⟩,ANa,⟨AT7,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0+728414*xA-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=OC lY
 rcases Om with Om|Om|Om|Om<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 5<;>linarith)])])])])])])])])]);linarith]);(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x3 1<;>linarith);(cases KO x3 2<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x3 3<;>linarith);linarith])]);linarith;(cases KO x2 2<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x3 2<;>linarith)])]);(cases KO x1 1<;>[(cases KO ρ 1<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x3 2<;>linarith);linarith;linarith])]);(cases KO ρ 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(rcases OO with OO|OO|OO<;>[(cases KO x3 2<;>linarith);linarith;linarith])])]);(cases KO x1 2<;>[linarith;(cases KO x2 2<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x3 2<;>linarith)])])]);(rcases OO with OO|OO|OO<;>[(cases KO x3 2<;>[(cases KO x4 1<;>[(cases KO x1 1<;>linarith);(cases KO x1 2<;>[(cases KO τ 2<;>linarith);linarith])]);linarith]);(cases KO x3 3<;>linarith);linarith]);linarith;linarith;linarith])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 5<;>linarith)])])])])])])])])]);(cases KO x2 1<;>[linarith;(cases KO x3 1<;>[linarith;(cases KO x4 1<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x2 2<;>[linarith;(cases KO ρ 0<;>[(cases KO x2 3<;>linarith);linarith])])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>linarith)])])])]);linarith])]
theorem Obt {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(SB 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=ObY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ol2 s dv info OA)
 linarith only[hL]
theorem ObZ (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:IeA H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ-4477129:=by
 obtain ⟨⟨f6,f6_1⟩,f9,MX,⟨Pt,_⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,⟨RF,f22_1⟩,⟨Xt,f25_1⟩,⟨AT7,f113_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ+4477128:=OC lY
 cases KO x2 1<;>[linarith;(cases KO x3 0<;>[(cases KO ρ 2<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith])])]
theorem Obu {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(SB 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-4477129:=by
 have hL:=ObZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ol3 s dv info OA)
 linarith only[hL]
theorem Oba (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:IeB H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,_,⟨MQ,f19_1⟩,Ko,VQ,Rm,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,⟨Xc,f35_1⟩,⟨ZC,f37_1⟩,f44,Sc,Pl,⟨ALO,_⟩,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[(cases KO t 1<;>linarith);linarith;(cases KO x6 0<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[(cases KO t 1<;>linarith);(cases KO x7 0<;>[linarith;(cases KO x0 1<;>[(rcases Ko with Ko|Ko<;>[linarith;(cases KO a 1<;>linarith)]);(cases KO t 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x7 0<;>[linarith;(cases KO a 1<;>linarith)])]);linarith])]);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO t 1<;>linarith);linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[(cases KO t 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x7 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);(cases KO t 1<;>linarith)])])]);(cases KO x6 0<;>[linarith;(cases KO x7 0<;>[linarith;(cases KO a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases KO x7 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>linarith);linarith;linarith])]);(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)])]);(cases KO t 2<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>[linarith;(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])]);linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])]);(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x6 1<;>[linarith;(cases KO τ 2<;>linarith)])]);(cases KO t 3<;>[linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])])]);(rcases OO with OO|OO|OO<;>linarith);linarith;linarith;linarith])])])]);(cases KO x6 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>linarith);linarith;linarith])]);(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)])]);(cases KO t 2<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>[linarith;(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])]);linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])]);(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x6 1<;>[linarith;(cases KO x7 1<;>linarith)])]);(cases KO t 3<;>[linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])])]);(rcases OO with OO|OO|OO<;>linarith);linarith;linarith;linarith])])])])])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO t 1<;>linarith);linarith;(cases KO x7 0<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[(cases KO t 1<;>linarith);(cases KO x0 1<;>[(rcases Ko with Ko|Ko<;>[linarith;(cases KO a 1<;>linarith)]);(cases KO t 1<;>linarith)]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO a 1<;>linarith)]);linarith])]);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);(cases KO x7 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>linarith);linarith;linarith])]);(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)])]);(cases KO t 2<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>[linarith;(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])]);linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])]);(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x7 1<;>[(cases KO τ 2<;>linarith);linarith])]);(cases KO t 3<;>[linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])])]);(rcases OO with OO|OO|OO<;>linarith);linarith;linarith;linarith])])])])]);(cases KO t 1<;>[(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x7 0<;>linarith)]);(cases KO x2 3<;>[(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>[(cases KO x7 0<;>linarith);linarith]);linarith;linarith]);(cases KO x7 (-2)<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x1 1<;>[(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x5 1<;>linarith);linarith;linarith]);(cases KO t 2<;>[(cases KO x5 1<;>linarith);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>[(cases KO x2 2<;>linarith);(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])]);linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])]);(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO x7 1<;>linarith)]);(cases KO t 3<;>[linarith;(cases KO x1 3<;>[(cases KO x5 2<;>linarith);(cases KO t 4<;>[(cases KO x5 2<;>linarith);(cases KO x1 4<;>linarith)])])]);(rcases OO with OO|OO|OO<;>linarith);linarith;linarith;linarith])])])])])])]);(rcases Ko with Ko|Ko<;>[(cases KO x7 1<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x3 0<;>[(cases KO x4 2<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO x7 2<;>[linarith;(cases KO ρ (-2)<;>[(cases KO x3 (-1)<;>[(cases KO x1 4<;>[linarith;(cases KO x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO t 3<;>linarith)])])])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>linarith);linarith])]);(cases KO t 1<;>linarith)])]
theorem Obv {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(SB 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+0:=by
 have hL:=Oba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ol4 s dv info OA)
 linarith only[hL]
theorem Ols {j:ℕ} (OA:2<=j):
 Brp ⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩ Cpv 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Obr s div info OA
  norm_num [Cpv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Obs s div info OA
  norm_num [Cpv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Obt s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cpv,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Obu s div info OA
  norm_num [Cpv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Obv s div info OA
  norm_num [Cpv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Olw {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cpv.total
  ((⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cpv
   3999978 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cpv,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA

namespace ProximityPrize.SubmissionBinaryLower.ufn.BetaSteep78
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
private theorem Bcu:
  PU 1048575 2680 6952 2681=![3595221,6423461520,0,6735477951603240,13539994552210413210,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 2680 6952 6953=![15046317,61577666472,0,64568783067540240,310355249279510080170,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 2680 6952 9633=![18637517,89753624032,3209935160,94113381349739460,543659825512260026320,27910528974900968710,26617586177880,4302116945560]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 2680 6952 9633=![18637517,89753624032,3209935160,94113381349739460,543659825512260026320,27910528974900968710,26617586177880,4302116945560]:=
 Bcw
private theorem Bcq:
  PU 1048575 2679 6948 2680=![3592540,6416276440,0,6727943859934780,13519803186538940410,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 2679 6948 6948=![15028646,61463973738,0,64449567738379636,309565939575303392848,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 2679 6948 6949=![15031325,61482587430,0,64469085586881355,309701549586693336460,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 2679 6948 9627=![18619845,89621965671,3206341281,93975327716841210,542575066781379559016,27864146875725150016,26573352709787,4295693489399]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 2679 6948 9628=![18619846,89621975298,3206343960,93975337811470056,542575163962371459458,27864173919235828450,26573378500520,4295700666440]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 2679 6948 9628=![18619846,89621975298,3206343960,93975337811470056,542575163962371459458,27864173919235828450,26573378500520,4295700666440]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨2257,2680,970,705,357,6952,17672,19223373029,254553919,621834275,621946835,5939900000000000000,
  ⟨true,930,10792017777,114,132,427953,9549554500,20339475125,0,0⟩,⟨true,930,10792017777,114,132,427953,9549554500,35905258242,0,0⟩,
  18637517,89753624032,3209935160,94113381349739460,543659825512260026320,27910528974900968710,26617586177880,4302116945560,
  18619846,89621975298,3206343960,93975337811470056,542575163962371459458,27864173919235828450,26573378500520,4295700666440,
  4023560,62609388655,
  8728076720,22606151547540,8736666440,22633620090300,8745261096,22661111948256,8747809249,22671773420408,19504365935,62073436105630,19537126098,62210602492542,16092191023,48597148144412,16050928500,48435692421030,12140043360,34075522685610,12115789426,33987210564021,12126204844,34023795940017⟩
private theorem cert:BP76Core.Cert cfg:=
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
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 10099874400 2680 10094631525 2679 10734118119 (-1940) (-530) 714=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3122648255654594948242) 11578368741566968 21260052775761720 10571204462966080 (-11393926304116380) (-111505148536640) 447830819581040 2696793274190736 (-2233103076013640)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3123434148368081903000) 11578368052632666 21260310369393126 10571462692602030 (-11393237932507050) (-111246283261410) 447180284282858 2696793274190736 (-2233221710740160)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3123767287617729933340) 11578249417906146 21260568145729126 10571720468938030 (-11393167509075050) (-110988506925410) 447085411961258 2696793274190736 (-2232984308412720)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-6245296506287624269366) 23156737464514090 42520105517334040 21142408908932072 (-22787852589909530) (-223010296893928) 895661638441654 5393586544044636 (-4466206148436080)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-6246868291714598178882) 23156736086645486 42520620704596852 21142925368203972 (-22786475846690870) (-222492566343468) 894360567845290 5393586544044636 (-4466443417889120)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-6247534570213894239562) 23156498817192446 42521136257268852 21143440920875972 (-22786334999826870) (-221977013671468) 894170823202090 5393586544044636 (-4465968613234240)=true:=by decide+kernel
theorem O2j (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (BzH:E+3*Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f) (BzL:f<=45000)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc)
  (hNo:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999)
  (Ie4:Ts<=LG) (K4:f<=LG+E)
  (C1K:2097176+E+16*Lc<=8*t+12*n₀+7*LG)
  (K5:4194354+4*E+31*Lc<=17*t+26*n₀+16*LG+MW)
  (DAY:1000*t+1278*(2*n₀+LG)<=317876000+1210*Lc)
  (RA:4116870*262144+10000000+771437*MW<=4000000*t+7344887*n₀+3640208*LG-3965147*Lc+155522*f+942187*Ts-39378*E)
  (AAo:4000000*t+7322290*n₀+3640208*LG-3965147*Lc+155522*f+942187*Ts-39378*E<4115628*262144+10000000+771437*MW):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.DPj cert 82995 (by decide) hq f ACs ALl height den red Kw ev BIY S P Az native O1 AN3
end ProximityPrize.SubmissionBinaryLower.ufn.BetaSteep78

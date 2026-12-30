import ProximityPrize.SubmissionBinaryLower.SharpThin69Core
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(oX f).card<=80000)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=351607829*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have A1n:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) (oX f).card:=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have BXQ:1048575*(16503+2820)+2820*d.natDegree<=weight f:=by
  have:=pass.1;rw[<-A1n] at this;exact_mod_cast this
 have BSF:f.WF<=weight f:=by
  unfold weight;have hA:A=1476660:=rfl;rw[hA]
  exact ugy hi
 have Bfk:1048575*(16503+2820-5)+2819*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<-A1n] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw hq height AYG
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv hq height AYG
 have A15:AhM 1048575 (weight f) 2820 q T 16503 d.natDegree h 1<=
   2*(Fintype.card (AJh wY (weight f) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
 have ByK:2*(Fintype.card (AJh wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ)<=
   AhM 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
 have se:AhM 1048575 (weight f) 2820 q T 16503 d.natDegree h 1=AgX q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:AhM 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=AgV q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub BSF,Nat.cast_sub hT]
  dsimp only[AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height AYG _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 2820 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(2820+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(2819+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 2820 q T r1
  have b:=udb (lH f i-f.k i) 2819 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:AhM 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((regular f).card:ℤ)*((AEF 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q)+
    ((oX f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H))<
   AhM 1048575 (weight f) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H US]
  unfold ACW Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H)):ℤ)=
   (AEF 6845 2820 1293 16503:ℤ)*((T:ℤ)+2820*H+1)-217437528175*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 6845 2820 1293 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6845 2820 1293 16503=1304625169050:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have td:=Bcj f T H hT
 have Bco:
   (∑ i,Fintype.card (sS (lH f i) 2820 q T))+
    (regular f).card*Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H))+
    Fintype.card (ud2 ↥(oX f) 2820 19323 T H (fun _=>1351))+
    Fintype.card (AJh wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 2820 q T 16503 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[A15,ByK,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have Bcn:
   (∑ i,Fintype.card (sS (lH f i) 2820 q T))+
    (∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2820 1293 16503 q (T+2820*H)))+
    Fintype.card (ud2 ↥(oX f) 2820 19323 T H (fun _=>1351))+
    Fintype.card (AJh wY (weight f-AAE wY f.F) 2819 q (T-UT q f.F) 16499 d.natDegree h)<
   Fintype.card (AJh wY (weight f) 2820 q T 16503 d.natDegree h)+
    (∑ i,Fintype.card (sS (lH f i-f.k i) 2819 q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ubo.ARz (lH f (r j)) 2820 1293 16503 q (T+2820*H)))=
    (regular f).card*Fintype.card (ubo.ARz 6845 2820 1293 16503 q (T+2820*H)):=by
   exact ugx (fun j=>lH f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (AJh wY (weight f-AAE wY f.F) 2819 q (T-UT q f.F) 16499 d.natDegree h)=
    Fintype.card (AJh wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (weight f -·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\(1293:ℕ)=1293:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,r j=i/\1293=AOV f i)\/(∃ j,e j=i/\1351=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  .simp[AOV,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=G2n
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) 1293 f.k (lH f) (AOV f)
  (fun _=>1293) (fun _=>1351) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1) Bcn
 have ByS:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.AsL] at this;exact this
 rw[Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=351726269*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:(oX f).card<=80000/\ (three f).card<=96471:=⟨BBB,n3⟩
 have qw:Vi Q wY<=30169570707:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root SP
   (ugs f (Az z) many (ACC z hzS))
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(5552:ℤ)*((Az z).card-(A:ℤ))<=450203080:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) BBB wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 5552 27783 (351726269*q) 30169570707 450203080
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end ProximityPrize.SubmissionBinaryLower.u1U

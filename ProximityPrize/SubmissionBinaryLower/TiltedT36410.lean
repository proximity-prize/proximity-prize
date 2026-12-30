import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part0
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult Bc1)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (A1d)
open up4 (Model)
open ukM (A mult Bc1)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace win76
def Dnq (k:ℕ):ℕ:=
 uun (mult 16 7 12 k) 19-uun (mult 16 7 12 k-k) 17
theorem LIQ (k:ℕ):
  Dnq k=Qc (mult 16 7 12 k) 19-Qc (mult 16 7 12 k-k) 17:=by
 simp only[Dnq,u8M]
theorem Fm7 (k:ℕ):Dnq k<=15230:=by
 by_cases h:k<16
 .have b:(List.range 16).all (fun i=>decide (Dnq i<=15230))=true:=by decide+kernel
  exact of_decide_eq_true (List.all_eq_true.mp b k (List.mem_range.mpr h))
 .have e:mult 16 7 12 k=9:=by unfold mult;rw[if_neg (by decide),Nat.min_eq_right (by omega)]
  unfold Dnq
  rw[e,show 9-k=0 by omega]
  decide+kernel
private theorem FJ3 (k T H:ℕ) (ht:H<=T) (hh:H<=197):
  AWo (mult 16 7 12 k) 19 1 T-AWo (mult 16 7 12 k-k) 17 1 (T-H)<=
   (Dnq k:ℤ)*(T+1)+(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
 let μ:=mult 16 7 12 k
 let a:=Qc (μ-k) 17
 have EJk:μ<=93:=Bc1 16 7 12 k (by decide)
 have hA:a<=Qc 93 17:=
  u04 17 ((Nat.sub_le μ k).trans EJk)
 have L:=FlD (μ-k) 17
 have LL:Sv (μ-k) 17+a*H<=Qc 93 17*(197+19+2*93):=by
  have ACX:17+2*(μ-k)+H<=197+19+2*93:=by omega
  have AM1:=Nat.mul_le_mul hA ACX
  rw[Nat.mul_add] at AM1
  exact (Nat.add_le_add_right L _).trans AM1
 have rf:(Dnq k:ℤ)=(Qc μ 19:ℤ)-a:=by
  rw[LIQ]
  exact Nat.cast_sub ((u04 17 (Nat.sub_le μ k)).trans (FW2 μ (by decide)))
 have LC:(Sv (μ-k) 17:ℤ)+a*H<=(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)<=Sv μ 19:=Int.natCast_nonneg _
 change AWo μ 19 1 T-AWo (μ-k) 17 1 (T-H)<=_
 unfold AWo
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem Or8 {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (lo:(513:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=526/100)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (C6r:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (nonzero:∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (KG:∀ z∈S,ufs Kc Kl (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 have wf:f.WF<=5515505:=by norm_num[wY] at hi;exact_mod_cast (show (f.WF:ℚ)<=5515505 by linarith)
 have wl:5379189<=f.WF:=by norm_num[wY] at lo;exact_mod_cast (show (5379189:ℚ)<=f.WF by linarith)
 let H:=UT 1 f.F
 have ht:H<=350000000:=AAq.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have budget:
   (∑ i,(AWo (mult 16 7 12 (f.k i)) 19 1 350000000 -
    AWo (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H)))<
   ArJ wY 233053622 19 1 350000000-ArJ wY (233053622-f.WF) 17 1 (350000000-H):=by
  have AwS:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (FJ3 (f.k i) 350000000 H ht AAq).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Fm7 (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at AwS
  apply lt_of_le_of_lt AwS
  have v:udw wY (233053622-f.WF) 17<=udw wY (233053622-5379189) 17:=
   u9M.E1w wY 17 (by decide) (Nat.sub_le_sub_left wl _)
  have cm:(0:ℤ)<=BK5 wY (233053622-f.WF) 17:=by positivity
  have cf:((udw wY (233053622-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233053622-5379189) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have gm:(BK5 wY 233053622 19:ℤ)<=(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1)):=by
   exact_mod_cast GBY _ _
  have cert:(N:ℤ)*(15230*((350000000:ℤ)+1)+(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233053622 19:ℤ)*(350000000+1)-(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1))-
    (udw wY (233053622-5379189) 17:ℤ)*(350000000+1):=by
   rw[ubt.Bjv,ubt.Bjv,ubt.EYN]
   decide+kernel
  unfold ArJ
  simp only[Nat.cast_one,one_mul,Nat.cast_ofNat]
  linarith only[cert,cm,cf,gm]
 obtain ⟨R,ne,rb,Kw,zero⟩:=ukM.IFD f 16 19 7 12 233053622 350000000 5515505
   (by decide) (by decide) wf (by decide) AAq ht
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left AAq _));decide)
   (by omega) budget (by decide)
 refine le_trans (urM.un4 Kc Kl 1 le_rfl R _ _ ne rb Kw S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (C6r z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using C6r z hz i hi) KG) ?_
 decide+kernel
end win76
def HTr (c:BQm):Bool:=
 LLJ c || (
 c.d1==1 && c.d2==0 &&
  c.AP8==1135 && c.ANo==500 && c.AIs==2911 && c.AGM==1000)
def HT3 {E:Type*} [Fintype E] (WF:ℕ) (k:E->ℕ) (AGy:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),UO d2 dg d1 ds mode l u/\
  ∃ r:E->ℕ,∃ g:ℚ,l<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=u/\
  (dg:ℚ)<=g/\g<=top d2 dg d1 ((WF:ℚ)/wY)/\Profile d2 dg d1 ds mode k r AGy ((WF:ℚ)/wY) g) \/
 ((513:ℚ)/100<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=526/100) \/
 ((1135:ℚ)/500<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=2911/1000/\Dmg k AGy ((WF:ℚ)/wY))
theorem S1s {E:Type*} [Fintype E] (c:BQm) (Mg d1 d2:ℕ)
  (k:E->ℕ) (Az:Finset E)
  (recover:HTr c=true)
  (APH:c.d1=d1)
  (A0O:(c.AP8:ℚ)/c.ANo<=(Mg:ℚ)/wY)
  (Av9:(Mg:ℚ)/wY<=(c.AIs:ℚ)/c.AGM)
  (hAz:A<=Az.card)
  (EHR:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)
  (FFe:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  HT3 Mg k Az:=by
 simp only[HTr,Bool.or_eq_true_iff,LLJ,Bool.and_eq_true,beq_iff_eq] at recover
 rcases recover with ⟨⟨⟨a,b⟩,d⟩,e⟩|recover
 .refine Or.inr (Or.inl ⟨?_,?_⟩)
  .rw[a,b] at A0O;push_cast at A0O;linarith
  .simpa only [d,e,Nat.cast_ofNat] using Av9
 have e1:c.d1=1:=by clear * - recover;tauto
 have K4:c.AP8=1135:=by clear * - recover;tauto
 have loD:c.ANo=500:=by clear * - recover;tauto
 have K3:c.AIs=2911:=by clear * - recover;tauto
 have K2:c.AGM=1000:=by clear * - recover;tauto
 refine Or.inr (Or.inr ⟨?_,?_,⟨hAz,EHR,?_⟩⟩)
 .simpa only [K4,loD,Nat.cast_ofNat] using A0O
 .simpa only [K3,K2,Nat.cast_ofNat] using Av9
 .rw[e1] at FFe
  have AQ2:((Mg:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(Mg:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only [AQ2] using FFe
theorem Si6 {E:Type*} [Fintype E] (c:AX2) (Mg d2 dg d1:ℕ)
  (k rr:E->ℕ) (Az:Finset E) (AXa:ℚ)
  (recover:HSp c=true)
  (AP0:c.d2=d2) (AFg:c.dg=dg) (APH:c.d1=d1)
  (A0O:(c.AP8:ℚ)/c.ANo<=(Mg:ℚ)/wY)
  (Av9:(Mg:ℚ)/wY<=(c.AIs:ℚ)/c.AGM)
  (A5g:(dg:ℚ)<=AXa)
  (A91:AXa<=max (dg:ℚ) ((Mg:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (A93:∀ i,rr i<=2*k i) (hAz:A<=Az.card)
  (A6X:(∑ i∈Az,(rr i:ℚ))<=AXa*(wY:ℚ))
  (A9y:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-1-AXa)*(wY:ℚ)+1)
  (A9z:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-2-AXa)*(wY:ℚ)+2)
  (BBp:(∑ i:E,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(AXa-(dg:ℚ))*(wY:ℚ))
  (BBn:(∑ i:E,((2*k i-1-rr i-(d1-dg):ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-1-AXa-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)
  (BBo:(∑ i:E,((2*k i-2-rr i-(d2-dg):ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-2-AXa-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)
  (BAM:c.APQ=true ->
   let ABL:ℕ:=if c.mode==3 then c.AGg-1 else c.AGg
   (∑ i:E,(uja c.mode c.dg ABL (k i) (rr i):ℚ))<=
    ((c.dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-(ABL:ℚ))+(ABL:ℚ)*AXa)*(wY:ℚ)):
  HT3 Mg k Az:=by
 simp only[HSp,Bool.or_eq_true_iff] at recover
 rcases recover with wi|recover
 .simp only[M86,Bool.and_eq_true,beq_iff_eq] at wi
  rcases wi with ⟨⟨⟨a,b⟩,d⟩,e⟩
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  .simpa only [a,b,Nat.cast_ofNat] using A0O
  .simpa only [d,e,Nat.cast_ofNat] using Av9
 rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
 .simp only[M3Q,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=8388598:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=89:=by clear * - tag;tauto
  have K2:c.AGM=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyn,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3R,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=11534323:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=11508:=by clear * - tag;tauto
  have K2:c.AGM=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyo,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .exact Av9.trans (by norm_num [K3,K2])
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3c,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=74448821:=by clear * - tag;tauto
  have K2:c.AGM=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyp,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3B,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=9437173:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=19:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyq,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3t,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=21:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyr,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M34,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=107:=by clear * - tag;tauto
  have K2:c.AGM=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oys,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M38,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=9437173:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=9508:=by clear * - tag;tauto
  have K2:c.AGM=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyt,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .exact Av9.trans (by norm_num [K3,K2])
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M39,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=8388598:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=17:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyu,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M4A,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=8388598:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=17:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyv,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M4B,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Oyw,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3S,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrE,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3T,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrF,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3U,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrG,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3V,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrH,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3W,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=21:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrI,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3X,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=10510:=by clear * - tag;tauto
  have K2:c.AGM=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrJ,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .exact Av9.trans (by norm_num [K3,K2])
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3Y,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=5:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=6:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=6291448:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=151:=by clear * - tag;tauto
  have K2:c.AGM=16:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrK,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3Z,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrL,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3a,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrM,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3b,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=25:=by clear * - tag;tauto
  have K2:c.AGM=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrN,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3d,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=7:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=7340023:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=71:=by clear * - tag;tauto
  have K2:c.AGM=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrQ,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3e,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=11534323:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=577:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrR,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3f,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=13631473:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=13200:=by clear * - tag;tauto
  have K2:c.AGM=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrS,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .exact Av9.trans (by norm_num [K3,K2])
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M24,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=25:=by clear * - tag;tauto
  have loD:c.ANo=2:=by clear * - tag;tauto
  have K3:c.AIs=1261:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrT,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M25,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=12582898:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=601:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrU,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M26,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=8388598:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=202:=by clear * - tag;tauto
  have K2:c.AGM=25:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrV,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M27,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=10510:=by clear * - tag;tauto
  have loD:c.ANo=1000:=by clear * - tag;tauto
  have K3:c.AIs=263:=by clear * - tag;tauto
  have K2:c.AGM=25:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrW,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M28,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=13200:=by clear * - tag;tauto
  have loD:c.ANo=1000:=by clear * - tag;tauto
  have K3:c.AIs=1321:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrX,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M29,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=8388598:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=403:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrY,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3A,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=202:=by clear * - tag;tauto
  have loD:c.ANo=25:=by clear * - tag;tauto
  have K3:c.AIs=809:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,RrZ,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3C,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=14680048:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=701:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rra,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3D,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=263:=by clear * - tag;tauto
  have loD:c.ANo=25:=by clear * - tag;tauto
  have K3:c.AIs=527:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrb,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3l,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=809:=by clear * - tag;tauto
  have loD:c.ANo=100:=by clear * - tag;tauto
  have K3:c.AIs=81:=by clear * - tag;tauto
  have K2:c.AGM=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrc,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3m,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=601:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=1203:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrd,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3n,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=1321:=by clear * - tag;tauto
  have loD:c.ANo=100:=by clear * - tag;tauto
  have K3:c.AIs=661:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rre,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3o,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=1261:=by clear * - tag;tauto
  have loD:c.ANo=100:=by clear * - tag;tauto
  have K3:c.AIs=631:=by clear * - tag;tauto
  have K2:c.AGM=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrf,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3p,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=403:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=812:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrg,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3q,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=81:=by clear * - tag;tauto
  have loD:c.ANo=10:=by clear * - tag;tauto
  have K3:c.AIs=1979:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrh,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3r,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=10485748:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=1979:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rri,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3s,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=527:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=74448821:=by clear * - tag;tauto
  have K2:c.AGM=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrj,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3u,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=13631473:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=80740271:=by clear * - tag;tauto
  have K2:c.AGM=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrk,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3v,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=661:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=45088721:=by clear * - tag;tauto
  have K2:c.AGM=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrl,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3w,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=701:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=141:=by clear * - tag;tauto
  have K2:c.AGM=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrm,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3x,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=141:=by clear * - tag;tauto
  have loD:c.ANo=10:=by clear * - tag;tauto
  have K3:c.AIs=47185871:=by clear * - tag;tauto
  have K2:c.AGM=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrn,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3y,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=577:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=26633801:=by clear * - tag;tauto
  have K2:c.AGM=2236960:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rro,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M3z,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=631:=by clear * - tag;tauto
  have loD:c.ANo=50:=by clear * - tag;tauto
  have K3:c.AIs=229637897:=by clear * - tag;tauto
  have K2:c.AGM=16777200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrp,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M30,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=14680048:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=82837421:=by clear * - tag;tauto
  have K2:c.AGM=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrq,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M31,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=7:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=71:=by clear * - tag;tauto
  have loD:c.ANo=10:=by clear * - tag;tauto
  have K3:c.AIs=1979:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrr,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M32,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=21:=by clear * - tag;tauto
  have loD:c.ANo=2:=by clear * - tag;tauto
  have K3:c.AIs=1979:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrs,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M33,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have K4:c.AP8=1203:=by clear * - tag;tauto
  have loD:c.ANo=100:=by clear * - tag;tauto
  have K3:c.AIs=1979:=by clear * - tag;tauto
  have K2:c.AGM=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rrt,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M35,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=13:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=13631473:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=45088721:=by clear * - tag;tauto
  have K2:c.AGM=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rq2,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M36,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=14:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=14680048:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=29569811:=by clear * - tag;tauto
  have K2:c.AGM=2097150:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rq3,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[M37,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have K5:c.APQ=true:=by clear * - tag;tauto
  have star:c.AGg=11:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have K4:c.AP8=11534323:=by clear * - tag;tauto
  have loD:c.ANo=1048575:=by clear * - tag;tauto
  have K3:c.AIs=23278361:=by clear * - tag;tauto
  have K2:c.AGM=2097150:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Rq4,rr,AXa,?_,?_,?_,?_,?_⟩
  .simpa only [K4,loD,Nat.cast_ofNat] using A0O
  .simpa only [K3,K2,Nat.cast_ofNat] using Av9
  .simpa only [<-AFg,eg,Nat.cast_ofNat] using A5g
  .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,top,Nat.cast_ofNat] using A91
  .refine ⟨A93,hAz,A6X,A9y,A9z,?_,?_,?_,?_⟩
   .simpa only [<-AP0,<-AFg,<-APH,e2,eg,e1,Nat.cast_ofNat] using BBp
   .simpa only [<-APH,<-AFg,e1,eg] using BBn
   .simpa only [<-AP0,<-AFg,e2,eg] using BBo
   .have b:=BAM K5
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace uhs
structure BXH where
 lo:ℚ
 hi:ℚ
 W:ℕ
 T:ℕ
 Kw:ℕ
 delta:ℚ
def usZ (k:ℕ):ℕ:=
 uun (mult 21 3 9 k) 8-uun (mult 21 3 9 k-k) 6
theorem M6C (k:ℕ):
  usZ k=Qc (mult 21 3 9 k) 8-Qc (mult 21 3 9 k-k) 6:=by
 simp only[usZ,u8M]
private theorem L5 (k:ℕ) (h:21<=k):usZ k=Qc 18 8:=by
 rw[M6C]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3<=k)]
 have h0:Qc 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def Fth (k:ℕ) (UZ:Bool):ℕ:=
 2*SP UZ (2*k-1)+2*(2*k-1-1)
def GAn (k:ℕ) (UZ:Bool):Prop:=
 10000000000*usZ k+441*SP UZ 2<=35560000000000+441*Fth k UZ
instance (k:ℕ) (UZ:Bool):Decidable (GAn k UZ):=
 inferInstanceAs (Decidable (_<=_))
def Rnn:Bool:=
 (List.range 22).all fun k=>decide (GAn k false) && decide (GAn k true)
private theorem L7:Rnn=true:=by decide+kernel
private theorem L8 (k:ℕ) (UZ:Bool):GAn k UZ:=by
 have bounded (a:ℕ) (ha:a<=21):GAn a UZ:=by
  have h:=(List.all_eq_true.mp L7) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases UZ
  .exact of_decide_eq_true e.1
  .exact of_decide_eq_true e.2
 by_cases hk:k<=21
 .exact bounded k hk
 .have a1:2*21-1<=2*k-1:=by omega
  have a2:2*21-1-1<=2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a<=b):SP UZ a<=SP UZ b:=by cases UZ<;>simp[SP,h]
  have Dnu:Fth 21 UZ<=Fth k UZ:=by
   unfold Fth
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold GAn at h ⊢
  rw[L5 k (by omega),<-L5 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ Dnu) _)
def u8z (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def u5c (v:BXH) (c:ℚ):ℚ:=
 v.delta+(35560000000000:ℚ)/(441*10000000000)+
  u8z c/((N:ℚ)*10000000000)
def u8y (v:BXH) (c:ℚ):ℚ:=uwN.BF0 v.W 2 21 8 c
private def K9 (v:BXH):ℕ:=
 udw wY v.W 8*(v.W/(wY-1))+N*Qc 45 6*(197+8+2*45)
def ul5 (v:BXH):ℕ:=(2*v.W+8*(v.Kw-2*(wY-1)))/wY
def ukn (v:BXH):ℕ:=2*v.T+8*197
structure EHf (v:BXH):Prop where
 span:v.lo<v.hi
 positive:0<v.delta
 upper:v.hi*wY<=v.Kw
 space:v.Kw<=v.W
 GTc:197+v.W/(wY-1)<=v.T
 IfB:197+(8+2*(21+(9-1)*3))<=v.T
 load:v.W+3*(v.Kw-(wY-1))<(2*21+(2*9-3)*3)*A
 cost:(K9 v:ℚ)<=v.delta*N*441*v.T
 LIW:u5c v v.lo<u8y v v.lo/\ u5c v v.hi<u8y v v.hi
 X7:max (ukn v:ℚ) (urM.uhQ 1 (ul5 v) (ukn v))<=5000000000000000000
 degree:ul5 v<=99950
 height:ukn v<2^192
private theorem L9 (v:BXH) (ok:EHf v) {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E->ℕ) (S:Finset E) (c:ℚ) (lo:v.lo<=c) (hi:c<=v.hi)
  (h:Dmg k S c):
  v.delta+(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<u8y v c:=by
 classical
 let u (i:E):=Fth (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=>L8 (k i) (decide (i∈S)))
 change (∑ i,(10000000000*usZ (k i)+441*SP (decide (i∈S)) 2))<=
  (∑ i,(35560000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,HTJ,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))+441*(S.card:ℚ)*2<=
   (N:ℚ)*35560000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,usZ (k i))+441*S.card*2<=
   N*35560000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i)=
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,Fth]
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,HTJ]
 have eq:=congrArg (fun m:ℕ=>(m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2<=u8z c:=by
  rw[eq];unfold u8z
  have count:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)<=2)
  have h1:=mul_le_mul_of_nonneg_left h.O86 (by positivity:(0:ℚ)<=2)
  have h2:=mul_le_mul_of_nonneg_left h.Osv (by positivity:(0:ℚ)<=2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<=
   (35560000000000:ℚ)/(441*10000000000)+u8z c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))<=
    (N:ℚ)*35560000000000+441*u8z c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(usZ (k i):ℚ))*10000000000<=(N:ℚ)*35560000000000+441*u8z c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-v.lo)/(v.hi-v.lo)
 have den:(0:ℚ)<v.hi-v.lo:=sub_pos.mpr ok.span
 have t0:0<=t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t<=1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(v.lo)+t*(v.hi):=by dsimp[t];field_simp[den.ne'];ring
 have LI:u5c v c=(1-t)*u5c v (v.lo)+t*u5c v (v.hi):=by
  rw[cl];unfold u5c u8z;ring
 have sec:(1-t)*u8y v (v.lo)+t*u8y v (v.hi)<=u8y v c:=
  uwN.u9G v.W 2 21 8 (by decide) lo hi ok.span
 have Kj:u5c v c<u8y v c:=by
  rw[LI]
  exact (HWm t0 t1 ok.LIW.1 ok.LIW.2).trans_le sec
 unfold u5c at Kj
 linarith only[Kj,un]
private theorem L6 (k T H:ℕ) (ht:H<=T) (hh:H<=197):
  AWo (mult 21 3 9 k) 8 1 T-AWo (mult 21 3 9 k-k) 6 1 (T-H)<=
   (usZ k:ℤ)*(T+1)+(Qc 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
 let μ:=mult 21 3 9 k
 let a:=Qc (μ-k) 6
 have EJk:μ<=45:=Bc1 21 3 9 k (by decide)
 have hA:a<=Qc 45 6:=
  u04 6 ((Nat.sub_le μ k).trans EJk)
 have L:=FlD (μ-k) 6
 have LL:Sv (μ-k) 6+a*H<=Qc 45 6*(197+8+2*45):=by
  have ACX:6+2*(μ-k)+H<=197+8+2*45:=by omega
  have AM1:=Nat.mul_le_mul hA ACX
  rw[Nat.mul_add] at AM1
  exact (Nat.add_le_add_right L _).trans AM1
 have rf:(usZ k:ℤ)=(Qc μ 8:ℤ)-a:=by
  rw[M6C]
  exact Nat.cast_sub ((u04 6 (Nat.sub_le μ k)).trans (FW2 μ (by decide)))
 have LC:(Sv (μ-k) 6:ℤ)+a*H<=(Qc 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)<=Sv μ 8:=Int.natCast_nonneg _
 change AWo μ 8 1 T-AWo (μ-k) 6 1 (T-H)<=_
 unfold AWo
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem uqv (v:BXH) (ok:EHf v) {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5 v/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn v)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have LP:(f.WF:ℚ)<=v.Kw:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans ok.upper
 have wf:f.WF<=v.Kw:=by exact_mod_cast LP
 have ww:f.WF<=v.W:=wf.trans ok.space
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=L9 v ok n f.k S ((f.WF:ℚ)/wY) lo hi Axq
 have hQ:=uwN.HCl v.W 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:v.delta+(∑ i,(usZ (f.k i):ℚ))/((N:ℚ)*441)<
   ((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*441):=by
  change _<=((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:UT 1 f.F<=v.T:=AAq.trans ((Nat.le_add_right _ _).trans ok.GTc)
 have budget:
   (∑ i,(AWo (mult 21 3 9 (f.k i)) 8 1 v.T -
    AWo (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-UT 1 f.F)))<
   ArJ wY v.W 8 1 v.T-ArJ wY (v.W-f.WF) 6 1 (v.T-UT 1 f.F):=by
  let H:=UT 1 f.F
  let V:ℤ:=(udw wY v.W 8:ℤ)-udw wY (v.W-f.WF) 6
  have lc:(∑ i,(AWo (mult 21 3 9 (f.k i)) 8 1 v.T -
    AWo (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H)))<=
    (∑ i,(usZ (f.k i):ℤ))*((v.T:ℤ)+1)+(N:ℤ)*(Qc 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
   have AwS:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>L6 (f.k i) v.T H ht AAq)
   simp only[Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at AwS
   exact AwS
  have GYr:(∑ i,((AWo (mult 21 3 9 (f.k i)) 8 1 v.T -
    AWo (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H):ℤ):ℚ))<=
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)+
    (N:ℚ)*(Qc 45 6:ℚ)*((197+8+2*45:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(BK5 wY v.W 8:ℚ)<=(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ):=by
   exact_mod_cast GBY v.W 8
  have cof:(udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1)<=
    (udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)<=H:=by positivity
   linarith
  have cm:(0:ℚ)<=(BK5 wY (v.W-f.WF) 6:ℚ):=by positivity
  have A2o:(K9 v:ℚ)<(v.delta)*N*441*((v.T:ℚ)+1):=by
   have AGG:(0:ℚ)<(v.delta)*N*441:=by have:=ok.positive;unfold N;positivity
   linarith only[ok.cost,AGG]
  have GYu:(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ)+
    (N:ℚ)*(Qc 45 6:ℚ)*((197+8+2*45:ℕ):ℚ)=(K9 v:ℚ):=by
   unfold K9;push_cast;rfl
  have strict:(v.delta)*N*441*((v.T:ℚ)+1)+
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)<(V:ℚ)*((v.T:ℚ)+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<(v.T:ℚ)+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((ArJ wY v.W 8 1 v.T -
    ArJ wY (v.W-f.WF) 6 1 (v.T-H):ℤ):ℚ)=
    (udw wY v.W 8:ℚ)*((v.T:ℚ)+1)-BK5 wY v.W 8 -
    ((udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) -
     BK5 wY (v.W-f.WF) 6):=by
   unfold ArJ
   have ht':H<=v.T:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at GYr ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,A2o,GYu,GYr,gc,cof,cm]
 have cg:v.W/(wY-1)<=v.T-UT 1 f.F+1:=by
  have Abb:=ok.GTc
  omega
 have cl:8+2*(21+(9-1)*3)<=v.T-UT 1 f.F+1:=by have:=ok.IfB;omega
 exact ukM.IFD f 21 8 3 9 v.W v.T v.Kw (by decide) (by decide)
  wf ok.space AAq ht cg cl budget ok.load
theorem u4h (v:BXH) (ok:EHf v) {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (AGy:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (Axq:Dmg f.k AGy ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (C6r:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (nonzero:∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (KG:∀ z∈S,ufs Kc Kl (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 obtain ⟨R,ne,rb,Kw,zero⟩:=uqv v ok f AAq AGy lo hi Axq
 apply le_trans _ ok.X7
 exact urM.un4 Kc Kl 1 le_rfl R _ _ ne rb Kw S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (C6r z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using C6r z hz i hi) KG
def Joy:BXH:=⟨1135/500,236/100,124191230,1020285241,2474637,401862183845/33700168431304704⟩
private theorem ok0:EHf Joy:=by
  constructor<;>decide+kernel
def Joz:BXH:=⟨236/100,245/100,123908114,1020285241,2569009,401277549305/33700168431304704⟩
private theorem ok1:EHf Joz:=by
  constructor<;>decide+kernel
def Jo0:BXH:=⟨245/100,254/100,123624998,1016025174,2663381,11190150122983/939664818535661568⟩
private theorem ok2:EHf Jo0:=by
  constructor<;>decide+kernel
def Jo1:BXH:=⟨254/100,263/100,123341882,1016025174,2757753,11174068143277/939664818535661568⟩
private theorem ok3:EHf Jo1:=by
  constructor<;>decide+kernel
def Jo2:BXH:=⟨263/100,272/100,123058769,1016025174,2852124,5578993165265/469832409267830784⟩
private theorem K6:EHf Jo2:=by
  constructor<;>decide+kernel
def Jo3:BXH:=⟨272/100,281/100,122775653,1016025174,2946496,1392738043853/117458102316957696⟩
private theorem K7:EHf Jo3:=by
  constructor<;>decide+kernel
def Idf:BXH:=⟨281/100,2911/1000,122457935,1016025174,3052402,102733516621/8700600171626496⟩
private theorem K8:EHf Idf:=by
  constructor<;>decide+kernel
end uhs
namespace uARO
def ul5:=uhs.ul5 uhs.Joy
def ukn:=uhs.ukn uhs.Joy
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok0.X7,uhs.ok0.degree,uhs.ok0.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(1135:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=236/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok0 f AAq S lo hi Axq
end uARO
namespace uARP
def ul5:=uhs.ul5 uhs.Joz
def ukn:=uhs.ukn uhs.Joz
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok1.X7,uhs.ok1.degree,uhs.ok1.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(236:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=245/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok1 f AAq S lo hi Axq
end uARP
namespace uARQ
def ul5:=uhs.ul5 uhs.Jo0
def ukn:=uhs.ukn uhs.Jo0
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok2.X7,uhs.ok2.degree,uhs.ok2.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(245:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=254/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok2 f AAq S lo hi Axq
end uARQ
namespace uARR
def ul5:=uhs.ul5 uhs.Jo1
def ukn:=uhs.ukn uhs.Jo1
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok3.X7,uhs.ok3.degree,uhs.ok3.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(254:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=263/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok3 f AAq S lo hi Axq
end uARR
namespace uARS
def ul5:=uhs.ul5 uhs.Jo2
def ukn:=uhs.ukn uhs.Jo2
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.K6.X7,uhs.K6.degree,uhs.K6.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(263:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=272/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.K6 f AAq S lo hi Axq
end uARS
namespace uART
def ul5:=uhs.ul5 uhs.Jo3
def ukn:=uhs.ukn uhs.Jo3
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.K7.X7,uhs.K7.degree,uhs.K7.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(272:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=281/100)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.K7 f AAq S lo hi Axq
end uART
namespace End77
def ul5:=uhs.ul5 uhs.Idf
def ukn:=uhs.ukn uhs.Idf
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=5000000000000000000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.K8.X7,uhs.K8.degree,uhs.K8.height⟩
theorem uqv {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (S:Finset I) (lo:(281:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2911/1000)
  (Axq:Dmg f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Nd (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
    ABm (ZG f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.K8 f AAq S lo hi Axq
end End77
theorem u4h {Kc Kl:I->K} (f:Model Kc Kl) (AAq:UT 1 f.F<=197)
  (AGy:Finset I) (lo:(1135:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2911/1000)
  (Axq:Dmg f.k AGy ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY) (many:∀ z∈S,A<=(Az z).card)
  (C6r:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (nonzero:∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (KG:∀ z∈S,ufs Kc Kl (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (236/100) with Bdl | Bdl
 .exact uhs.u4h _ uhs.ok0 f AAq AGy lo Bdl Axq S P Az deg many C6r onF nonzero KG
 rcases le_total ((f.WF:ℚ)/wY) (245/100) with CEC | CEC
 .exact uhs.u4h _ uhs.ok1 f AAq AGy Bdl CEC Axq S P Az deg many C6r onF nonzero KG
 rcases le_total ((f.WF:ℚ)/wY) (254/100) with Ckg | Ckg
 .exact uhs.u4h _ uhs.ok2 f AAq AGy CEC Ckg Axq S P Az deg many C6r onF nonzero KG
 rcases le_total ((f.WF:ℚ)/wY) (263/100) with cut3 | cut3
 .exact uhs.u4h _ uhs.ok3 f AAq AGy Ckg cut3 Axq S P Az deg many C6r onF nonzero KG
 rcases le_total ((f.WF:ℚ)/wY) (272/100) with cut4 | cut4
 .exact uhs.u4h _ uhs.K6 f AAq AGy cut3 cut4 Axq S P Az deg many C6r onF nonzero KG
 rcases le_total ((f.WF:ℚ)/wY) (281/100) with cut5 | cut5
 .exact uhs.u4h _ uhs.K7 f AAq AGy cut4 cut5 Axq S P Az deg many C6r onF nonzero KG
 exact uhs.u4h _ uhs.K8 f AAq AGy cut5 hi Axq S P Az deg many C6r onF nonzero KG

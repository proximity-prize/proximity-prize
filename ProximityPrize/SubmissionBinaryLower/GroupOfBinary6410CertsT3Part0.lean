import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.u53
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (MG)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 2874 else if k=1 then 2872 else if k=2 then 2870 else 3438
def AWV (t v:ℕ):ℕ:=8476685559+1140*v-2*t
noncomputable def ACq (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (AWV t v:ℤ)=8476685559-2*(t:ℤ)+1140*(v:ℤ):=by
 unfold AWV
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem uj1 (w s n:ℕ):
  AiE w s n=
   (PU w s n n 0,PU w s n n 1,
    PU w s n n 3,PU w s n n 4):=by
 have Axc:∀ d∈Finset.range n,
   Bch w s d=
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have C1N:MG n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:BTe s n d=CCi s d:=by
   simp[BTe,CCi,C1N]
  have hch:uqr w s n d=Cws w s d:=by
   simp[uqr,usn,Cws,C1N,hdw,CCi,
    Nat.mul_comm]
  simp[Bch,ukP,hdw,hch]
 have h1:(AiE w s n).1=PU w s n n 0:=by
  unfold AiE PU
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h2:(AiE w s n).2.1=PU w s n n 1:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h3:(AiE w s n).2.2.1=PU w s n n 3:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h4:(AiE w s n).2.2.2=PU w s n n 4:=by
  unfold AiE PU
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 ext<;>assumption
private theorem uut:
  Qc 2874 1260=8465400345/\Sv 2874 1260=20055708958025:=
 O3 (by decide+kernel)
private theorem uuu:
  Qc 2872 1260=8452501018/\Sv 2872 1260=20014090050747:=
 O3 (by decide+kernel)
private theorem uuv:
  Qc 2870 1260=8439611775/\Sv 2870 1260=19972529065965:=
 O3 (by decide+kernel)
private theorem uuw:
  Qc 3438 1260=12505392411/\Sv 3438 1260=34255890762933:=
 O3 (by decide+kernel)
private theorem uuH:
  Qc 2874 1259=8459965665/\Sv 2874 1259=20039546813665:=
 O3 (by decide+kernel)
private theorem uuI:
  Qc 2871 1259=8440633914/\Sv 2871 1259=19977189687525:=
 O3 (by decide+kernel)
private theorem uuJ:
  Qc 2868 1259=8421324834/\Sv 2868 1259=19914962738267:=
 O3 (by decide+kernel)
private theorem uuK:
  Qc 3435 1259=12473513940/\Sv 3435 1259=34139215730405:=
 O3 (by decide+kernel)
private def tW (q T H k:ℕ):ℤ:=
 (Qc (depth k) 1260:ℤ)*((T:ℤ)+1)-q*Sv (depth k) 1260 -
  ((Qc (depth k-k) 1259:ℤ)*((T:ℤ)-H+1) -
   q*Sv (depth k-k) 1259)
private def BrZ (q T H:ℕ) (n₀ LG v:ℤ):ℤ:=
 let c:=tW q T H 2
 2097152*c+n₀*(tW q T H 0-c)+LG*(tW q T H 1-c)+
  v*(tW q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (Kw:∀ i,k i<=3):
  (∑ i,tW q T H (k i))=
   BrZ q T H (ACq k 0) (ACq k 1) (ACq k 3):=by
 let c:=tW q T H 2
 have term (i:I):
   tW q T H (k i)=
   c+(if k i=0 then tW q T H 0-c else 0)+
    (if k i=1 then tW q T H 1-c else 0)+
    (if k i=3 then tW q T H 3-c else 0):=by
  have hk:=Kw i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  ACq,BrZ,c]
 rfl
namespace Low35
private theorem u3A:
  PU 1048575 1260 8082 1261=
   ![795691,668380440,0,700846685682780,662475329641647795,0,0,0]:=
 AGC (by decide+kernel)
private theorem GTG:
  PU 1048575 1260 8082 8081=
   ![9392301,40818849150,0,42801618999555030,232233442215410401995,0,0,0]:=AGB u3A (by decide+kernel)
private theorem u3B:
  PU 1048575 1260 8082 8082=
   ![9393561,40829031210,0,42812295652326360,232319720246455519725,0,0,0]:=AG9 GTG (by decide+kernel)
private theorem ufc:
  AiE 1048575 1260 8082=
   (9393561,40829031210,42812295652326360,232319720246455519725):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  PU 1048575 1259 8077 1260=
   ![794430,666791580,0,699180647602710,660376121660759595,0,0,0]:=
 AGC (by decide+kernel)
private theorem G1p:
  PU 1048575 1259 8077 8076=
   ![9379182,40736123244,0,42714874695225462,231618827282873484219,0,0,0]:=AGB u1n (by decide+kernel)
private theorem u1o:
  PU 1048575 1259 8077 8077=
   ![9380441,40746290928,0,42725536273683851,231704930190503433783,0,0,0]:=AG9 G1p (by decide+kernel)
private theorem ufa:
  AiE 1048575 1259 8077=
   (9380441,40746290928,42725536273683851,231704930190503433783):=by
 rw[uj1,u1o];rfl
private def Bxp (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*9393561-q*40829031210) -
  (((T:ℤ)+1)*42812295652326360-q*232319720246455519725)
private def Bxo (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*9380441-q*40746290928) -
  (((T:ℤ)-H+1)*42725536273683851-q*231704930190503433783)
private def Bc5 (q H:ℕ) (W WF n₀ LG v:ℤ):ℤ:=
 let T:=20878215*q
 Bxp q T W-Bxo q T H W WF-2*BrZ q T H n₀ LG v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG v:ℕ) (DQm:t<=629145) (lower:327110<=t) (O1:328580+2*v<=t+4*n₀+2*LG):
  0<Bc5 q ((if upper then 42 else 0)*q)
   (8476685559-2*(t:ℤ)+1140*(v:ℤ)) ((t:ℤ)+5242874) n₀ LG v:=by
 have BY0:(t:ℤ)<=629145:=by exact_mod_cast DQm
 have hl:(327110:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:328580+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(LG:ℤ):=by
  exact_mod_cast O1
 have Cya:0<=(n₀:ℤ):=by positivity
 have DFi:0<=(LG:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[Bc5,Bxp,Bxo,BrZ,tW,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[hl,BY0,hg,Cya,DFi,hv]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ LG v:ℕ) (ht:t<=629145) (DQm:t<=629145) (lower:327110<=t) (O1:328580+2*v<=t+4*n₀+2*LG):
  0<Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v:=by
 let M:=fun H=>Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ LG v DQm lower O1
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ LG v DQm lower O1
 have eq:(42*(q:ℤ))*M H=
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M Bc5 Bxp Bxo BrZ tW
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have ACX:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg ACX p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*8081<=W) (r:q*8081<=T+1):
  (AUh 1048575 W 1260 q T 8081 1:ℤ)=Bxp q T W:=by
 have h:=ulF 1048575 W 1260 q T 8081 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold Bxp
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*8076<=W-WF) (r:q*8076<=T-H+1):
  (AUh 1048575 (W-WF) 1259 q (T-H) 8076 2:ℤ)=
   Bxo q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1259 q (T-H) 8076 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold Bxo
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5569984<=WF) (hi:WF<5872020) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (O1:328580+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1):
  let W:=AWV (WF-5242874) (ACq k 3)
  let T:=20878215*q
  (∑ i,Fintype.card (sS (depth (k i)) 1260 q T))+
    Fintype.card (AMF wY (W-WF) 1259 q (T-H) 8076)<
   Fintype.card (AMF wY W 1260 q T 8081)+
    ∑ i,Fintype.card (sS (depth (k i)-k i) 1259 q (T-H)):=by
 dsimp only
 let W:=AWV (WF-5242874) (ACq k 3)
 let T:=20878215*q
 change (∑ i,Fintype.card (sS (depth (k i)) 1260 q T))+
   Fintype.card (AMF wY (W-WF) 1259 q (T-H) 8076)<
  Fintype.card (AMF wY W 1260 q T 8081)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 1259 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*8081<=W:=by dsimp[W,AWV];omega
 have hcW:1048575*8076<=W-WF:=by dsimp[W,AWV];omega
 have hWF:WF<=W:=by omega
 have hsT:q*8081<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*8076<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have AxE (i:I):
   tW q T H (k i)=
    (Fintype.card (sS (depth (k i)) 1260 q T):ℤ) -
     Fintype.card (sS (depth (k i)-k i) 1259 q (T-H)):=by
  have hd:depth (k i)<=3438:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1260+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1259+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold tW
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 1260 q T 8081 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 1259 q (T-H) 8076 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (ACq k 0) (ACq k 1)
  (ACq k 3) (by omega) (by omega) (by omega) O1
 rw[Nat.sub_add_cancel lo] at hp
 change 0<Bc5 q H W WF (ACq k 0) (ACq k 1) (ACq k 3) at hp
 have ASi:(AUh 1048575 (W-WF) 1259 q (T-H) 8076 2:ℤ)+
   2*(∑ i,tW q T H (k i))<(AUh 1048575 W 1260 q T 8081 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k Kw]
  unfold Bc5 at hp
  dsimp only[T]
  linarith only[hp]
 simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
 change (∑ i,Fintype.card (sS (depth (k i)) 1260 q T))+
   Fintype.card (AMF 1048575 (W-WF) 1259 q (T-H) 8076)<
  Fintype.card (AMF 1048575 W 1260 q T 8081)+
   ∑ i,Fintype.card (sS (depth (k i)-k i) 1259 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.u53
end
namespace ProximityPrize.SubmissionBinaryLower.u53
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (VJ)
open ucU (charge)
open uda (ALw)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (ACC:∀ i,k i=3→i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=>⟨ACC i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  VJ WF k Az=(WF:ℤ)-1048574 -∑ i∈Az,charge (k i):=by
 have ACa:(∑ i∈Az,charge (k i))=
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0)+
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold VJ
 rw[ACa,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem u2k (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:92900<=VJ WF k Az):
  328580+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge]
 have ACa:(∑ i∈Az,charge (k i))=
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(ACq k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az ACC,ACq]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=ACq k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have ACX:=count_le 1
 rw[upq,ACa] at O1
 omega
theorem Jq0 (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (EG5:WF-5242874+4*ACq k 0+2*ACq k 1<428600):
  VJ WF k Az<=192919:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge]
 have ACa:(∑ i∈Az,charge (k i))=
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(ACq k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az ACC,ACq]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=ACq k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have ACX:=count_le 1
 rw[upq,ACa]
 omega
theorem CxD (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:92900<=VJ WF k Az):
  AWV (WF-5242874) (ACq k 3)<∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
   5746-2*charge (k i)+(if k i=3 then 1140 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have ACa:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
   5746*(Az.card:ℤ)-2*(∑ i∈Az,charge (k i))+1140*(ACq k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,uqT,urF k Az ACC,ACq]
  ring
 have hW:=uoZ (WF-5242874) (ACq k 3) (by omega)
 rw[upq] at O1
 omega
theorem EWN (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (ACC:∀ i,k i=3→i∈Az) (ord:I->ℕ)
  (AdN:∀ i,ALw (depth (k i)) (k i) 1260<=ord i):
  5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):5746+1258*charge (k i)+(if k i=3 then 1140 else 0)<=
   (ord i:ℤ):=by
  have h:(ALw (depth (k i)) (k i) 1260:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast AdN i
  have hk:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth,ALw] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,
  uqT,urF k Az ACC] at h
 rw[ACq,mul_comm 5746 (Az.card:ℤ),mul_comm 1140]
 exact h
theorem EWB (WF v W:ℕ) (hi:WF<5872020) (hv:v<=96471)
  (hW:W<=AWV (WF-5242874) v+1260*(WF-(wY-1))):
  W<=14662944909:=by
 change W<=AWV (WF-5242874) v+1260*(WF-1048574) at hW
 unfold AWV at hW
 omega
theorem AsM (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=AWV (WF-5242874) (ACq k 3)+1260*(WF-(wY-1)))
  (bounded:VJ WF k Az<=192919)
  (AdN:5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(2873:ℤ)*((Az.card:ℤ)-1476660)<=
   242877901:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (ACq k 3) (by omega)
 change W<=_+1260*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (VJ)
open ubx (Tg)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure EXR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Q:Nd (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=13123
 AAq:∀ j a,((Q.coeff j).coeff a).natDegree<=20931135*q
 BfU:Vi Q wY<=
  AWV (f.WF-5242874) (ACq f.k 3)+1260*(f.WF-(wY-1))
 order:∀ i,ALw (depth (f.k i)) (f.k i) 1260<=
  YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
 roots:∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  ABm (ZG f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  92900<=VJ f.WF f.k Az->triEval Q z P=0
theorem Bx1 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5569984<=f.WF) (LN:f.WF<5872020)
  (height:UT q f.F<=42*q)
  (Ask:328580+2*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1):
  ∃ Q,EXR f Q:=by
 let H:=UT q f.F
 let T:=20878215*q
 let W:=AWV (f.WF-5242874) (ACq f.k 3)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have AKg:=Low35.u24 q H f.WF hq height lo hl LN f.k (uo3 f) Ask
 change (∑ i,Fintype.card (sS (m i) 1260 q T))+
   Fintype.card (AMF wY (W-f.WF) 1259 q (T-H) 8076)<
  Fintype.card (AMF wY W 1260 q T 8081)+
   ∑ i,Fintype.card (sS (m i-f.k i) 1259 q (T-H)) at AKg
 have BmV:Fintype.card (Aua Empty 1260 JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:
   Fintype.card (AyE Empty 1260 JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have AN3:
   (∑ i,Fintype.card (sS (m i) 1260 q T))+
    (∑ r:Empty,Fintype.card (ubo.ATL (m (r.elim:I))
     1260 (r.elim:ℕ) 8081 (T+1260*H)))+
    Fintype.card (Aua Empty 1260 JB T H Empty.elim)+
    Fintype.card (AMF wY (W-AAE wY f.F) 1259 q (T-UT q f.F) 8076)<
   Fintype.card (AMF wY W 1260 q T 8081)+
    (∑ i,Fintype.card (sS (m i-f.k i) 1259 q (T-H)))+
    Fintype.card (AyE Empty 1260 JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using AKg
 obtain ⟨u,v,proper,total,ABd,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1260) (q:=q) (T:=T) (H:=H) (J:=8081) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.degree f.ord f.ATb
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) AN3
 have FDU:=udj.uq4 f.F (source q T u) 1260 8081
  (f.degree 0) f.Uu.le total
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1260) (q:=q) (T:=T) (H:=H)
   (J:=8081) (by decide) (by decide)
   BinaryIRSProfile.domain (Tg Kc Kl q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.Uu f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper FDU ABd regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have he:E=∅:=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using Doa
 have AYG:T+1260*H<=20931135*q:=by
  calc
   T+1260*H<=T+1260*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1260 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(AAq j a).trans AYG
 .simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using BfU
 .intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 .intro z P Az pd van agree many ACC O1
  have load:=CxD f.WF lo hi f.k (uo3 f) Az many ACC O1
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open udo (AQc)
def BL9 (q:ℕ):AQc:=⟨true,886,2905315170,323,164,427921,9541290173,(if q=1 then 12444508191 else 20119447838),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 2873 13123 14662944909 242877901 q
   (20931135*q) (200000000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ)
open ubx (A ufs Tg udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ABT {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (hl:5569984<=f.WF) (hu:f.WF<5872020)
  (EG5:f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1<428600)
  (O1:∀ z∈S,92900<=VJ f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 .obtain ⟨AF7,BIn⟩:=nonempty
  let d (z:K) (hz:z∈S):yK f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.Azg
  have onF (z:K) (hz:z∈S):ABm (ZG f.F z) (P z)=0:=by
   rw[<-(d z hz).message,<-(d z hz).AV0]
   unfold ubY.Mt.F
   exact (d z hz).D.A1m
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).ARs ▸ (d z hz).D.A5a
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
   rw[<-(d z hz).ARs,(d z hz).BR9,(d z hz).message,(d z hz).Atw]
  have ACC (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<-(d z hz).ARs]
   exact (d z hz).BO1 i ((d z hz).orders ▸ h)
  have hv:ACq f.k 3<=96471:=by
   change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
   omega
  have Kw:=uo3 f
  have Ask:=u2k f.WF lo f.k Kw (Az AF7) (many AF7 BIn) (ACC AF7 BIn) (O1 AF7 BIn)
  obtain ⟨Q,cert⟩:=Bx1 hq f lo hi hl hu height Ask
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz) (O1 z hz)
  have defBound (z:K) (hz:z∈S):
    (Vi Q wY:ℤ) -
     (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(2873:ℤ)*((Az z).card-(A:ℤ))<=242877901:=
   AsM f.WF _ lo hi f.k (Az z) _ cert.BfU
    (Jq0 f.WF lo f.k Kw (Az z) (many z hz) (ACC z hz) EG5) (EWN f.k Kw (Az z) (ACC z hz) _ cert.order)
  have AOE:AaN Kc Kl q S P Az (200000000000000000*q):=
   .lineOrder Q 2873 13123 (20931135*q) 14662944909 242877901 (BL9 q)
    (u1f q hq) cert.nonzero cert.degree cert.AAq
    (EWB f.WF _ _ hi hv cert.BfU) van defBound
  exact AOE.card_le hq deg many agree KG
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.u53
namespace ProximityPrize.SubmissionBinaryLower.uAQV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ)
open ubx (A ufs Tg udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ABT {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (EG5:f.WF-5242874+4*ul9.ACq f.k 0+2*ul9.ACq f.k 1<428600)
  (O1:∀ z∈S,(if ul9.Cw6 f.WF f.k then 82995 else 92900)<=VJ f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases h0:ul9.Cw6 f.WF f.k
 .exact ul9.ABT hq f lo hi height charge S P Az native KG lo h0 EG5 (by simpa only [if_pos h0] using O1)
 by_cases h1:f.WF<5569984
 .exact uwQ.ABT hq f lo hi height charge S P Az native KG (by omega) (by omega) EG5 (by simpa only [if_neg h0] using O1)
 exact u53.ABT hq f lo hi height charge S P Az native KG (by omega) (by omega) EG5 (by simpa only [if_neg h0] using O1)
end ProximityPrize.SubmissionBinaryLower.uAQV
namespace ProximityPrize.SubmissionBinaryLower.uAnp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ubx (A ufs Tg)
open udD (VJ uxR uu2)
open ucb
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem K3 {F:Wa (Polynomial K)}
  (ADE:Irreducible F) (D11:F.natDegree=1)
  (Fo3:(F.coeff 1).natDegree=4)
  (hlt:(AAE wY F:ℚ)/(wY:ℚ)<28/5):
  5242874<=AAE wY F/\AAE wY F<5872020:=by
 have A92:F.coeff 1≠0:=by
  rw[<-D11,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr ADE.ne_zero
 have hw1:utP.AiB wY (F.coeff 1)+(wY-1)<=AAE wY F:=by
  simpa only [one_mul] using uxR (le_rfl:AAE wY F<=AAE wY F) 1 A92
 have h1:=uu2 wY (F.coeff 1) A92
 rw[Fo3] at h1
 have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hmul:(AAE wY F:ℚ)*5<28*(wY:ℚ):=by
  have:=(div_lt_div_iff₀ hwQ (by norm_num:(0:ℚ)<5)).mp hlt
  linarith
 have BHX:AAE wY F*5<28*wY:=by exact_mod_cast hmul
 have hw:wY=1048575:=rfl
 rw[hw] at hw1 h1 BHX ⊢
 omega
private theorem K6 (core:DY3)
  {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902) (lo:5242874<=f.WF)
  (hi:f.WF<5872020) (height:UT q f.F<=42*q)
  (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 classical
 obtain ⟨AkO,XC,native⟩:=
  M4S hq f lo hi.le AAq (by omega) S P Az deg onF many agree
 let Cia:=S \ AkO
 let DKT:Prop:=541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let Cjg:Prop:=428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let threshold:ℤ:=if Cjg then ((if DKT then (46016-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (55638-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3) else (if ul9.Cw6 f.WF f.k then 82995 else 92900)
 have gt:threshold<=(if ul9.Cw6 f.WF f.k then 82995 else 92900):=by
  unfold threshold
  by_cases hu:Cjg
  .rw [if_pos hu]
   have bound (a b c:ℕ):
     (if DKT then (46016-(a:ℤ)-(c:ℤ)/204) else (55638-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3<=55638:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  .rw [if_neg hu]
 let ZU:=Cia.filter fun z=>threshold<=VJ f.WF f.k (Az z)+(if Cjg then (((Az z).card-1476660:ℕ):ℤ) else 0)
 let small:=Cia.filter fun z=>VJ f.WF f.k (Az z)+(if Cjg then (((Az z).card-1476660:ℕ):ℤ) else 0)<threshold
 have LHU:ZU.card<=200_000_000_000_000_000*q:=by
  by_cases hu:Cjg
  .by_cases hv:DKT
   .have Ask:541200+0*usg.ACq f.k 3<=
      f.WF-5242874+4*usg.ACq f.k 0+2*usg.ACq f.k 1:=by
     simpa only [DKT,ucg.count,usg.ACq,zero_mul,Nat.add_zero] using hv
    exact (usg.ABT hq f lo hi height charge ZU P Az
     (fun z hz=>native z (Finset.mem_filter.mp hz).1)
     (fun z hz=>KG z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) Ask (fun z hz=>by simpa only [threshold,if_pos hu,if_pos hv,show usg.ACq=ucg.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
   .have Ask:428600+0*upB.ACq f.k 3<=
      f.WF-5242874+4*upB.ACq f.k 0+2*upB.ACq f.k 1:=by
     simpa only [Cjg,ucg.count,upB.ACq,zero_mul,Nat.add_zero] using hu
    exact (upB.ABT hq f lo hi height charge ZU P Az
     (fun z hz=>native z (Finset.mem_filter.mp hz).1)
     (fun z hz=>KG z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<541200 at z;unfold upB.ACq;unfold ucg.count at z;omega) Ask (fun z hz=>by simpa only [threshold,if_pos hu,if_neg hv,show upB.ACq=ucg.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
  exact uAQV.ABT hq f lo hi height charge ZU P Az
    (fun z hz=>native z (Finset.mem_filter.mp hz).1)
    (fun z hz=>KG z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
    (by have z:=lt_of_not_ge hu;change _<428600 at z;unfold ul9.ACq;unfold ucg.count at z;omega) (fun z hz=>by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hz).2)
 have back {z:K} (hz:z∈small):z∈S:=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
 have LHr:small.card<=5_940_000_000_000_000_000*q-500_000_000*q:=
  RlD hq
   (SS9 core hq f lo hi AAq height charge small P Az
    (fun z hz=>native z (Finset.mem_filter.mp hz).1) (fun z hz=>KG z (back hz))
    (fun z hz=>by
     have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hz).2 gt
     have pos:0<=(if Cjg then (((Az z).card-1476660:ℕ):ℤ) else 0):=by split<;>positivity
     exact lt_of_le_of_lt (le_add_of_nonneg_right pos) raw)
    (fun hu z hz=>by
     have hu':Cjg:=hu
     simpa only [threshold,if_pos hu',DKT] using (Finset.mem_filter.mp hz).2))
   (fun z hz=>deg z (back hz)) (fun z hz=>many z (back hz))
   (fun z hz=>agree z (back hz)) (fun z hz=>KG z (back hz))
 have cover:S ⊆ AkO ∪ (ZU ∪ small):=by
  intro z hz
  by_cases he:z∈AkO
  .exact Finset.mem_union_left _ he
  .have hr:z∈Cia:=Finset.mem_sdiff.mpr ⟨hz,he⟩
   apply Finset.mem_union_right
   rcases lt_or_ge (VJ f.WF f.k (Az z)+(if Cjg then (((Az z).card-1476660:ℕ):ℤ) else 0)) threshold with O1 | O1
   .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,O1⟩)
   .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,O1⟩)
 have total:=(Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le ZU small) _))
 omega
private theorem K5 (core:DY3)
  {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (AAq:wYZ q f.F<=1902) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (onF:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 have A6W z hz i hi:=(agree z hz i).mp hi
 by_cases dense:124*q+1<=UT q f.F
 .have bound:=uAYd.SLV hq f AAq lo hi.le dense
   S P Az deg many A6W onF KG
  omega
 by_cases sparse:40*q+1<=UT q f.F
 .rcases Sx0 f lo hi.le AAq (by omega) S P Az deg onF many agree with small | orders
  .rcases hq with rfl|rfl<;>omega
  have bound:=uAYd.SLW hq f AAq lo hi.le
   sparse orders S P Az deg many A6W onF KG
  omega
 rcases ujq.SNA hq f (by omega) S P Az deg onF many agree KG with
  bound | Epk
 .omega
 have charge:uc1.charge f<289413:=by
  unfold uc1.charge ujq.Epk at*
  omega
 exact K6 core hq f AAq lo hi (by omega) charge S P Az deg onF many agree KG
theorem SNy (core:ucb.DY3):
  uACw.HRg 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
 classical
 intro Kc Kl q hq F irr invariant slope hw _ hz S P Az deg onF many agree KG
 let W:=AAE wY F
 obtain ⟨fc,CjI,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
   ⟨invariant,slope.le,le_rfl⟩
 by_cases case4:(F.coeff 1).natDegree=4/\(F.coeff 0).natDegree<=5/\(W:ℚ)/wY<28/5
 .obtain ⟨Fo3,DQS,hlt⟩:=case4
  have ⟨hlo,hhi⟩:=K3 irr slope Fo3 hlt
  have Iey:∀ j,(F.coeff j).natDegree<=5:=by
   intro j
   rcases (show j=0\/j=1\/2<=j by omega) with rfl | rfl | hj2
   .exact DQS
   .omega
   .rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<j)];simp
  let Loc (i:I):AHu (Polynomial K):=
   ucz.localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) fc
  have Cxm (i:I):Loc i≠0:=
   ukB.u4m (Polynomial.C (BinaryIRSProfile.domain i)) (Tg Kc Kl q i) fc
    (CjI ▸ irr.ne_zero)
  let k (i:I):ℕ:=ukB.C57 (Loc i)
  let f:Model Kc Kl q:={
   WF:=W
   fc:=fc
   F:=F
   eq:=CjI
   fw:=rfl
   qz:=hz.trans (by decide)
   slope:=slope
   invariant:=invariant
   irreducible:=irr
   BCh:=uzn.u7W irr (by omega)
   degree:=Iey
   Uu:=Fo3
   k:=k
   ord:=fun i=>ukB.u5r (Cxm i)
   ATb:=fun i=>ukB.uyc (Cxm i)
   lower:=(by decide:wY-1<=5242874).trans hlo
  }
  have K2:S.card<=6_140_000_000_000_000_000*q:=
   K5 core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree KG
  have hQ:(S.card:ℚ)<=((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast K2
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at hQ ⊢;linarith)
 .have K4:(W:ℚ)/(wY:ℚ)<=uxT.CeM:=by
   rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
   have BHX:W<=20751299:=by omega
   have h:(W:ℚ)<=20751299:=by exact_mod_cast BHX
   norm_num[wY,uxT.CeM]
   linarith
  have AAq:wYZ q F<=468:=by omega
  have ci:=uxT.Sxi (AXI:=468) Kc Kl hq K4 le_rfl fc
   (CjI ▸ uzn.u7W irr (by omega))
   (CjI ▸ slope) (by rw[<-CjI]) (CjI ▸ AAq) S P Az deg (CjI ▸ onF) many agree KG (CjI ▸ case4)
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];exact ci.trans (by norm_num))
end ProximityPrize.SubmissionBinaryLower.uAnp

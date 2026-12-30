import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
set_option linter.all false
section UnitGroupOfLarge0X42Profiles6430
section
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
 if k=0 then 6825 else if k=1 then 5089 else if k=2 then 3353 else 1778
def AWV (t v:ℕ):ℕ:=10455701759+322*v-1736*t
noncomputable def ACq (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
def Cw6 (WF:ℕ) (k:I->ℕ):Prop:=
 WF<5562358/\1000*(WF-5242874)+1300*(2*ACq k 0+ACq k 1)<=318958000+1197*ACq k 3
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (AWV t v:ℤ)=10455701759-1736*(t:ℤ)+322*(v:ℤ):=by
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
  Qc 6825 1734=71408412095/\Sv 6825 1734=367999642864960:=
 O3 (by decide+kernel)
private theorem uuu:
  Qc 5089 1734=38142620235/\Sv 5089 1734=152782302109480:=
 O3 (by decide+kernel)
private theorem uuv:
  Qc 3353 1734=15331339799/\Sv 3353 1734=43970978627472:=
 O3 (by decide+kernel)
private theorem uuw:
  Qc 1778 1734=3680735624/\Sv 1778 1734=6878404352247:=
 O3 (by decide+kernel)
private theorem uuH:
  Qc 6825 1733=71372156684/\Sv 6825 1733=367786821741526:=
 O3 (by decide+kernel)
private theorem uuI:
  Qc 5088 1733=38107897988/\Sv 5088 1733=152603790874495:=
 O3 (by decide+kernel)
private theorem uuJ:
  Qc 3351 1733=15304164215/\Sv 3351 1733=43867061623912:=
 O3 (by decide+kernel)
private theorem uuK:
  Qc 1775 1733=3665178059/\Sv 1775 1733=6840957074176:=
 O3 (by decide+kernel)
private theorem G4B:
  Qc 3535 1734=17232279840/\Sv 3535 1734=51461618050830:=
 O3 (by decide+kernel)
private theorem G4A:
  Qc 3533 1733=17202904058/\Sv 3533 1733=51344692224170:=
 O3 (by decide+kernel)
private def CMD (q T H d k:ℕ):ℤ:=
 (Qc d 1734:ℤ)*((T:ℤ)+1)-q*Sv d 1734 -
  ((Qc (d-k) 1733:ℤ)*((T:ℤ)-H+1)-q*Sv (d-k) 1733)
private def tW (q T H k:ℕ):ℤ:=CMD q T H (depth k) k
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
  PU 1048575 1734 9964 1735=
   ![1505980,1740912880,0,1825476852689560,2374489016135945170,0,0,0]:=
 AGC (by decide+kernel)
private theorem GTG:
  PU 1048575 1734 9964 9963=
   ![15777446,85207583838,0,89346528982680226,598667216863653341008,0,0,0]:=AGB u3A (by decide+kernel)
private theorem u3B:
  PU 1048575 1734 9964 9964=
   ![15779180,85224859680,0,89364643997202865,598847696753342393365,0,0,0]:=AG9 GTG (by decide+kernel)
private theorem ufc:
  AiE 1048575 1734 9964=
   (15779180,85224859680,89364643997202865,598847696753342393365):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  PU 1048575 1733 9959 1734=
   ![1504245,1737904390,0,1822322226792055,2369018894829671500,0,0,0]:=
 AGC (by decide+kernel)
private theorem G1p:
  PU 1048575 1733 9959 9958=
   ![15760549,85073131478,0,89205545621067287,597421832475805013708,0,0,0]:=AGB u1n (by decide+kernel)
private theorem u1o:
  PU 1048575 1733 9959 9959=
   ![15762282,85090388692,0,89223641102736559,597602027282267624284,0,0,0]:=AG9 G1p (by decide+kernel)
private theorem ufa:
  AiE 1048575 1733 9959=
   (15762282,85090388692,89223641102736559,597602027282267624284):=by
 rw[uj1,u1o];rfl
private def Bxp (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*15779180-q*85224859680) -
  (((T:ℤ)+1)*89364643997202865-q*598847696753342393365)
private def Bxo (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*15762282-q*85090388692) -
  (((T:ℤ)-H+1)*89223641102736559-q*597602027282267624284)
private def Bc5 (q H:ℕ) (W WF n₀ LG v:ℤ):ℤ:=
 let T:=35187308*q
 Bxp q T (W+547820000)-Bxo q T H (W+547820000) WF -
  2*(BrZ q T H n₀ LG v+1505000*
   (CMD q T H 3535 2-tW q T H 2+875238*((T:ℤ)+1734*H+1)))
private theorem K2 {t x y v:ℕ}
  (short:1000*t+1300*(2*x+y)<=318958000+1197*v)
  (vK:318675+2*v<=t+4*x+2*y):t<=319483:=by
 have AFX:350*t+103*v<=111819250:=by omega
 omega
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG v:ℕ) (DQm:t<=319483) (lower:0<=t) (short:1000*t+1300*(2*n₀+LG)<=318958000+1197*v)
  (O1:318675+2*v<=t+4*n₀+2*LG):
  0<Bc5 q ((if upper then 42 else 0)*q)
   (10455701759-1736*(t:ℤ)+322*(v:ℤ)) ((t:ℤ)+5242874) n₀ LG v:=by
 have BY0:(t:ℤ)<=319483:=by exact_mod_cast DQm
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:318675+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(LG:ℤ):=by
  exact_mod_cast O1
 have Cya:0<=(n₀:ℤ):=by positivity
 have DFi:0<=(LG:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have sh:1000*(t:ℤ)+1300*(2*(n₀:ℤ)+(LG:ℤ))<=318958000+1197*(v:ℤ):=by exact_mod_cast short
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[Bc5,Bxp,Bxo,BrZ,tW,CMD,depth,
   G4B.1,G4B.2,G4A.1,G4A.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[hl,BY0,hg,Cya,DFi,hv,sh]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ LG v:ℕ) (ht:t<=629145) (DQm:t<=319483) (lower:0<=t) (short:1000*t+1300*(2*n₀+LG)<=318958000+1197*v)
  (O1:318675+2*v<=t+4*n₀+2*LG):
  0<Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v:=by
 let M:=fun H=>Bc5 q H (AWV t v) (t+5242874:ℕ) n₀ LG v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ LG v DQm lower short O1
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ LG v DQm lower short O1
 have eq:(42*(q:ℤ))*M H=
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M Bc5 Bxp Bxo BrZ tW CMD
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by clear * - height;omega
 have ACX:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by clear * - hq;omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by clear * - height h₀ hp;omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg ACX p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*9963<=W) (r:q*9963<=T+1):
  (AUh 1048575 W 1734 q T 9963 1:ℤ)=Bxp q T W:=by
 have h:=ulF 1048575 W 1734 q T 9963 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold Bxp
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*9958<=W-WF) (r:q*9958<=T-H+1):
  (AUh 1048575 (W-WF) 1733 q (T-H) 9958 2:ℤ)=
   Bxo q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1733 q (T-H) 9958 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold Bxo
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (short:1000*(WF-5242874)+1300*(2*ACq k 0+ACq k 1)<=318958000+1197*ACq k 3)
  (O1:318675+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1)
  (R:Finset I) (size:R.card=1505000) (reg:∀ i∈R,k i=2):
  let W:=AWV (WF-5242874) (ACq k 3)+547820000
  let T:=35187308*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 182 else 0)
  (∑ i,Fintype.card (sS (m i) 1734 q T))+
    1505000*(875238*(T+1734*H+1))+
    Fintype.card (AMF wY (W-WF) 1733 q (T-H) 9958)<
   Fintype.card (AMF wY W 1734 q T 9963)+
    ∑ i,Fintype.card (sS (m i-k i) 1733 q (T-H)):=by
 dsimp only
 let W:=AWV (WF-5242874) (ACq k 3)+547820000
 let T:=35187308*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 182 else 0)
 change (∑ i,Fintype.card (sS (m i) 1734 q T))+
   1505000*(875238*(T+1734*H+1))+
   Fintype.card (AMF wY (W-WF) 1733 q (T-H) 9958)<
  Fintype.card (AMF wY W 1734 q T 9963)+
   ∑ i,Fintype.card (sS (m i-k i) 1733 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have AD1:=K2 short O1
 have hsW:1048575*9963<=W:=by dsimp[W,AWV];omega
 have hcW:1048575*9958<=W-WF:=by dsimp[W,AWV];omega
 have hWF:WF<=W:=by omega
 have hsT:q*9963<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*9958<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have AxE (i:I):
   CMD q T H (m i) (k i)=
    (Fintype.card (sS (m i) 1734 q T):ℤ) -
     Fintype.card (sS (m i-k i) 1733 q (T-H)):=by
  have hd:m i<=7007:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(1734+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1733+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold CMD
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):CMD q T H (m i) (k i)=tW q T H (k i)+
    (if i∈R then CMD q T H 3535 2-tW q T H 2 else 0):=by
  by_cases hi:i∈R
  .unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (tW _ _ _ _),sub_add_cancel]
   rfl
  .simp only[m,if_neg hi,add_zero,tW]
 have grouped:(∑ i,CMD q T H (m i) (k i))=
   BrZ q T H (ACq k 0) (ACq k 1) (ACq k 3)+
    1505000*(CMD q T H 3535 2-tW q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,u2F q T H k Kw]
 have low:=(uki 1048575 W 1734 q T 9963 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 1733 q (T-H) 9958 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (ACq k 0) (ACq k 1)
  (ACq k 3) (by omega) AD1 (by omega) short O1
 rw[Nat.sub_add_cancel lo] at hp
 have ASi:(AUh 1048575 (W-WF) 1733 q (T-H) 9958 2:ℤ)+
   2*((∑ i,CMD q T H (m i) (k i))+((1505000*(875238*(T+1734*H+1)):ℕ):ℤ))<
   (AUh 1048575 W 1734 q T 9963 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,grouped]
  unfold Bc5 at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
 change (∑ i,Fintype.card (sS (m i) 1734 q T))+
   1505000*(875238*(T+1734*H+1))+
   Fintype.card (AMF 1048575 (W-WF) 1733 q (T-H) 9958)<
  Fintype.card (AMF 1048575 W 1734 q T 9963)+
   ∑ i,Fintype.card (sS (m i-k i) 1733 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.ul9
end
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
  (O1:82995<=VJ WF k Az):
  318675+2*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1:=by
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
theorem CxD (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:82995<=VJ WF k Az):
  AWV (WF-5242874) (ACq k 3)<∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
   11914-1736*charge (k i)+(if k i=3 then 322 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have ACa:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
   11914*(Az.card:ℤ)-1736*(∑ i∈Az,charge (k i))+322*(ACq k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,uqT,urF k Az ACC,ACq]
  ring
 have hW:=uoZ (WF-5242874) (ACq k 3) (by omega)
 rw[upq] at O1
 omega
theorem EWN (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (ACC:∀ i,k i=3→i∈Az) (ord:I->ℕ)
  (AdN:∀ i,ALw (depth (k i)) (k i) 1734<=ord i):
  11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):11914+(-2:ℤ)*charge (k i)+(if k i=3 then 322 else 0)<=
   (ord i:ℤ):=by
  have h:(ALw (depth (k i)) (k i) 1734:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast AdN i
  have hk:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth,ALw] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,
  uqT,urF k Az ACC] at h
 rw[ACq,mul_comm 11914 (Az.card:ℤ),mul_comm 322]
 exact h
theorem EWB (WF v W:ℕ) (hi:WF<5872020) (hv:v<=96471)
  (hW:W<=AWV (WF-5242874) v+1734*(WF-(wY-1))):
  W<=17759681621:=by
 change W<=AWV (WF-5242874) v+1734*(WF-1048574) at hW
 unfold AWV at hW
 omega
theorem AsM (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=AWV (WF-5242874) (ACq k 3)+1734*(WF-(wY-1)))
  (bounded:82995<=VJ WF k Az)
  (AdN:11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(5957:ℤ)*((Az.card:ℤ)-1476660)<=
   143913329:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (ACq k 3) (by omega)
 change W<=_+1734*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.ul9
end
end UnitGroupOfLarge0X42Profiles6430

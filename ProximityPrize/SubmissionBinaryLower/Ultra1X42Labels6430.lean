import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.upB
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
 if k=0 then 1215 else if k=1 then 1041 else if k=2 then 867 else 1131
def AWV (t v Ask:ℕ):ℕ:=2611217639+813*v-174*t-174*min 16800 ((Ask-428600)/5)
noncomputable def ACq (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
theorem uoZ (t v Ask:ℕ) (ht:t<=629145):
  (AWV t v Ask:ℤ)=2611217639-174*((min 16800 ((Ask-428600)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
 unfold AWV
 omega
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
  Qc 1215 407=512414236/\Sv 1215 407=488503206990:=
 ubt.O3 (by decide+kernel)
private theorem uuu:
  Qc 1041 407=366828523/\Sv 1041 407=307694245718:=
 ubt.O3 (by decide+kernel)
private theorem uuv:
  Qc 867 407=245917750/\Sv 867 407=178258509526:=
 ubt.O3 (by decide+kernel)
private theorem uuw:
  Qc 1131 407=439050778/\Sv 1131 407=394259901638:=
 ubt.O3 (by decide+kernel)
private theorem uuH:
  Qc 1215 406=511348680/\Sv 1215 406=487295817210:=
 ubt.O3 (by decide+kernel)
private theorem uuI:
  Qc 1040 406=365321155/\Sv 1040 406=306050325335:=
 ubt.O3 (by decide+kernel)
private theorem uuJ:
  Qc 865 406=244191755/\Sv 865 406=176592933460:=
 ubt.O3 (by decide+kernel)
private theorem uuK:
  Qc 1128 406=435639975/\Sv 1128 406=390171948327:=
 ubt.O3 (by decide+kernel)
private theorem G4B:
  Qc 915 407=276807886/\Sv 915 407=209326617590:=
 O3 (by decide+kernel)
private theorem G4A:
  Qc 913 406=274937795/\Sv 913 406=207445865572:=
 O3 (by decide+kernel)
private def CMD (q T H d k:ℕ):ℤ:=
 (Qc d 407:ℤ)*((T:ℤ)+1)-q*Sv d 407 -
  ((Qc (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*Sv (d-k) 406)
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
  PU 1048575 407 2520 408=
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 AGC (by decide+kernel)
private theorem u3B:
  PU 1048575 407 2520 2520=
   ![944076,1282186136,0,1344468141311372,2275590363884905298,0,0,0]:=AGB u3A (by decide+kernel)
private theorem ufc:
  AiE 1048575 407 2520=
   (944076,1282186136,1344468141311372,2275590363884905298):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  PU 1048575 406 2515 407=
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 AGC (by decide+kernel)
private theorem u1o:
  PU 1048575 406 2515 2515=
   ![939930,1273978810,0,1335862145722150,2256521674546630760,0,0,0]:=AGB u1n (by decide+kernel)
private theorem ufa:
  AiE 1048575 406 2515=
   (939930,1273978810,1335862145722150,2256521674546630760):=by
 rw[uj1,u1o];rfl
private def Bxp (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*944076-q*1282186136) -
  (((T:ℤ)+1)*1344468141311372-q*2275590363884905298)
private def Bxo (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*939930-q*1273978810) -
  (((T:ℤ)-H+1)*1335862145722150-q*2256521674546630760)
private def Bc5 (q H:ℕ) (W WF n₀ LG v:ℤ):ℤ:=
 let T:=12435251*q
 Bxp q T (W+144480000)-Bxo q T H (W+144480000) WF -
  2*(BrZ q T H n₀ LG v+1505000*
   (CMD q T H 915 2-tW q T H 2+54912*((T:ℤ)+407*H+1)))
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG v:ℕ) (lower:0<=t) (O1:428600+0*v<=t+4*n₀+2*LG):
  0<Bc5 q ((if upper then 42 else 0)*q)
   ((2611217639-174*((min 16800 (((t+4*n₀+2*LG)-428600)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ LG v:=by
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:428600+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(LG:ℤ):=by
  exact_mod_cast O1
 have Cya:0<=(n₀:ℤ):=by positivity
 have DFi:0<=(LG:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have LN:5*(2611217639-174*((min 16800 (((t+4*n₀+2*LG)-428600)/5):ℕ):ℤ))>=
   5*2611217639-174*((t:ℤ)+4*n₀+2*LG-428600):=by omega
 generalize (2611217639-174*((min 16800 (((t+4*n₀+2*LG)-428600)/5):ℕ):ℤ))=W at LN ⊢
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[Bc5,Bxp,Bxo,BrZ,tW,CMD,depth,
   G4B.1,G4B.2,G4A.1,G4A.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[hl,hg,Cya,DFi,hv,LN]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ LG v:ℕ) (ht:t<=629145) (lower:0<=t) (O1:428600+0*v<=t+4*n₀+2*LG):
  0<Bc5 q H (AWV t v (t+4*n₀+2*LG)) (t+5242874:ℕ) n₀ LG v:=by
 let M:=fun H=>Bc5 q H (AWV t v (t+4*n₀+2*LG)) (t+5242874:ℕ) n₀ LG v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*LG) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ LG v lower O1
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*LG) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ LG v lower O1
 have eq:(42*(q:ℤ))*M H=
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M Bc5 Bxp Bxo BrZ tW CMD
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
private theorem upv (W q T:ℕ) (hW:1048575*2519<=W) (r:q*2519<=T+1):
  (AUh 1048575 W 407 q T 2519 1:ℤ)=Bxp q T W:=by
 have h:=ulF 1048575 W 407 q T 2519 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold Bxp
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*2514<=W-WF) (r:q*2514<=T-H+1):
  (AUh 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ)=
   Bxo q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2514 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold Bxo
 linear_combination h
private theorem K3 (t v p:ℕ) (ht:t<=629145):
  2642469521<=AWV t v p+144480000:=by
 unfold AWV
 omega
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (Kw:∀ i,k i<=3)
  (O1:428600+0*ACq k 3<=WF-5242874+4*ACq k 0+2*ACq k 1)
  (R:Finset I) (size:R.card=1505000) (reg:∀ i∈R,k i=2):
  let W:=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)+144480000
  let T:=12435251*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
  (∑ i,Fintype.card (sS (m i) 407 q T))+
    1505000*(54912*(T+407*H+1))+
    Fintype.card (AMF wY (W-WF) 406 q (T-H) 2514)<
   Fintype.card (AMF wY W 407 q T 2519)+
    ∑ i,Fintype.card (sS (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)+144480000
 let T:=12435251*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (sS (m i) 407 q T))+
   1505000*(54912*(T+407*H+1))+
   Fintype.card (AMF wY (W-WF) 406 q (T-H) 2514)<
  Fintype.card (AMF wY W 407 q T 2519)+
   ∑ i,Fintype.card (sS (m i-k i) 406 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2642469521<=W:=K3 (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1) (by omega)
 have hsW:1048575*2519<=W:=by omega
 have hcW:1048575*2514<=W-WF:=by omega
 have hWF:WF<=W:=by omega
 have hsT:q*2519<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*2514<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have AxE (i:I):
   CMD q T H (m i) (k i)=
    (Fintype.card (sS (m i) 407 q T):ℤ) -
     Fintype.card (sS (m i-k i) 406 q (T-H)):=by
  have hd:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(407+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold CMD
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):CMD q T H (m i) (k i)=tW q T H (k i)+
    (if i∈R then CMD q T H 915 2-tW q T H 2 else 0):=by
  by_cases hi:i∈R
  .unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (tW _ _ _ _),sub_add_cancel]
   rfl
  .simp only[m,if_neg hi,add_zero,tW]
 have grouped:(∑ i,CMD q T H (m i) (k i))=
   BrZ q T H (ACq k 0) (ACq k 1) (ACq k 3)+
    1505000*(CMD q T H 915 2-tW q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,u2F q T H k Kw]
 have low:=(uki 1048575 W 407 q T 2519 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 406 q (T-H) 2514 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (ACq k 0) (ACq k 1)
  (ACq k 3) (by omega) (by omega) O1
 rw[Nat.sub_add_cancel lo] at hp
 have ASi:(AUh 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ)+
   2*((∑ i,CMD q T H (m i) (k i))+((1505000*(54912*(T+407*H+1)):ℕ):ℤ))<
   (AUh 1048575 W 407 q T 2519 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,grouped]
  unfold Bc5 at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
 change (∑ i,Fintype.card (sS (m i) 407 q T))+
   1505000*(54912*(T+407*H+1))+
   Fintype.card (AMF 1048575 (W-WF) 406 q (T-H) 2514)<
  Fintype.card (AMF 1048575 W 407 q T 2519)+
   ∑ i,Fintype.card (sS (m i-k i) 406 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.upB
end
namespace ProximityPrize.SubmissionBinaryLower.upB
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
theorem CxD (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (many:1476660<=Az.card) (ACC:∀ i,k i=3→i∈Az)
  (O1:((55638-(ACq k 3:ℤ)/40-((min 16800 (((WF-5242874+4*ACq k 0+2*ACq k 1)-428600)/5):ℕ):ℤ))-(ACq k 3:ℤ)/3)<=VJ WF k Az+((Az.card-1476660:ℕ):ℤ)):
  AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)<∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
   2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have ACa:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
   2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(ACq k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,uqT,urF k Az ACC,ACq]
  ring
 have hW:=uoZ (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1) (by omega)
 rw[upq] at O1
 omega
private theorem IlJ (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I)
  (many:1476660<=Az.card) (low:ACq k 0+ACq k 1<=302740):
  VJ WF k Az<=1712745:=by
 have term (i:I):(3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge
  split_ifs<;>omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,uqT] at h
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=ACq k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have ACX:=count_le 1
 rw[upq]
 omega
theorem EWN (k:I->ℕ) (Kw:∀ i,k i<=3)
  (Az:Finset I) (ACC:∀ i,k i=3→i∈Az) (ord:I->ℕ)
  (AdN:∀ i,ALw (depth (k i)) (k i) 407<=ord i):
  2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):2256+233*charge (k i)+(if k i=3 then 876 else 0)<=
   (ord i:ℤ):=by
  have h:(ALw (depth (k i)) (k i) 407:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast AdN i
  have hk:=Kw i
  interval_cases hki:k i<;>norm_num[charge,depth,ALw] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum,
  uqT,urF k Az ACC] at h
 rw[ACq,mul_comm 2256 (Az.card:ℤ),mul_comm 876]
 exact h
theorem EWB (WF v W:ℕ) {Ask:ℕ} (hi:WF<5872020) (hv:v<=96471)
  (hW:W<=AWV (WF-5242874) v Ask+407*(WF-(wY-1))):
  W<=4543319447:=by
 change W<=AWV (WF-5242874) v Ask+407*(WF-1048574) at hW
 unfold AWV at hW
 omega
theorem AsM (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=AWV (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1)+407*(WF-(wY-1)))
  (many:1476660<=Az.card) (low:ACq k 0+ACq k 1<=302740)
  (AdN:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(ACq k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1476660)<=
   408750464:=by
 have hg:=IlJ WF hi k Az many low
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (ACq k 3) (WF-5242874+4*ACq k 0+2*ACq k 1) (by omega)
 change W<=_+407*(WF-1048574) at hW
 omega
end
section
open udo (AQc)
def BL9 (q:ℕ):AQc:=⟨true,1484,2062169720,141,92,427993,16041808822,(if q=1 then 18101881390 else 28183915611),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 1128 4147 4543319447 408750464 q
   (12452345*q) (199900000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
section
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
theorem Mvk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (charge:uc1.charge f<289413)
  (low:ACq f.k 0+ACq f.k 1<=302740+2*ACq f.k 3):
  ∃ R:Finset I,R⊆udj.regular f/\ R.card=1505000:=by
 have Bzs:=ucg.Cib (Finset.univ:Finset I) f.k (uo3 f) (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at Bzs
 change 2097152=ACq f.k 0+ACq f.k 1+ACq f.k 2+ACq f.k 3 at Bzs
 change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
 have cover:(Finset.univ.filter fun i:I=>f.k i=2)⊆
    udj.regular f ∪ uc1.BO0 f:=by
  intro i hi
  have ki:=(Finset.mem_filter.mp hi).2
  by_cases h:ueK.yY f i
  .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
  .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have pair:ACq f.k 2<=(udj.regular f).card+(uc1.BO0 f).card:=
  (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1505000<=(udj.regular f).card by omega)
theorem M4G {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (R:Finset I) (sub:R⊆udj.regular f) (size:R.card=1505000)
  (d:ℕ->ℕ) (s b J T W₀:ℕ) (hs:1<=s) (hT:UT q f.F<=T) (hJ:2*(d 2+b)<=J+s)
  (AKg:
   let H:=UT q f.F
   let W:=W₀+2*b*1505000
   let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (sS (m i) s q T))+
    1505000*(AEF (d 2+b) s b J*(T+s*H+1))+
    Fintype.card (AMF wY (W-f.WF) (s-1) q (T-H) (J-5))<
   Fintype.card (AMF wY W s q T J)+
    ∑ i,Fintype.card (sS (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=1505000*UT q f.F/\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*UT q f.F)/\
   Vi Q wY<=W₀+s*(f.WF-(wY-1))/\
   (∀ i,ALw (d (f.k i)) (f.k i) s<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))/\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->ABm (ZG f.F z) P=0->
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z)->
    W₀<(∑ i∈Az,2*d (f.k i))->triEval Q z P=0:=by
 let H:=UT q f.F
 let W:=W₀+2*b*1505000
 let Ya:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+Ya i
 let JB:=W/(wY-1)
 have AsU (r:R):f.k r.val=2:=(Finset.mem_filter.mp (sub r.property)).2.1
 have AsA (r:R):yN (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (sub r.property)).2.2
 have regDepth (r:R):m r.val=d 2+b:=by simp only[m,Ya,AsU,if_pos r.property]
 have AeP:Fintype.card ↥R=1505000:=(Fintype.card_coe R).trans size
 have K2:(∑ r:R,Fintype.card (ubo.ATL (m r.val) s b J (T+s*H)))=
    1505000*(AEF (d 2+b) s b J*(T+s*H+1)):=by
  simp only[regDepth,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,AeP,
   ubo.CRD (d 2+b) s b J (T+s*H) hJ (by omega),AEF]
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have AN3:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ATL (m r.val) s b J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF wY (W-AAE wY f.F) (s-1) q (T-UT q f.F) (J-5))<
   Fintype.card (AMF wY W s q T J)+
    (∑ i,Fintype.card (sS (m i-f.k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,f.fw,K2,add_zero,add_zero]
  exact AKg
 obtain ⟨u,v,proper,total,ABd,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) hs hT (le_refl JB)
   BinaryIRSProfile.domain (Tg Kc Kl q) (ubx.ugF Kc Kl q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty->I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.degree f.ord f.ATb
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) AN3
 have FDU:=udj.uq4 f.F (source q T u) s J
  (f.degree 0) f.Uu.le total
 have marks (i:I) (hi:Ya i≠0):∃ r:R,r.val=i/\b=Ya i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact ⟨⟨i,h⟩,rfl,by simp only[Ya,if_pos h]⟩
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) hs
   BinaryIRSProfile.domain (Tg Kc Kl q)
   (fun r:R=>r.val) (Empty.elim:Empty->I)
   R b f.k m Ya (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (marks i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.Uu f.ord
   AsU AsA u v proper FDU ABd regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[AeP] at Doa
 refine ⟨Q,E,nonzero,degree,Doa,AAq,?_,?_,?_⟩
 .rw[size] at BfU
  unfold W at BfU
  omega
 .intro i
  have h:=order i
  by_cases hi:i∈R
  .have ki:=AsU ⟨i,hi⟩
   change f.k i=2 at ki
   simp only[m,Ya,if_pos hi,ki,ALw,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  .simpa only[m,Ya,if_neg hi,add_zero] using h
 .intro z hz P Az pd van agree load
  apply root z hz P Az pd van agree
  have term (i:I):(if i∈Az then 2*m i else 2*Ya i)=
     (if i∈Az then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m Ya
   split_ifs<;>omega
  simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,size]
  unfold W
  omega
structure EXR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Q:Nd (Polynomial K)) (E:Finset K):Prop where
 BO0:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4147
 AAq:∀ j a,((Q.coeff j).coeff a).natDegree<=12452345*q
 BfU:Vi Q wY<=
  AWV (f.WF-5242874) (ACq f.k 3) (f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)+407*(f.WF-(wY-1))
 order:∀ i,ALw (depth (f.k i)) (f.k i) 407<=
  YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
 roots:∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  ABm (ZG f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  ((55638-(ACq f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)-428600)/5):ℕ):ℤ))-(ACq f.k 3:ℤ)/3)<=VJ f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)->triEval Q z P=0
theorem Bx1 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (LN:f.WF<5872020)
  (height:UT q f.F<=42*q) (charge:uc1.charge f<289413)
  (low:ACq f.k 0+ACq f.k 1<=302740)
  (Ask:428600+0*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1):
  ∃ Q E,EXR f Q E:=by
 let H:=UT q f.F
 let T:=12435251*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=upB.Mvk f charge (by omega)
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have AKg:=Low35.u24 q H f.WF hq height lo hl LN f.k (uo3 f) Ask R size reg
 obtain ⟨Q,E,nonzero,degree,Doa,AAq,BfU,order,root⟩:=
  upB.M4G f R sub size depth 407 48 2519 T
   (AWV (f.WF-5242874) (ACq f.k 3) (f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)) (by decide) hT (by decide) AKg
 have AYG:T+407*H<=12452345*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 .omega
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(AAq j a).trans AYG
 .exact BfU
 .exact order
 .intro z hz P Az pd van agree many ACC O1
  exact root z hz P Az pd van agree (CxD f.WF lo hi f.k (uo3 f) Az many ACC O1)
end
section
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
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (low:ACq f.k 0+ACq f.k 1<=302740)
  (Ask:428600+0*ACq f.k 3<=
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)
  (O1:∀ z∈S,((55638-(ACq f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)-428600)/5):ℕ):ℤ))-(ACq f.k 3:ℤ)/3)<=VJ f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)):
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
  obtain ⟨Q,E,cert⟩:=Bx1 hq f lo hi hl hu height charge low Ask
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz) (O1 z hz)
  have defBound (z:K) (hz:z∈S):
    (Vi Q wY:ℤ) -
     (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(1128:ℤ)*((Az z).card-(A:ℤ))<=408750464:=
   AsM f.WF _ lo hi f.k (Az z) _ cert.BfU (many z hz) low (EWN f.k Kw (Az z) (ACC z hz) _ cert.order)
  have AOE:AaN Kc Kl q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 1128 4147 (12452345*q) 4543319447 408750464 (BL9 q)
    (u1f q hq) cert.nonzero cert.degree cert.AAq
    (EWB f.WF _ _ hi hv cert.BfU) van (fun z hz=>defBound z (back z hz))
  have good:=AOE.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>KG z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have ZJ:=cert.BO0
  omega
 .rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _

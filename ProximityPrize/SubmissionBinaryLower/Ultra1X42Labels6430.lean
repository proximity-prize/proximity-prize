import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.upB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1215 else if k=1 then 1041 else if k=2 then 867 else 1131
def sourceWeight (t v profile:ℕ):ℕ:=2611578599+813*v-174*t-174*min 16800 ((profile-428600)/5)
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v profile:ℕ) (ht:t<=629145):
  (sourceWeight t v profile:ℤ)=2611578599-174*((min 16800 ((profile-428600)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
 unfold sourceWeight
 omega
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (JrG w s n n 0,JrG w s n n 1,
    JrG w s n n 3,JrG w s n n 4):=by
 have aI: ∀ d∈Finset.range n,
   YQj w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have aM:d<n:=Finset.mem_range.mp hd
  have aJ:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt aM)
  have aK:JrH s n d=YQn s d:=by
   simp[JrH,YQn,aJ]
  have aL:uqr w s n d=YQy w s d:=by
   simp[uqr,usn,YQy,aJ,aK,YQn,
    Nat.mul_comm]
  simp[YQj,ukP,aK,aL]
 have h1:(moments w s n).1=JrG w s n n 0:=by
  unfold moments JrG
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[aI d hd];rfl)
 have h2:(moments w s n).2.1=JrG w s n n 1:=by
  unfold moments JrG
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[aI d hd];rfl)
 have h3:(moments w s n).2.2.1=JrG w s n n 3:=by
  unfold moments JrG
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[aI d hd];rfl)
 have h4:(moments w s n).2.2.2=JrG w s n n 4:=by
  unfold moments JrG
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[aI d hd];rfl)
 ext<;>assumption
private theorem uut:
  Jcl 1215 407=512414236/\JQS 1215 407=488503206990:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  Jcl 1041 407=366828523/\JQS 1041 407=307694245718:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  Jcl 867 407=245917750/\JQS 867 407=178258509526:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  Jcl 1131 407=439050778/\JQS 1131 407=394259901638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem al:
  Jcl 1215 406=511348680/\JQS 1215 406=487295817210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem am:
  Jcl 1040 406=365321155/\JQS 1040 406=306050325335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ao:
  Jcl 865 406=244191755/\JQS 865 406=176592933460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ap:
  Jcl 1128 406=435639975/\JQS 1128 406=390171948327:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ai:
  Jcl 915 407=276807886/\JQS 915 407=209326617590:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aj:
  Jcl 913 406=274937795/\JQS 913 406=207445865572:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def ab (q T H d k:ℕ):ℤ:=
 (Jcl d 407:ℤ)*((T:ℤ)+1)-q*JQS d 407 -
  ((Jcl (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*JQS (d-k) 406)
private def localCost (q T H k:ℕ):ℤ:=ab q T H (depth k) k
private def a9 (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem aB (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   a9 q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,a9,c]
 rfl
namespace Low35
private theorem aC:
  JrG 1048575 407 2519 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  JrG 1048575 407 2519 2518 =
   ![943261,1280133558,0,0x4c4d443fb5e7f,0x1f81437131663c70,0,0,0]:=by
 apply udB 1048575 407 2519 408 1055 0 407 0 408 0 0 (by decide) _ _ aC
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aD:
  JrG 1048575 407 2519 2519 =
   ![943668,1281158384,0,0x4c5ce778a7888,0x1f8ae06852f050f6,0,0,0]:=by
 rw[show (2519:ℕ)=2518+1 by decide,JrM,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 407 2519 =
   (943668,1281158384,0x4c5ce778a7888,0x1f8ae06852f050f6):=by
 rw[uj1,aD];rfl
private theorem aF:
  JrG 1048575 406 2514 407 =
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aq:
  JrG 1048575 406 2514 2513 =
   ![939117,1271935334,0,0x4bd02bf8bd95e,0x1f3da42cfb09a7bb,0,0,0]:=by
 apply udB 1048575 406 2514 407 1053 0 406 0 407 0 0 (by decide) _ _ aF
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aG:
  JrG 1048575 406 2514 2514 =
   ![939523,1272955612,0,0x4bdfbd6db06c1,0x1f47315acb46308e,0,0,0]:=by
 rw[show (2514:ℕ)=2513+1 by decide,JrM,aq]
 decide +kernel
private theorem ufa:
  moments 1048575 406 2514 =
   (939523,1272955612,0x4bdfbd6db06c1,0x1f47315acb46308e):=by
 rw[uj1,aG];rfl
private def a8 (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*943668-q*1281158384) -
  (((T:ℤ)+1)*0x4c5ce778a7888-q*0x1f8ae06852f050f6)
private def a7 (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*939523-q*1272955612) -
  (((T:ℤ)-H+1)*0x4bdfbd6db06c1-q*0x1f47315acb46308e)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=12447853*q
 a8 q T (W+142858944)-a7 q T H (W+142858944) WF -
  2*(a9 q T H n₀ n₁ v+1488114*
   (ab q T H 915 2-localCost q T H 2+54864*((T:ℤ)+407*H+1)))
private theorem av (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((2611578599-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:428600+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have band: 5*(2611578599-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))>=
   5*2611578599-174*((t:ℤ)+4*n₀+2*n₁-428600):=by omega
 generalize (2611578599-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))=W at band ⊢
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[margin,a8,a7,a9,localCost,ab,depth,
   ai.1,ai.2,aj.1,aj.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,al.1,al.2,
   am.1,am.2,ao.1,ao.2,
   ap.1,ap.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,band]
private theorem aH (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using av q hq false t n₀ n₁ v lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   av q hq true t n₀ n₁ v lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin a8 a7 a9 localCost ab
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h|h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have aI:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right aI hp.le
private theorem upv (W q T:ℕ) (hW:1048575*2518<=W) (r:q*2518<=T+1):
  (YQd 1048575 W 407 q T 2518 1:ℤ)=a8 q T W:=by
 have h:=ulF 1048575 W 407 q T 2518 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold a8
 linear_combination h
private theorem upn (W WF q T H:ℕ) (aI:WF<=W) (hT:H<=T)
  (hW:1048575*2513<=W-WF) (r:q*2513<=T-H+1):
  (YQd 1048575 (W-WF) 406 q (T-H) 2513 2:ℤ) =
   a7 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2513 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [aI,hT] at h
 unfold a7
 linear_combination h
private theorem aw (t v p:ℕ) (ht:t<=629145):
  2641956113<=sourceWeight t v p+142858944:=by
 unfold sourceWeight
 omega
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (gap:428600+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I) (size:R.card=1488114) (reg:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+142858944
  let T:=12447853*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
  (∑ i,Fintype.card (YMB (m i) 407 q T)) +
    1488114*(54864*(T+407*H+1)) +
    Fintype.card (JR4 wY (W-WF) 406 q (T-H) 2513) <
   Fintype.card (JR4 wY W 407 q T 2518) +
    ∑ i,Fintype.card (YMB (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+142858944
 let T:=12447853*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (YMB (m i) 407 q T)) +
   1488114*(54864*(T+407*H+1)) +
   Fintype.card (JR4 wY (W-WF) 406 q (T-H) 2513) <
  Fintype.card (JR4 wY W 407 q T 2518) +
   ∑ i,Fintype.card (YMB (m i-k i) 406 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2641956113<=W:=aw (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have aI:1048575*2518<=W:=by omega
 have aJ:1048575*2513<=W-WF:=by omega
 have aK:WF<=W:=by omega
 have aL:q*2518<=T+1:=by unfold T;rcases hq with rfl|rfl<;>decide
 have aM:q*2513<=T-H+1:=by unfold T;rcases hq with rfl|rfl<;>omega
 have hloc (i:I):
   ab q T H (m i) (k i) =
    (Fintype.card (YMB (m i) 407 q T):ℤ) -
     Fintype.card (YMB (m i-k i) 406 q (T-H)):=by
  have hd:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have aN:q*(407+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have hrc:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have a:=udb _ _ _ _ aN
  have b:=udb _ _ _ _ hrc
  unfold ab
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):ab q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then ab q T H 915 2-localCost q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,localCost]
 have grouped:(∑ i,ab q T H (m i) (k i)) =
   a9 q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1488114*(ab q T H 915 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,aB q T H k cap]
 have low:=(uki 1048575 W 407 q T 2518 (by decide) aI).1
 have high:=(uki 1048575 (W-WF) 406 q (T-H) 2513 (by decide) aJ).2
 have hp:=aH q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(YQd 1048575 (W-WF) 406 q (T-H) 2513 2:ℤ) +
   2*((∑ i,ab q T H (m i) (k i))+((1488114*(54864*(T+407*H+1)):ℕ):ℤ)) <
   (YQd 1048575 W 407 q T 2518 1:ℤ):=by
  rw[upv W q T aI aL,upn W WF q T H aK hT aJ aM,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (YMB (m i) 407 q T)) +
   1488114*(54864*(T+407*H+1)) +
   Fintype.card (JR4 1048575 (W-WF) 406 q (T-H) 2513) <
  Fintype.card (JR4 1048575 W 407 q T 2518) +
   ∑ i,Fintype.card (YMB (m i-k i) 406 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.upB
end
namespace ProximityPrize.SubmissionBinaryLower.upB
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem ak (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem aA (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have aI:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[aI,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:((54600-(orderCount k 3:ℤ)/40-((min 16800 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-428600)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476900:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,ak,aA k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at gap
 omega
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I)
  (many:1476900<=Az.card) (low:orderCount k 0+orderCount k 1<=330000):
  G_val WF k Az<=1712745:=by
 have term (i:I): (3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge
  split_ifs <;> omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,ak] at h
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq]
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (aI: ∀ i,resultantOrder (depth (k i)) (k i) 407<=ord i):
  2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):2256+233*charge (k i)+(if k i=3 then 876 else 0)<=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 407:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast aI i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  ak,aA k Az forced] at h
 rw[orderCount,mul_comm 2256 (Az.card:ℤ),mul_comm 876]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v<=93013)
  (hW:W<=sourceWeight (WF-5242874) v profile+407*(WF-(wY-1))):
  W<=4540869053:=by
 change W<=sourceWeight (WF-5242874) v profile+407*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))
  (many:1476900<=Az.card) (low:orderCount k 0+orderCount k 1<=330000)
  (hord:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1476900)<=
   408569984:=by
 have hg:=gap_le WF hi k Az many low
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+407*(WF-1048574) at hW
 omega
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,1561,2046584054,142,88,428237,16025608413,(if q=1 then 18070095315 else 28128443660),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 1128 4146 4540869053 408569984 q
   (12464947*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
section
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (G_val)
open ubx (linePow)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
theorem K9Z {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (charge:uc1.charge f<279039)
  (low:orderCount f.k 0+orderCount f.k 1<=330000):
  ∃ R:Finset I,R⊆udj.regular f/\R.card=1488114:=by
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k (uo3 f) (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at sumk
 change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at sumk
 change (uc1.exceptions f).card+3*orderCount f.k 3<279039 at charge
 have cover:(Finset.univ.filter fun i:I=>f.k i=2)⊆
    udj.regular f ∪ uc1.exceptions f:=by
  intro i hi
  have ki:=(Finset.mem_filter.mp hi).2
  by_cases h:ueK.exceptional f i
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have pair:orderCount f.k 2<=(udj.regular f).card+(uc1.exceptions f).card:=
  (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1488114<=(udj.regular f).card by omega)
theorem Ka0 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (R:Finset I) (sub:R⊆udj.regular f) (size:R.card=1488114)
  (d:ℕ->ℕ) (s b J T W₀:ℕ) (hs:1<=s) (hT:mixed q f.F<=T) (hJ:2*(d 2+b)<=J+s)
  (excess:
   let H:=mixed q f.F
   let W:=W₀+2*b*1488114
   let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    1488114*(feeRows (d 2+b) s b J*(T+s*H+1)) +
    Fintype.card (JR4 wY (W-f.WF) (s-1) q (T-H) (J-5)) <
   Fintype.card (JR4 wY W s q T J) +
    ∑ i,Fintype.card (YMB (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=1488114*mixed q f.F/\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*mixed q f.F)/\
   ubm Q wY<=W₀+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (d (f.k i)) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))/\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->Jsy (ubu f.F z) P=0→
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)→
    W₀<(∑ i∈Az,2*d (f.k i))->triEval Q z P=0:=by
 let H:=mixed q f.F
 let W:=W₀+2*b*1488114
 let mark:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+mark i
 let JB:=W/(wY-1)
 have kreg (r:R):f.k r.val=2:=(Finset.mem_filter.mp (sub r.property)).2.1
 have regF (r:R):evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (sub r.property)).2.2
 have regDepth (r:R):m r.val=d 2+b:=by simp only[m,mark,kreg,if_pos r.property]
 have aI:Fintype.card ↥R=1488114:=(Fintype.card_coe R).trans size
 have testSum:(∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) =
    1488114*(feeRows (d 2+b) s b J*(T+s*H+1)):=by
  simp only[regDepth,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,aI,
   ubo.card_tests (d 2+b) s b J (T+s*H) hJ (by omega),feeRows]
 have exRows:Fintype.card (yRD Empty s JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 wY (W-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
   Fintype.card (JR4 wY W s q T J) +
    (∑ i,Fintype.card (YMB (m i-f.k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw,testSum,add_zero,add_zero]
  exact excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) hs hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty->I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) s J
  (f.degree 0) f.quartic.le total
 have marks (i:I) (hi:mark i≠0):∃ r:R,r.val=i/\b=mark i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact ⟨⟨i,h⟩,rfl,by simp only[mark,if_pos h]⟩
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) hs
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (fun r:R=>r.val) (Empty.elim:Empty->I)
   R b f.k m mark (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (marks i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   kreg regF u v proper resultDegree primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[aI] at ecard
 refine ⟨Q,E,nonzero,degree,ecard,seed,?_,?_,?_⟩
 ·rw[size] at spatial
  unfold W at spatial
  omega
 ·intro i
  have h:=order i
  by_cases hi:i∈R
  ·have ki:=kreg ⟨i,hi⟩
   change f.k i=2 at ki
   simp only[m,mark,if_pos hi,ki,resultantOrder,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  ·simpa only[m,mark,if_neg hi,add_zero] using h
 ·intro z hz P Az pd van agree load
  apply root z hz P Az pd van agree
  have term (i:I):(if i∈Az then 2*m i else 2*mark i) =
     (if i∈Az then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m mark
   split_ifs<;>omega
  simp only[term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,size]
  unfold W
  omega
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:Jas (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63000000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4146
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=12464947*q
 spatial:ubm Q wY<=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 407<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY →
  Jsy (ubu f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1476900<=Az.card->(∀ i,f.k i=3->i∈Az) →
  ((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476900:ℕ):ℤ)->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<279039)
  (low:orderCount f.k 0+orderCount f.k 1<=330000)
  (profile:428600+0*orderCount f.k 3<=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=12447853*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=upB.K9Z f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.Ka0 f R sub size depth 407 48 2518 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) hT (by decide) excess
 have aI:T+407*H<=12464947*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans aI
 ·exact spatial
 ·exact order
 ·intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (uo3 f) Az many forced gap)
end
section
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<279039)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1<=330000)
  (profile:428600+0*orderCount f.k 3<=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476900:ℕ):ℤ)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):Jsy (ubu f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=93013:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<279039 at charge
   omega
  have cap:=uo3 f
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge low profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1128:ℤ)*((Az z).card-(A:ℤ))<=408569984:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (many z hz) low (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 1128 4146 (12464947*q) 4540869053 408569984 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _

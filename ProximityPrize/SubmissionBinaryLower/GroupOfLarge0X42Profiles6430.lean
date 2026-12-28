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
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 6825 else if k=1 then 5089 else if k=2 then 3353 else 1778
def sourceWeight (t v:ℕ):ℕ:=10454231535+322*v-1736*t
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
def kOZ (WF:ℕ) (k:I->ℕ):Prop:=
 WF<5560350/\1000*(WF-5242874)+1300*(2*orderCount k 0+orderCount k 1)<=317102000+1197*orderCount k 3
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (sourceWeight t v:ℤ)=10454231535-1736*(t:ℤ)+322*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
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
  Jcl 6825 1734=71408412095/\JQS 6825 1734=367999642864960:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  Jcl 5089 1734=38142620235/\JQS 5089 1734=0x8af466d85f28:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  Jcl 3353 1734=15331339799/\JQS 3353 1734=43970978627472:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  Jcl 1778 1734=3680735624/\JQS 1778 1734=6878404352247:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem am:
  Jcl 6825 1733=71372156684/\JQS 6825 1733=367786821741526:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ao:
  Jcl 5088 1733=38107897988/\JQS 5088 1733=0x8acad6bf177f:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ap:
  Jcl 3351 1733=15304164215/\JQS 3351 1733=43867061623912:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aq:
  Jcl 1775 1733=3665178059/\JQS 1775 1733=6840957074176:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ai:
  Jcl 3534 1734=17221521170/\JQS 3534 1734=51418279404975:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aj:
  Jcl 3532 1733=17192157658/\JQS 3532 1733=51301427568007:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def ab (q T H d k:ℕ):ℤ:=
 (Jcl d 1734:ℤ)*((T:ℤ)+1)-q*JQS d 1734 -
  ((Jcl (d-k) 1733:ℤ)*((T:ℤ)-H+1)-q*JQS (d-k) 1733)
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
  JrG 1048575 1734 9958 1735 =
   ![1505980,1740912880,0,0x67c42f359aa98,0x20f3e12df9d98bd2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  JrG 1048575 1734 9958 9957 =
   ![15767039,85103935320,0,89237845746938644,0x206527a4d85c071d7d,0,0,0]:=by
 apply udB 1048575 1734 9958 1735 4111 0 1734 0 1735 0 0 (by decide) _ _ aC
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aD:
  JrG 1048575 1734 9958 9958 =
   ![15768773,85121200758,0,89255949852086983,0x2067a810b3b6ef8a9c,0,0,0]:=by
 rw[show (9958:ℕ)=9957+1 by decide,JrM,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 1734 9958 =
   (15768773,85121200758,89255949852086983,0x2067a810b3b6ef8a9c):=by
 rw[uj1,aD];rfl
private theorem aF:
  JrG 1048575 1733 9953 1734 =
   ![1504245,1737904390,0,0x6796474fe8677,0x20e072221c82d44c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem av:
  JrG 1048575 1733 9953 9952 =
   ![15750148,84969594722,0,89096979576154454,0x2053e5399259b31305,0,0,0]:=by
 apply udB 1048575 1733 9953 1734 4109 0 1733 0 1734 0 0 (by decide) _ _ aF
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aG:
  JrG 1048575 1733 9953 9953 =
   ![15751881,84986841538,0,89115064154740876,0x205664a25c28e66645,0,0,0]:=by
 rw[show (9953:ℕ)=9952+1 by decide,JrM,av]
 decide +kernel
private theorem ufa:
  moments 1048575 1733 9953 =
   (15751881,84986841538,89115064154740876,0x205664a25c28e66645):=by
 rw[uj1,aG];rfl
private def a8 (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*15768773-q*85121200758) -
  (((T:ℤ)+1)*89255949852086983-q*0x2067a810b3b6ef8a9c)
private def a7 (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*15751881-q*84986841538) -
  (((T:ℤ)-H+1)*89115064154740876-q*0x205664a25c28e66645)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=36297843*q
 a8 q T (W+538697268)-a7 q T H (W+538697268) WF -
  2*(a9 q T H n₀ n₁ v+1488114*
   (ab q T H 3534 2-localCost q T H 2+869524*((T:ℤ)+1734*H+1)))
private theorem aw {t x y v:ℕ}
  (short:1000*t+1300*(2*x+y)<=317102000+1197*v)
  (room:316901+2*v<=t+4*x+2*y):t<=317475:=by
 have cross:350*t+103*v<=111116350:=by omega
 omega
private theorem aA (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t<=317475) (lower:0<=t) (short:1000*t+1300*(2*n₀+n₁)<=317102000+1197*v)
  (gap:316901+2*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (10454231535-1736*(t:ℤ)+322*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have aI:(t:ℤ)<=317475:=by exact_mod_cast tHigh
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:316901+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have sh:1000*(t:ℤ)+1300*(2*(n₀:ℤ)+(n₁:ℤ))<=317102000+1197*(v:ℤ):=by exact_mod_cast short
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[margin,a8,a7,a9,localCost,ab,depth,
   ai.1,ai.2,aj.1,aj.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,am.1,am.2,
   ao.1,ao.2,ap.1,ap.2,
   aq.1,aq.2] <;>
  linarith only[hl,aI,hg,hn₀,hn₁,hv,sh]
private theorem aH (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (tHigh:t<=317475) (lower:0<=t) (short:1000*t+1300*(2*n₀+n₁)<=317102000+1197*v)
  (gap:316901+2*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using aA q hq false t n₀ n₁ v tHigh lower short gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   aA q hq true t n₀ n₁ v tHigh lower short gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin a8 a7 a9 localCost ab
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by clear * - height;omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by clear * - hq;omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by clear * - height h₀ hp;omega) with h|h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have aI:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right aI hp.le
private theorem upv (W q T:ℕ) (hW:1048575*9957<=W) (r:q*9957<=T+1):
  (YQd 1048575 W 1734 q T 9957 1:ℤ)=a8 q T W:=by
 have h:=ulF 1048575 W 1734 q T 9957 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold a8
 linear_combination h
private theorem upn (W WF q T H:ℕ) (aI:WF<=W) (hT:H<=T)
  (hW:1048575*9952<=W-WF) (r:q*9952<=T-H+1):
  (YQd 1048575 (W-WF) 1733 q (T-H) 9952 2:ℤ) =
   a7 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1733 q (T-H) 9952 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [aI,hT] at h
 unfold a7
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (short:1000*(WF-5242874)+1300*(2*orderCount k 0+orderCount k 1)<=317102000+1197*orderCount k 3)
  (gap:316901+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I) (size:R.card=1488114) (reg:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)+538697268
  let T:=36297843*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 181 else 0)
  (∑ i,Fintype.card (YMB (m i) 1734 q T)) +
    1488114*(869524*(T+1734*H+1)) +
    Fintype.card (JR4 wY (W-WF) 1733 q (T-H) 9952) <
   Fintype.card (JR4 wY W 1734 q T 9957) +
    ∑ i,Fintype.card (YMB (m i-k i) 1733 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)+538697268
 let T:=36297843*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 181 else 0)
 change (∑ i,Fintype.card (YMB (m i) 1734 q T)) +
   1488114*(869524*(T+1734*H+1)) +
   Fintype.card (JR4 wY (W-WF) 1733 q (T-H) 9952) <
  Fintype.card (JR4 wY W 1734 q T 9957) +
   ∑ i,Fintype.card (YMB (m i-k i) 1733 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have tight:=aw short gap
 have aI:1048575*9957<=W:=by dsimp[W,sourceWeight];omega
 have aJ:1048575*9952<=W-WF:=by dsimp[W,sourceWeight];omega
 have aK:WF<=W:=by omega
 have aL:q*9957<=T+1:=by unfold T;rcases hq with rfl|rfl<;>decide
 have aM:q*9952<=T-H+1:=by unfold T;rcases hq with rfl|rfl<;>omega
 have hloc (i:I):
   ab q T H (m i) (k i) =
    (Fintype.card (YMB (m i) 1734 q T):ℤ) -
     Fintype.card (YMB (m i-k i) 1733 q (T-H)):=by
  have hd:m i<=7006:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have aN:q*(1734+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have hrc:q*(1733+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have a:=udb _ _ _ _ aN
  have b:=udb _ _ _ _ hrc
  unfold ab
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):ab q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then ab q T H 3534 2-localCost q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,localCost]
 have grouped:(∑ i,ab q T H (m i) (k i)) =
   a9 q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1488114*(ab q T H 3534 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,aB q T H k cap]
 have low:=(uki 1048575 W 1734 q T 9957 (by decide) aI).1
 have high:=(uki 1048575 (W-WF) 1733 q (T-H) 9952 (by decide) aJ).2
 have hp:=aH q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) tight (by omega) short gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(YQd 1048575 (W-WF) 1733 q (T-H) 9952 2:ℤ) +
   2*((∑ i,ab q T H (m i) (k i))+((1488114*(869524*(T+1734*H+1)):ℕ):ℤ)) <
   (YQd 1048575 W 1734 q T 9957 1:ℤ):=by
  rw[upv W q T aI aL,upn W WF q T H aK hT aJ aM,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (YMB (m i) 1734 q T)) +
   1488114*(869524*(T+1734*H+1)) +
   Fintype.card (JR4 1048575 (W-WF) 1733 q (T-H) 9952) <
  Fintype.card (JR4 1048575 W 1734 q T 9957) +
   ∑ i,Fintype.card (YMB (m i-k i) 1733 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.ul9
end
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
private theorem al (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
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
theorem u2k (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:80501<=G_val WF k Az):
  316901+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have aI:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   ak,al k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,aI] at gap
 omega
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:80501<=G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   11914-1736*charge (k i)+(if k i=3 then 322 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   11914*(Az.card:ℤ)-1736*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,ak,al k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at gap
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (aI: ∀ i,resultantOrder (depth (k i)) (k i) 1734<=ord i):
  11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):11914+(-2:ℤ)*charge (k i)+(if k i=3 then 322 else 0)<=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1734:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast aI i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  ak,al k Az forced] at h
 rw[orderCount,mul_comm 11914 (Az.card:ℤ),mul_comm 322]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v<=93013)
  (hW:W<=sourceWeight (WF-5242874) v+1734*(WF-(wY-1))):
  W<=17757097921:=by
 change W<=sourceWeight (WF-5242874) v+1734*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=sourceWeight (WF-5242874) (orderCount k 3)+1734*(WF-(wY-1)))
  (bounded:80501<=G_val WF k Az)
  (hord:11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(5957:ℤ)*((Az.card:ℤ)-1476900)<=
   139588733:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1734*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.ul9
end
end UnitGroupOfLarge0X42Profiles6430

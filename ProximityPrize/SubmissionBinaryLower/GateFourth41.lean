import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq:∀j,g j=m):
  (∑j,Fintype.card (ubo.ATL (g j) s b J T))=
  n*(AEF m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.CRD m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
namespace uAn5
private theorem uow:
  PU 1048575 3143 25726 3144=
   ![4943940,10359202280,0,10862395351149860,25608097040335794950,0,0,0]:=
 AGC (by decide+kernel)
private theorem uox:
  PU 1048575 3143 25726 25726=
   ![75930457,1035014087562,0,1085289780148155351,18697573997128337166408,0,0,0]:=AGB uow (by decide+kernel)
private theorem uoy:
  AiE 1048575 3143 25726=
   (75930457,1035014087562,1085289780148155351,18697573997128337166408):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 3142 25721 3143=
   ![4940796,10349320688,0,10852033765759256,25575530577453126578,0,0,0]:=
 AGC (by decide+kernel)
private theorem uou:
  PU 1048575 3142 25721 25721=
   ![75892161,1034283950330,0,1084524176595760010,18680732573273885961635,0,0,0]:=AGB uot (by decide+kernel)
private theorem uov:
  AiE 1048575 3142 25721=
   (75892161,1034283950330,1084524176595760010,18680732573273885961635):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Qc 8738 3143=202043989213/\Sv 8738 3143=1402271235855660:=
 ubt.O3 (by decide+kernel)
private theorem uuW:
  Qc 8738 3142=201990153712/\Sv 8738 3142=1401821259073079:=
 ubt.O3 (by decide+kernel)
private theorem uuT:
  Qc 8737 3142=201940173035/\Sv 8737 3142=1401341432686216:=
 ubt.O3 (by decide+kernel)
private theorem uuS:
  Qc 9113 3143=221235351463/\Sv 9113 3143=1590119851569410:=
 ubt.O3 (by decide+kernel)
private theorem uuR:
  Qc 9111 3142=221071331268/\Sv 9111 3142=1588566437733318:=
 ubt.O3 (by decide+kernel)
private theorem uuQ:
  Qc 8736 3142=201890198643/\Sv 8736 3142=1400861716123443:=
 ubt.O3 (by decide+kernel)
private theorem uuV:
  Qc 11291 3143=350178007690/\Sv 11291 3143=3020730980927282:=
 ubt.O3 (by decide+kernel)
private theorem uuU:
  Qc 11288 3142=349882999687/\Sv 11288 3142=3017363003422979:=
 ubt.O3 (by decide+kernel)
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 17476*ACO+750*(regular f).card+0*235680+5106*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 8738
 else if f.k i=1 then 8738
 else if f.k i=2 then (if i∈regular f then 9113 else 8738)
 else 11291
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 375 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 3143:ℤ)*(T+1)-q*Sv m 3143 -
  ((Qc (m-k) 3142:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 3142)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8738 0+
 (LG:ℤ)*uc6 q T H 8738 1+
 (nX:ℤ)*uc6 q T H 8738 2+
 (ABk:ℤ)*uc6 q T H 9113 2+
 (Lc:ℤ)*uc6 q T H 11291 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=517479336*q
 ((W+1)*(((T:ℤ)+1)*75930457-q*1035014087562) -
  (((T:ℤ)+1)*1085289780148155351-q*18697573997128337166408)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*75892161-q*1034283950330) -
  (((T:ℤ)-H+1)*1084524176595760010-q*18680732573273885961635)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 9113 3143 375 25725:ℤ)*((T:ℤ)+3143*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12672123077486402843065+39271590873826927*t+103447706400635484*n₀+51720730859866912*LG-44966171903936300*Lc+259814716250*nX
  else
   -12671651652282493054615+39271587686356165*t+103448009349055188*n₀+51721038006663484*LG-44962016728867724*Lc+571159361750*nX
 else
  if upper=false then
   -25344246130488606883422+78543181671761693*t+206895412601360830*n₀+103441461619785040*LG-89932343720977110*Lc+519629432500*nX
  else
   -25343303280080787306522+78543175296820169*t+206896018498200238*n₀+103442075913378184*LG-89924033370839958*Lc+1142318723500*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (17476*ACO-1+750*(ABk:ℤ)+0*(235680-t)+5106*(Lc:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ LG Lc ABk nX=
  ug6 q upper t n₀ LG Lc nX:=by
 have part:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,AEF,ACO,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part]<;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ LG Lc ABk nX)
  (p1:0<ueB q W WF (42*q) n₀ LG Lc ABk nX):
  0<ueB q W WF H n₀ LG Lc ABk nX:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ LG Lc ABk nX=
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ LG Lc ABk nX+
   (H:ℤ)*ueB q W WF (42*q) n₀ LG Lc ABk nX:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ LG Lc ABk nX<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ LG Lc nX:ℤ):Prop:=
 0<ug6 q false t n₀ LG Lc nX/\
 0<ug6 q true t n₀ LG Lc nX
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ LG Lc nX:ℕ) (h3:Lc<=t) (hv:Lc<=96471) (A01:¬ulO q t n₀ LG Lc nX):
  1000*t+1317*(n₀+LG)<=322680000+1145*Lc:=by
 have result:1000*t+1317*(n₀+LG)<=322680000+1145*Lc:=by
  unfold ulO at A01
  push Not at A01
  by_cases h0:0<ug6 q false t n₀ LG Lc nX
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38297/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=517611342*q)/\
  Vi Q wY<=40828704653/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(8738:ℤ)*((Az z).card-(ACO:ℤ))<=291981557)
private theorem un8 (W q T:ℕ) (h:1048575*25725<=W) (r:q*25725<=T+1):
  (AUh 1048575 W 3143 q T 25725 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*75930457-q*1035014087562) -
    (((T:ℤ)+1)*1085289780148155351-q*18697573997128337166408):=by
 have ss:=ulF 1048575 W 3143 q T 25725 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*25720<=W-WF) (r:q*25720<=T-H+1):
  (AUh 1048575 (W-WF) 3142 q (T-H) 25720 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*75892161-q*1034283950330) -
    (((T:ℤ)-H+1)*1084524176595760010-q*18680732573273885961635):=by
 have cs:=ulF 1048575 (W-WF) 3142 q (T-H) 25720 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (marks:∀ i,b i≠0 ->∃ r,reg r=i/\br r=b i)
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero]
  exact AN3
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  AIv extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (jQ f i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f i) (f.k i)=
   (if i∈s0 then uc6 q T H 8738 0 else 0)+
   (if i∈s1 then uc6 q T H 8738 1 else 0)+
   (if i∈s2e then uc6 q T H 8738 2 else 0)+
   (if i∈s2r then uc6 q T H 9113 2 else 0)+
   (if i∈s3 then uc6 q T H 11291 3 else 0):=by
  intro i
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (Az:Finset I) (many:ACO<=Az.card) (ACC:three f ⊆ Az)
  (BJ1:0<=VJ f.WF f.k Az):
  ufJ f<∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (750:ℤ) else 0)+
    (if i∈three f then (5106:ℤ) else 0)+
    (if i∈Az then (17476:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
  .have n3:i ∉ three f:=fun h3=>hA (ACC h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have ACa:((∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
   750*((regular f).card:ℤ)+5106*((three f).card:ℤ)+17476*(Az.card:ℤ)+
   0*((Az.filter fun i=>f.k i=0).card:ℤ)+
   0*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=US i
   constructor
   .intro h;omega
   .intro h;exact ⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have EYR:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card+
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have hp:∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=US i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:VJ f.WF f.k Az=
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold VJ
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ)=
   17476*ACO-1+750*((regular f).card:ℤ)+
    0*(235680-((f.WF-5242874:ℕ):ℤ))+5106*((three f).card:ℤ):=by
  unfold ufJ ACO
  omega
 apply Int.ofNat_lt.mp
 rw[ACa,hW]
 rw[hG] at BJ1
 change (ACO:ℕ)<=Az.card at many
 have hA:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have EYU:((Az.filter fun i=>f.k i=0).card:ℤ)+
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ)+
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<-ha3];exact_mod_cast EYR
 have Ciw:(ACO:ℤ)=1476660:=rfl
 rw[Ciw]
 have EeJ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[EeJ]
 linarith only[BJ1,hA,EYU]
private theorem usE (wf nr Lc:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (hnr:2097152-246340-289412<=nr):
  let W:=17476*1476660+750*nr+0*235680+5106*Lc-0*(wf-5242874)-1
  1048575*25725<=W/\1048575*25720<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (EZt:Lc<=96471)
  (hwt:Wq+750*nr<=
   (17476*1476660+750*nr+0*235680+5106*Lc-0*(wf-5242874)-1)+
    3143*(wf-1048574)):
  Wq<=40828704653:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=246340+2*count f.k 3)
  (BdH:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+
   3*(three f).card<=289412)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,ACO<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀ z∈S,three f ⊆ Az z)
  (BJ1:∀ z∈S,0<=VJ f.WF f.k (Az z))
  (BbC:∀ z∈S,VJ f.WF f.k (Az z)<=92899):
  uj2 Kc Kl q S P Az \/
   (1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3):=by
 let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have BGV:(three f).card=count f.k 3:=rfl
 have AoV:count f.k 0+count f.k 1+count f.k 3+(regular f).card+AVE.card=2097152:=by
  have hp:∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0)+
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=US i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.AsL] at hs
  have BLY:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[BLY] at hs
  exact hs
 by_cases A4y:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card
 .left
  let H:=UT q f.F
  let T:=517479336*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    17476*ACO-1+750*((regular f).card:ℤ)+
    0*(235680-((f.WF-5242874:ℕ):ℤ))+5106*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,ACO]
   rw[BGV]
   omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_right Bool.false_ne_true,<-BHB,zero_mul,Bo8] at he
   exact he.symm ▸ A4y.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_left rfl,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.2
  have AGG:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have EXe:AVE.card+3*count f.k 3<=289412:=by rw[<-BGV];exact BdH
  have ByC:2097152-246340-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*25725<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*25720<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 3143 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 3142 q (T-H)):=by
   have hd:jQ f i<=11291:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(3143+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3142+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 3143 q T hr1
   have b:=udb (jQ f i-f.k i) 3142 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 3143 q T 25725 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 3142 q (T-H) 25720 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=9113:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 3143 375 25725 (T+3143*H)))=
     (regular f).card*(AEF 9113 3143 375 25725*(T+3143*H+1)):=by
   exact uvr 9113 3143 375 25725 (T+3143*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i,Fintype.card (sS (jQ f i) 3143 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 3143 375 25725 (T+3143*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 3142 q (T-H) 25720)<
    Fintype.card (AMF wY W 3143 q T 25725)+
     ∑ i,Fintype.card (sS (jQ f i-f.k i) 3142 q (T-H)):=by
   rw[f.fw,B4t]
   have ASi:(AUh wY (W-f.WF) 3142 q (T-H) 25720 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 9113 3143 375 25725:ℤ)*((T:ℤ)+3143*H+1))<
     (AUh wY W 3143 q T 25725 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 3142 q (T-H) 25720 2:ℤ)+_<
     (AUh 1048575 W 3143 q T 25725 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 9113 3143 375 25725*(T+3143*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 9113 3143 375 25725:ℤ)*((T:ℤ)+3143*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3143) (q:=q) (T:=T) (H:=H) (J:=25725)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>375) (regular f) 375
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) A5i
  have B5C:E.card<=2097152*(42*q):=by
   have Bdq:Fintype.card R<=2097152:=by
    rw[BO6];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
   exact ZJ.trans (Nat.mul_le_mul Bdq height)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=517611342*q:=by
   intro j a
   have:T+3143*H<=517611342*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=40828704653:=by
   have h1:Vi Q wY+750*(regular f).card<=
     W+3143*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(8738:ℤ)*((Az z).card-(ACO:ℤ))<=291981557:=by
   intro z hz
   have hsite (i:I):
     (17476:ℤ)+3143*ucU.charge (f.k i)+
      (if i∈three f then (5106:ℤ) else 0)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:=ord i
    have hk:=US i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold ALw jQ at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have A02:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=BbC z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:(Vi Q wY:ℤ)+750*((regular f).card:ℤ)<=
     (17476*ACO-1+750*((regular f).card:ℤ)+
      0*(235680-((f.WF-5242874:ℕ):ℤ))+5106*((three f).card:ℤ))+
     3143*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at A02 ⊢
   change _<=(291981557:ℤ)
   dsimp only[ACO] at BbD ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y

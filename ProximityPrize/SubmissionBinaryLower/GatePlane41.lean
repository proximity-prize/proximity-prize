import ProximityPrize.SubmissionBinaryLower.GateFourth41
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
private theorem uow:
  PU 1048575 4756 23892 4757=
   ![11316903,35882127112,0,37625083495401844,134218079098972228009,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2C:
  PU 1048575 4756 23892 23891=
   ![102327774,1339476342664,0,1404541171666739332,22624782756594821232751,0,0,0]:=AGB uow (by decide+kernel)
private theorem uox:
  PU 1048575 4756 23892 23892=
   ![102332530,1339589968260,0,1404660316614757642,22627629248547926676961,0,0,0]:=AG9 u2C (by decide+kernel)
private theorem uoy:
  AiE 1048575 4756 23892=
   (102332530,1339589968260,1404660316614757642,22627629248547926676961):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 4755 23887 4756=
   ![11312146,35859502820,0,37601360239730090,134105251294997365985,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2B:
  PU 1048575 4755 23887 23886=
   ![102284861,1338634272760,0,1403658198364676465,22605826946536141055135,0,0,0]:=AGB uot (by decide+kernel)
private theorem uou:
  PU 1048575 4755 23887 23887=
   ![102289616,1338747850690,0,1403777293331323580,22608671648909474044025,0,0,0]:=AG9 u2B (by decide+kernel)
private theorem uov:
  AiE 1048575 4755 23887=
   (102289616,1338747850690,1403777293331323580,22608671648909474044025):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Qc 11175 4756=485564366560/\Sv 11175 4756=4446696348799535:=
 ubt.O3 (by decide+kernel)
private theorem uuW:
  Qc 11175 4755=485481315670/\Sv 11175 4755=4445748016558415:=
 ubt.O3 (by decide+kernel)
private theorem u4Y:
  Qc 9715 4756=357002759130/\Sv 9715 4756=2928952404617535:=
 ubt.O3 (by decide+kernel)
private theorem uuT:
  Qc 9714 4755=356862173365/\Sv 9714 4755=2927425585502535:=
 ubt.O3 (by decide+kernel)
private theorem uuS:
  Qc 8561 4756=269734504337/\Sv 8561 4756=2011024471613011:=
 ubt.O3 (by decide+kernel)
private theorem uuR:
  Qc 8559 4755=269550390730/\Sv 8559 4755=2009194384849615:=
 ubt.O3 (by decide+kernel)
private theorem u4X:
  Qc 8255 4756=248719062500/\Sv 8255 4756=1805208267279535:=
 ubt.O3 (by decide+kernel)
private theorem uuQ:
  Qc 8253 4755=248544460291/\Sv 8253 4755=1803519321546523:=
 ubt.O3 (by decide+kernel)
private theorem uuV:
  Qc 9568 4756=345182165730/\Sv 9568 4756=2798954003951457:=
 ubt.O3 (by decide+kernel)
private theorem uuU:
  Qc 9565 4755=344885754515/\Sv 9565 4755=2795740779799835:=
 ubt.O3 (by decide+kernel)
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 16510*ACO+612*(regular f).card+1460*235680+5546*(three f).card -
  1460*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 11175
 else if f.k i=1 then 9715
 else if f.k i=2 then (if i∈regular f then 8561 else 8255)
 else 9568
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 306 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 4756:ℤ)*(T+1)-q*Sv m 4756 -
  ((Qc (m-k) 4755:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 4755)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 11175 0+
 (LG:ℤ)*uc6 q T H 9715 1+
 (nX:ℤ)*uc6 q T H 8255 2+
 (ABk:ℤ)*uc6 q T H 8561 2+
 (Lc:ℤ)*uc6 q T H 9568 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=493401848*q
 ((W+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
  (((T:ℤ)+1)*1404660316614757642-q*22627629248547926676961)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
  (((T:ℤ)-H+1)*1403777293331323580-q*22608671648909474044025)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -8918837157535926455000+19555959867641934*t+90341932012885950*n₀+33567461572665960*LG-2772811130287760*Lc+233093892072*nX
  else
   -8916604461527008062416+19549683172224942*t+90322610881639470*n₀+33558944449373100*LG-2756495709563108*Lc+814658497428*nX
 else
  if upper=false then
   -17837674297000273516770+39111919695648692*t+180683863842669262*n₀+67134923077299032*LG-5545622254958552*Lc+466187784144*nX
  else
   -17833208904982436731602+39099366304814708*t+180645221580176302*n₀+67117888830713312*LG-5512991413509248*Lc+1629316994856*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (16510*ACO-1+612*(ABk:ℤ)+1460*(235680-t)+5546*(Lc:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ LG Lc ABk nX=
  ug6 q upper t n₀ LG Lc nX:=by
 have part:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,AEF,ACO,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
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
  1000*t+5000*n₀+2000*LG<=531402000:=by
 have result:1000*t+5000*n₀+2000*LG<=531402000:=by
  unfold ulO at A01
  push Not at A01
  by_cases h0:0<ug6 q false t n₀ LG Lc nX
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=42915/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=493601600*q)/\
  Vi Q wY<=46619784461/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(10445:ℤ)*((Az z).card-(ACO:ℤ))<=306195104)
private theorem un8 (W q T:ℕ) (h:1048575*23891<=W) (r:q*23891<=T+1):
  (AUh 1048575 W 4756 q T 23891 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
    (((T:ℤ)+1)*1404660316614757642-q*22627629248547926676961):=by
 have ss:=ulF 1048575 W 4756 q T 23891 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23886<=W-WF) (r:q*23886<=T-H+1):
  (AUh 1048575 (W-WF) 4755 q (T-H) 23886 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
    (((T:ℤ)-H+1)*1403777293331323580-q*22608671648909474044025):=by
 have cs:=ulF 1048575 (W-WF) 4755 q (T-H) 23886 2 (by decide) (by decide) h r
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
   (if i∈s0 then uc6 q T H 11175 0 else 0)+
   (if i∈s1 then uc6 q T H 9715 1 else 0)+
   (if i∈s2e then uc6 q T H 8255 2 else 0)+
   (if i∈s2r then uc6 q T H 8561 2 else 0)+
   (if i∈s3 then uc6 q T H 9568 3 else 0):=by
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
    (if i∈regular f then (612:ℤ) else 0)+
    (if i∈three f then (2626:ℤ) else 0)+
    (if i∈Az then (16510:ℤ)+(if f.k i=0 then 5840 else 0)+(if f.k i=1 then 2920 else 0) else 0):=by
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
   612*((regular f).card:ℤ)+2626*((three f).card:ℤ)+16510*(Az.card:ℤ)+
   5840*((Az.filter fun i=>f.k i=0).card:ℤ)+
   2920*((Az.filter fun i=>f.k i=1).card:ℤ):=by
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
   16510*ACO-1+612*((regular f).card:ℤ)+
    1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ):=by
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
  (hnr:2097152-245000-289412<=nr):
  let W:=16510*1476660+612*nr+1460*235680+5546*Lc-1460*(wf-5242874)-1
  1048575*23891<=W/\1048575*23886<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (EZt:Lc<=96471)
  (hwt:Wq+612*nr<=
   (16510*1476660+612*nr+1460*235680+5546*Lc-1460*(wf-5242874)-1)+
    4756*(wf-1048574)):
  Wq<=46619784461:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=245000+2*count f.k 3)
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
   (1000*(f.WF-5242874)+5000*count f.k 0+2000*count f.k 1<=531402000):=by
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
  let T:=493401848*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    16510*ACO-1+612*((regular f).card:ℤ)+
    1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,ACO]
   rw[BGV]
   omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<-BHB,Bo8] at he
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
  have ByC:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*23891<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23886<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 4756 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 4755 q (T-H)):=by
   have hd:jQ f i<=11175:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(4756+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4755+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 4756 q T hr1
   have b:=udb (jQ f i-f.k i) 4755 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 4756 q T 23891 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 4755 q (T-H) 23886 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=8561:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 4756 306 23891 (T+4756*H)))=
     (regular f).card*(AEF 8561 4756 306 23891*(T+4756*H+1)):=by
   exact uvr 8561 4756 306 23891 (T+4756*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i,Fintype.card (sS (jQ f i) 4756 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 4756 306 23891 (T+4756*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 4755 q (T-H) 23886)<
    Fintype.card (AMF wY W 4756 q T 23891)+
     ∑ i,Fintype.card (sS (jQ f i-f.k i) 4755 q (T-H)):=by
   rw[f.fw,B4t]
   have ASi:(AUh wY (W-f.WF) 4755 q (T-H) 23886 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1))<
     (AUh wY W 4756 q T 23891 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 4755 q (T-H) 23886 2:ℤ)+_<
     (AUh 1048575 W 4756 q T 23891 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 8561 4756 306 23891*(T+4756*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4756) (q:=q) (T:=T) (H:=H) (J:=23891)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>306) (regular f) 306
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
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=493601600*q:=by
   intro j a
   have:T+4756*H<=493601600*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=46619784461:=by
   have h1:Vi Q wY+612*(regular f).card<=
     W+4756*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(10445:ℤ)*((Az z).card-(ACO:ℤ))<=306195104:=by
   intro z hz
   have hsite (i:I):
     (20890:ℤ)+3296*ucU.charge (f.k i)+
      (if i∈three f then (5546:ℤ) else 0)<=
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
   have BbD:(Vi Q wY:ℤ)+612*((regular f).card:ℤ)<=
     (16510*ACO-1+612*((regular f).card:ℤ)+
      1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ))+
     4756*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at A02 ⊢
   change _<=(306195104:ℤ)
   dsimp only[ACO] at BbD ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y

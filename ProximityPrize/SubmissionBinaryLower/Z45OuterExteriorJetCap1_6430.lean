import ProximityPrize.SubmissionBinaryLower.GatePlane41
set_option Elab.async false
set_option linter.all false
section UnitGroupOfStrongFourthGates6430
set_option autoImplicit false
section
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
namespace uAY8
private theorem uow:
  PU 1048575 1328 43336 1329=
   ![883785,782444320,0,820451161621840,817374469765758100,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2C:
  PU 1048575 1328 43336 43335=
   ![56688756,1246991164708,0,1307563723101914188,37786620355224312118420,0,0,0]:=AGB uow (by decide+kernel)
private theorem uox:
  PU 1048575 1328 43336 43336=
   ![56690084,1247048713588,0,1307624067417879060,37789235376156649846540,0,0,0]:=AG9 u2C (by decide+kernel)
private theorem uoy:
  AiE 1048575 1328 43336=
   (56690084,1247048713588,1307624067417879060,37789235376156649846540):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 1327 43331 1328=
   ![882456,780679408,0,818600519903896,814916817564328468,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2B:
  PU 1048575 1327 43331 43330=
   ![56640111,1245765489576,0,1306278510860544567,37745109524956553011828,0,0,0]:=AGB uot (by decide+kernel)
private theorem uou:
  PU 1048575 1327 43331 43331=
   ![56641438,1245822988486,0,1306338802779218016,37747721973792673556998,0,0,0]:=AG9 u2B (by decide+kernel)
private theorem uov:
  AiE 1048575 1327 43331=
   (56641438,1245822988486,1306338802779218016,37747721973792673556998):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Qc 14816 1328=278959712360/\Sv 14816 1328=2880611472573892:=
 ubt.O3 (by decide+kernel)
private theorem uuW:
  Qc 14816 1327=278758978208/\Sv 14816 1327=2878442851922548:=
 ubt.O3 (by decide+kernel)
private theorem u4Y:
  Qc 14814 1328=278882747705/\Sv 14814 1328=2879445131637330:=
 ubt.O3 (by decide+kernel)
private theorem uuT:
  Qc 14813 1327=278643620117/\Sv 14813 1327=2876694775423204:=
 ubt.O3 (by decide+kernel)
private theorem uuS:
  Qc 15355 1328=300089076154/\Sv 15355 1328=3206558159229636:=
 ubt.O3 (by decide+kernel)
private theorem uuR:
  Qc 15353 1327=299793024947/\Sv 15353 1327=3202892379423724:=
 ubt.O3 (by decide+kernel)
private theorem u4X:
  Qc 14812 1328=278805793678/\Sv 14812 1328=2878279105587152:=
 ubt.O3 (by decide+kernel)
private theorem uuQ:
  Qc 14810 1327=278528285921/\Sv 14810 1327=2874947406837130:=
 ubt.O3 (by decide+kernel)
private theorem uuV:
  Qc 21004 1328=567974846950/\Sv 21004 1328=8206994754923840:=
 ubt.O3 (by decide+kernel)
private theorem uuU:
  Qc 21001 1327=567396024603/\Sv 21001 1327=8197303404892428:=
 ubt.O3 (by decide+kernel)
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 29624*ACO+1086*(regular f).card+2*235680+12388*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 14816
 else if f.k i=1 then 14814
 else if f.k i=2 then (if i∈regular f then 15355 else 14812)
 else 21004
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 543 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 1328:ℤ)*(T+1)-q*Sv m 1328 -
  ((Qc (m-k) 1327:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 1327)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 14816 0+
 (LG:ℤ)*uc6 q T H 14814 1+
 (nX:ℤ)*uc6 q T H 14812 2+
 (ABk:ℤ)*uc6 q T H 15355 2+
 (Lc:ℤ)*uc6 q T H 21004 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=1223630445*q
 ((W+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
  (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
  (((T:ℤ)-H+1)*1306338802779218016-q*37747721973792673556998)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 15355 1328 543 43335:ℤ)*((T:ℤ)+1328*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -29655967814939388131940+69187895217130834*t+187883377873507296*n₀+93925786912327948*LG -4900236941076*Lc+662975348992*nX
  else
   -29656014803447985946416+69187888080309646*t+187883439266544372*n₀+93925857995444668*LG+385957824468*Lc+743746538176*nX
 else
  if upper=false then
   -59311935605647674449282+138375790377717522*t+375766755593467382*n₀+187851573747895558*LG -9800473879620*Lc+1325950697984*nX
  else
   -59312029582664870078234+138375776104075146*t+375766878379541534*n₀+187851715914128998*LG+771915651468*Lc+1487493076352*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (29624*ACO-1+1086*(ABk:ℤ)+2*(235680-t)+12388*(Lc:ℤ))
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
  1000*t+1334*(n₀+LG)<=428676000:=by
 have result:1000*t+1334*(n₀+LG)<=428676000:=by
  unfold ulO at A01
  push Not at A01
  by_cases h0:0<ug6 q false t n₀ LG Lc nX
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=48647/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1223686221*q)/\
  Vi Q wY<=51107226323/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(14815:ℤ)*((Az z).card-(ACO:ℤ))<=123184074)
private theorem un8 (W q T:ℕ) (h:1048575*43335<=W) (r:q*43335<=T+1):
  (AUh 1048575 W 1328 q T 43335 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
    (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540):=by
 have ss:=ulF 1048575 W 1328 q T 43335 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*43330<=W-WF) (r:q*43330<=T-H+1):
  (AUh 1048575 (W-WF) 1327 q (T-H) 43330 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
    (((T:ℤ)-H+1)*1306338802779218016-q*37747721973792673556998):=by
 have cs:=ulF 1048575 (W-WF) 1327 q (T-H) 43330 2 (by decide) (by decide) h r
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
   (if i∈s0 then uc6 q T H 14816 0 else 0)+
   (if i∈s1 then uc6 q T H 14814 1 else 0)+
   (if i∈s2e then uc6 q T H 14812 2 else 0)+
   (if i∈s2r then uc6 q T H 15355 2 else 0)+
   (if i∈s3 then uc6 q T H 21004 3 else 0):=by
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
  (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5693150)
  (Az:Finset I) (many:ACO<=Az.card) (ACC:three f ⊆ Az)
  (BJ1:0<=VJ f.WF f.k Az):
  ufJ f<∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (1086:ℤ) else 0)+
    (if i∈three f then (12384:ℤ) else 0)+
    (if i∈Az then (29624:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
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
   1086*((regular f).card:ℤ)+12384*((three f).card:ℤ)+29624*(Az.card:ℤ)+
   8*((Az.filter fun i=>f.k i=0).card:ℤ)+
   4*((Az.filter fun i=>f.k i=1).card:ℤ):=by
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
   29624*ACO-1+1086*((regular f).card:ℤ)+
    2*(235680-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ):=by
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
private theorem usE (wf nr Lc:ℕ) (CjP:5242874<=wf) (CjO:wf<=5693150)
  (hnr:2097152-243800-289412<=nr):
  let W:=29624*1476660+1086*nr+2*235680+12388*Lc-2*(wf-5242874)-1
  1048575*43335<=W/\1048575*43330<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5693150)
  (EZt:Lc<=96471)
  (hwt:Wq+1086*nr<=
   (29624*1476660+1086*nr+2*235680+12388*Lc-2*(wf-5242874)-1)+
    1328*(wf-1048574)):
  Wq<=51107226323:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5693150)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=243800+2*count f.k 3)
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
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=428676000):=by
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
  let T:=1223630445*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    29624*ACO-1+1086*((regular f).card:ℤ)+
    2*(235680-((f.WF-5242874:ℕ):ℤ))+12388*(count f.k 3:ℤ):=by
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
  have ByC:2097152-243800-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*43335<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*43330<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 1328 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 1327 q (T-H)):=by
   have hd:jQ f i<=21004:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(1328+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1327+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 1328 q T hr1
   have b:=udb (jQ f i-f.k i) 1327 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 1328 q T 43335 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 1327 q (T-H) 43330 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=15355:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 1328 543 43335 (T+1328*H)))=
     (regular f).card*(AEF 15355 1328 543 43335*(T+1328*H+1)):=by
   exact uvr 15355 1328 543 43335 (T+1328*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i,Fintype.card (sS (jQ f i) 1328 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 1328 543 43335 (T+1328*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 1327 q (T-H) 43330)<
    Fintype.card (AMF wY W 1328 q T 43335)+
     ∑ i,Fintype.card (sS (jQ f i-f.k i) 1327 q (T-H)):=by
   rw[f.fw,B4t]
   have ASi:(AUh wY (W-f.WF) 1327 q (T-H) 43330 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 15355 1328 543 43335:ℤ)*((T:ℤ)+1328*H+1))<
     (AUh wY W 1328 q T 43335 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 1327 q (T-H) 43330 2:ℤ)+_<
     (AUh 1048575 W 1328 q T 43335 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 15355 1328 543 43335*(T+1328*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 15355 1328 543 43335:ℤ)*((T:ℤ)+1328*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1328) (q:=q) (T:=T) (H:=H) (J:=43335)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>543) (regular f) 543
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
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=1223686221*q:=by
   intro j a
   have:T+1328*H<=1223686221*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=51107226323:=by
   have h1:Vi Q wY+1086*(regular f).card<=
     W+1328*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(14815:ℤ)*((Az z).card-(ACO:ℤ))<=123184074:=by
   intro z hz
   have hsite (i:I):
     (29630:ℤ)+1326*ucU.charge (f.k i)+
      (if i∈three f then (12388:ℤ) else 0)<=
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
   have BbD:(Vi Q wY:ℤ)+1086*((regular f).card:ℤ)<=
     (29624*ACO-1+1086*((regular f).card:ℤ)+
      2*(235680-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ))+
     1328*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at A02 ⊢
   change _<=(123184074:ℤ)
   dsimp only[ACO] at BbD ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y
end uAY8
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
end
end UnitGroupOfStrongFourthGates6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQcMid
def Geo (t n₀ LG v E B:ℤ):Prop:=
 let h:=8*t+12*n₀+7*LG-2097176
 12*t+20*n₀+21*(LG+h)<8388608+160*v/\
 (424000<LG+h \/41943040+1320*v<=160*n₀+350*LG+110*h \/
  3*LG+2*E+16*v+2*B<=1536+h \/93*LG+32*(2*E+16*v+4*B)<=35*h)
end ProximityPrize.SubmissionBinaryLower.uAQcMid
namespace ProximityPrize.SubmissionBinaryLower.Z45Core
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted u9Q
open uAQcMid (Geo)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem uxM (n:ℕ) (a b c:ℤ):
    6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
      6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ) -1)*b+
      (n:ℤ)*((n:ℤ) -1)*(2*(n:ℤ) -1)*c:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih];push_cast;ring
private theorem u81 (s J T H depth d:ℕ):
    usa s J T H depth d=
      (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1)+
      (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
  unfold usa;rw [Finset.sum_mul,Finset.sum_mul, <-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
private theorem G2S (hs J s:ℕ):
    (∑ i:Fin hs,(J+3*s+2*i.val+1))=hs*(J+3*s+hs):=by
  have total (a:ℕ):(∑ i:Fin hs,(a+2*i.val+1))=hs*(a+1)+2*(hs*(hs -1)/2):=by
    have eq (i:Fin hs):a+2*i.val+1=(a+1)+2*i.val:=by omega
    simp only [eq,Finset.sum_add_distrib, <-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    rw [Finset.sum_fin_eq_sum_range]
    have Gbn:(∑ i∈Finset.range hs,if h:i<hs then (⟨i,h⟩:Fin hs).val else 0)=
        ∑ i∈Finset.range hs,i:=by
      apply Finset.sum_congr rfl;intro i hi;simp [Finset.mem_range.mp hi]
    rw [Gbn,Finset.sum_range_id];ring
  rw [total]
  have h2:2*(hs*(hs -1)/2)=hs*(hs -1):=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self hs).two_dvd
  rw [h2]
  cases hs with
  | zero=>simp
  | succ k=>simp only [Nat.add_sub_cancel];ring
def Fnh (s0 depth d:ℕ):ℤ:=
  (depth:ℤ)*(d:ℤ)*((s0:ℤ)+depth)
def Fni (s0 J0 depth d:ℕ):ℤ:=
  let n:ℤ:=depth;let dd:ℤ:=d;let sp1:ℤ:=(s0:ℤ)+1;let K2:ℤ:=(J0:ℤ)+s0+1
  (6*n*(sp1*K2)+3*n*(n -1)*(sp1*(dd+5)+2*K2)+
   n*(n -1)*(2*n -1)*(2*(dd+5)))/6
private theorem Lo (s0 depth d:ℕ):
    (∑ i∈Finset.range depth,((((s0:ℕ):ℤ)+2*i+1)*((d:ℕ):ℤ)))=Fnh s0 depth d:=by
  have h:=uxM depth (((s0:ℤ)+1)*(d:ℤ)) (2*(d:ℤ)) 0
  have eq:(∑ i∈Finset.range depth,((((s0:ℕ):ℤ)+2*i+1)*((d:ℕ):ℤ)))=
      ∑ i∈Finset.range depth,(((s0:ℤ)+1)*(d:ℤ)+2*(d:ℤ)*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [eq];unfold Fnh;linarith only [h]
private theorem Lq (s0 J0 depth d:ℕ):
    (∑ i∈Finset.range depth,((((s0:ℕ):ℤ)+2*i+1)*(((d:ℕ):ℤ)*i+((J0+s0:ℕ):ℤ)+5*i+1)))=Fni s0 J0 depth d:=by
  let sp1:ℤ:=(s0:ℤ)+1;let K2:ℤ:=(J0:ℤ)+s0+1
  have h:=uxM depth (sp1*K2) (sp1*((d:ℤ)+5)+2*K2) (2*((d:ℤ)+5))
  have eq:(∑ i∈Finset.range depth,((((s0:ℕ):ℤ)+2*i+1)*(((d:ℕ):ℤ)*i+((J0+s0:ℕ):ℤ)+5*i+1)))=
      ∑ i∈Finset.range depth,(sp1*K2+(sp1*((d:ℤ)+5)+2*K2)*(i:ℤ)+(2*((d:ℤ)+5))*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;dsimp only [sp1,K2];push_cast;ring
  rw [eq];unfold Fni;dsimp only [sp1,K2] at h ⊢
  exact (Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ) ≠ 0) (by rw [mul_comm,h];ring)).symm
structure SG where
  s0:ℕ
  J0:ℕ
  D2v:ℕ
  FWC:ℕ
  m0:ℕ
  b0:ℕ
  A2S:ℕ
  u0:ℕ
  v0:ℕ
  pWt:ℕ
  BSu:ℕ
  CHI:ℕ
  IFR:ℤ
  FWG:ℤ
  umw:Fin 8 ->ℕ
  umg:Fin 8 ->ℕ
  umj:ℕ
  rk0:ℕ
  lm0:ℕ
  rk1:ℕ
  lm1:ℕ
  rk2:ℕ
  lm2:ℕ
  rk3:ℕ
  lm3:ℕ
  rk4:ℕ
  lm4:ℕ
  rk5:ℕ
  lm5:ℕ
  rk6:ℕ
  lm6:ℕ
  rk7:ℕ
  lm7:ℕ
  rk8:ℕ
  lm8:ℕ
  rk9:ℕ
  lm9:ℕ
def SG.base (c:SG):ℕ:=c.m0 -c.b0
def SG.AHA (c:SG):Yf:=⟨c.m0,c.s0,c.b0,c.J0,0,c.A2S,0,c.u0,c.v0,0⟩
def SG.ukW (c:SG) (ci:Fin 6):ℤ × ℤ × ℤ:=
  ![((c.rk2:ℤ) -c.rk1,(c.rk1:ℤ),(c.lm1:ℤ) -c.lm2),
    ((c.rk2:ℤ) -c.rk0,(c.rk0:ℤ),(c.lm0:ℤ) -c.lm2),
    ((c.rk4:ℤ) -c.rk3,(c.rk3:ℤ),(c.lm3:ℤ) -c.lm4),
    ((c.rk9:ℤ) -c.rk8,(c.rk8:ℤ),(c.lm8:ℤ) -c.lm9),
    ((c.rk6:ℤ) -c.rk5,(c.rk5:ℤ),(c.lm5:ℤ) -c.lm6),
    ((c.rk9:ℤ) -c.rk7,(c.rk7:ℤ),(c.lm7:ℤ) -c.lm9)] ci
def SG.ukY (c:SG):Fin 6 ->ℤ:=![0,0,0,c.IFR,0,0]
def SG.BfP (c:SG):Fin 6 ->ℤ:=![0,0,0,c.FWG,0,0]
def SG.ukw (c:SG):Fin 6 ->ℤ:=![0,0,Fnh c.s0 c.u0 4,0,Fnh c.s0 c.v0 1,0]
def SG.ukx (c:SG):Fin 6 ->ℤ:=![0,0,Fni c.s0 c.J0 c.u0 4,0,Fni c.s0 c.J0 c.v0 1,0]
def SG.uie (c:SG) (q H:ℕ) (n:Fin 6 ->ℤ):ℤ:=
  let T:ℤ:=q*c.A2S
  ∑ ci,n ci*((c.ukW ci).1*(T+1)+(c.ukW ci).2.1*H+(c.ukW ci).2.2*q+
   c.ukY ci*(T+(c.s0:ℤ)*H+1) -c.BfP ci*q+
   c.ukw ci*(T+1)+c.ukx ci*H)
def SG.unW (c:SG) (n:Fin 6 ->ℤ):ℤ:=
  2*((c.AHA.base:ℤ)*ACO+(∑ ci,n ci*Bud c.AHA ci)+((c.AHA.b:ℤ)+c.AHA.Ov)*n 5) -1
def SG.ukX (c:SG) (q H h:ℕ) (a:Profile):ℤ:=
  let W:=c.unW a.AET
  let T:ℤ:=q*c.A2S
  BBm c.umw W T q h a.MW 1 -
   BBm c.umg (W -a.wf) (T -H) q h a.MW 2 -
   2*c.uie q H a.AET
def SG.ukQ (c:SG) (q H h:ℕ):ℤ:=
  let T:ℤ:=q*c.A2S
  (c.s0:ℤ)*(umU c.umw T q h -umU c.umg (T -H) q h) -
  2*(c.umj:ℤ)*(T+(c.s0:ℤ)*H+1)
def SG.uf6 (c:SG) (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
  c.ukX q H h a+c.ukQ q H h*r
def SG.uxV (c:SG) (a:Profile) (r:ℤ):Prop:=
  let W:=c.unW a.AET+(c.s0:ℤ)*r
  1048575*((c.J0:ℤ)+c.s0)+a.MW*c.s0<=W/\
  1048575*((c.J0:ℤ)+c.s0 -5)+a.MW*((c.s0:ℤ) -1)<=W -a.wf/\
  ∀ q:ℕ,q=1 \/q=2 ->∀ ci:Fin 3,0<c.uf6 q (uiF q ci) (uiG q ci) a r
def SG.unWCoeffs (c:SG):ℤ × ℤ × ℤ × ℤ:=
  let w0:ℤ:=2*((c.base:ℤ)*1476660+2097152*(c.b0:ℤ)) -1
  (w0, -(2*(c.b0:ℤ)),2*(c.v0:ℤ) -2*c.b0,2*(c.u0:ℤ))
theorem LYy (c:SG) (a:Profile):
    let v:=c.unWCoeffs
    c.unW a.AET=v.1+v.2.1*(a.n0+a.n1)+v.2.2.1*a.e2+v.2.2.2*a.e1:=by
  unfold SG.unW SG.unWCoeffs SG.base Profile.AET SG.AHA Yf.base Bud ACO
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
def SG.checkUnW (c:SG) (w0 wR wE wF:ℤ):Bool:=
  let v:=c.unWCoeffs
  v.1==w0 && v.2.1==wR && v.2.2.1==wE && v.2.2.2==wF
theorem Iaz {c:SG} {w0 wR wE wF:ℤ}
    (AM9:c.checkUnW w0 wR wE wF=true) (a:Profile):
    c.unW a.AET=w0+wR*(a.n0+a.n1)+wE*a.e2+wF*a.e1:=by
  unfold SG.checkUnW at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=AM9
  have heq:=LYy c a;dsimp only at heq
  rw [h1,h2,h3,h4] at heq;exact heq
def SG.uf6Coeffs (c:SG) (q H h:ℕ):ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ:=
  let T:ℤ:=q*c.A2S
  let sA:ℤ:=umU c.umw T q h
  let cA:ℤ:=umU c.umg (T -H) q h
  let sB:ℤ:= -((T+1)*c.umw 3)+q*c.umw 4+h*c.umw 5
  let cB:ℤ:= -((T -H+1)*c.umg 3)+q*c.umg 4+h*c.umg 5
  let EOX:ℤ:= -((T+1)*c.umw 2 -q*c.umw 6 -h*c.umw 7)
  let ELw:ℤ:= -((T -H+1)*c.umg 2 -q*c.umg 6 -h*c.umg 7)
  let dA:ℤ:=sA -cA
  let uw:=c.unWCoeffs
  let Ag7 (ci:Fin 6):ℤ:=
    (c.ukW ci).1*(T+1)+(c.ukW ci).2.1*H+(c.ukW ci).2.2*q+
    c.ukY ci*(T+(c.s0:ℤ)*H+1) -c.BfP ci*q+
    c.ukw ci*(T+1)+c.ukx ci*H
  let d0:=Ag7 0;let d1:=Ag7 1;let d2:=Ag7 2
  let d3:=Ag7 3;let d4:=Ag7 4;let d5:=Ag7 5
  let kC:=sA+sB -cA*(2 -5242874) -cB+dA*uw.1 -2*(2097152*d3)
  let kT:=cA
  let kN0:=dA*uw.2.1 -2*(d0 -d3)
  let kN1:=dA*uw.2.1 -2*(d1 -d3)
  let kN3:= -2*(d5 -d3)
  let kE:=dA*uw.2.2.1 -2*(d4 -d3)
  let kZ:=EOX -ELw
  let kR:=c.ukQ q H h
  let kF:=dA*uw.2.2.2 -2*(d2 -d1)
  (kC,kT,kN0,kN1,kN3,kE,kZ,kR,kF)
private theorem MM
    (sA sB EOX cA cB ELw w0 wR wE wF d0 d1 d2 d3 d4 d5 ukQ
     wf n0 n1 n3 e2 e1 MW r:ℤ):
    let W:=w0+wR*(n0+n1)+wE*e2+wF*e1
    ((W+1)*sA+sB+MW*EOX) -((W -wf+2)*cA+cB+MW*ELw) -
     2*(n0*d0+(n1 -e1)*d1+e1*d2+(2097152 -n0 -n1 -n3 -e2)*d3+e2*d4+n3*d5)+ukQ*r=
    (sA+sB -cA*(2 -5242874) -cB+(sA -cA)*w0 -2*(2097152*d3))+
     cA*(wf -5242874)+((sA -cA)*wR -2*(d0 -d3))*n0+
     ((sA -cA)*wR -2*(d1 -d3))*n1+(-2*(d5 -d3))*n3+
     ((sA -cA)*wE -2*(d4 -d3))*e2+(EOX -ELw)*MW+
     ukQ*r+((sA -cA)*wF -2*(d2 -d1))*e1:=by ring
private theorem Ln (m:Fin 8 ->ℕ) (W T q h MW a:ℤ):
    BBm m W T q h MW a=
      (W+a)*umU m T q h+(-((T+1)*m 3)+q*m 4+h*m 5)+
      MW*(-((T+1)*m 2 -q*m 6 -h*m 7)):=by
  unfold BBm umU;ring
theorem OSU (c:SG) (q H h:ℕ) (a:Profile) (r:ℤ):
    let v:=c.uf6Coeffs q H h
    let t:ℤ:=a.wf -5242874
    c.uf6 q H h a r=
      v.1+v.2.1*t+v.2.2.1*a.n0+v.2.2.2.1*a.n1+v.2.2.2.2.1*a.n3+
      v.2.2.2.2.2.1*a.e2+v.2.2.2.2.2.2.1*a.MW+v.2.2.2.2.2.2.2.1*r+v.2.2.2.2.2.2.2.2*a.e1:=by
  have hW:=LYy c a
  dsimp only [SG.uf6,SG.ukX,SG.uie,SG.uf6Coeffs]
  rw [hW,Ln,Ln,Fin.sum_univ_six]
  simp only [Profile.AET,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    show (0:Fin 6)=0 from rfl]
  exact MM
    (umU c.umw (q*c.A2S) q h)
    (-(((q:ℤ)*c.A2S+1)*c.umw 3)+q*c.umw 4+h*c.umw 5)
    (-(((q:ℤ)*c.A2S+1)*c.umw 2 -q*c.umw 6 -h*c.umw 7))
    (umU c.umg (q*c.A2S -H) q h)
    (-(((q:ℤ)*c.A2S -H+1)*c.umg 3)+q*c.umg 4+h*c.umg 5)
    (-(((q:ℤ)*c.A2S -H+1)*c.umg 2 -q*c.umg 6 -h*c.umg 7))
    c.unWCoeffs.1 c.unWCoeffs.2.1 c.unWCoeffs.2.2.1 c.unWCoeffs.2.2.2
    _ _ _ _ _ _ (c.ukQ q H h) a.wf a.n0 a.n1 a.n3 a.e2 a.e1 a.MW r
def SG.checkUF6 (c:SG) (q H h:ℕ) (kC kT k0 k1 k3 kE kZ kR kF:ℤ):Bool:=
  let v:=c.uf6Coeffs q H h
  v.1==kC && v.2.1==kT && v.2.2.1==k0 && v.2.2.2.1==k1 && v.2.2.2.2.1==k3 &&
  v.2.2.2.2.2.1==kE && v.2.2.2.2.2.2.1==kZ && v.2.2.2.2.2.2.2.1==kR && v.2.2.2.2.2.2.2.2==kF
theorem Cpq {c:SG} {q H h:ℕ} {kC kT k0 k1 k3 kE kZ kR kF:ℤ}
    (AM9:c.checkUF6 q H h kC kT k0 k1 k3 kE kZ kR kF=true) (a:Profile) (r:ℤ):
    c.uf6 q H h a r=
      kC+kT*(a.wf -5242874)+k0*a.n0+k1*a.n1+k3*a.n3+
      kE*a.e2+kZ*a.MW+kR*r+kF*a.e1:=by
  unfold SG.checkUF6 at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=AM9
  have heq:=OSU c q H h a r
  dsimp only at heq
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9] at heq
  exact heq
def SG.checksOk (c:SG):Bool:=
  decide (
    2<=c.s0/\ 2*c.D2v=c.s0/\ c.s0+4<=c.J0/\ c.J0+4*c.s0<=c.FWC/\
    c.umj=c.D2v*(c.J0+3*c.s0+c.D2v)/\
    c.b0<c.m0/\ 1<=c.base/\ c.m0+c.u0+c.v0<=5500/\
    2*c.m0<=c.J0+c.s0/\ c.b0<=c.m0/\
    c.IFR=((c.b0*(c.J0+c.s0 -2*c.m0+1)+c.b0*(c.b0 -1):ℕ):ℤ)/\ 0<=c.FWG/\
    42<=c.A2S/\ c.J0+4*c.s0<=c.A2S/\
    c.J0+43*c.s0<=c.A2S/\ c.s0+2*5500+42<=c.A2S/\
    c.A2S+c.s0*42<=c.CHI/\
    (2*((c.base:ℤ)*1476660) -1+(c.s0:ℤ)*4622976)*9+2*(c.u0:ℤ)*2154040+
      2*max ((9*(c.v0:ℤ) -c.u0)*289413) ((9*(c.b0:ℤ) -16*c.u0)*96471)<=9*(c.pWt:ℤ)/\
    0<=9*(c.v0:ℤ) -c.u0/\ 0<=9*(c.b0:ℤ) -16*c.u0/\
    ((c.s0:ℤ)*82994 -1:ℤ)*9+2*(c.u0:ℤ)*2154040+2*(9*(c.v0:ℤ) -c.u0)*289413<=9*(c.BSu:ℤ)
  )
structure Cert (c:SG) where
  O9a:PU 1048575 c.s0 c.J0 (c.J0+c.s0+1)=c.umw
  O9Z:PU 1048575 (c.s0 -1) (c.J0 -4) (c.J0+c.s0 -4)=c.umg
  EeI:ubo.usd c.m0 c.s0 c.b0 c.J0=(6*c.FWG).toNat
  RI:c.checksOk=true
  MD0:Qc (c.base -1) (c.s0 -1)=c.rk0/\ Sv (c.base -1) (c.s0 -1)=c.lm0
  MD1:Qc c.base (c.s0 -1)=c.rk1/\ Sv c.base (c.s0 -1)=c.lm1
  Hr9:Qc c.base c.s0=c.rk2/\ Sv c.base c.s0=c.lm2
  MD2:Qc (c.base+c.u0 -1) (c.s0 -1)=c.rk3/\ Sv (c.base+c.u0 -1) (c.s0 -1)=c.lm3
  MD3:Qc (c.base+c.u0) c.s0=c.rk4/\ Sv (c.base+c.u0) c.s0=c.lm4
  MD4:Qc (c.base+c.v0 -2) (c.s0 -1)=c.rk5/\ Sv (c.base+c.v0 -2) (c.s0 -1)=c.lm5
  MD5:Qc (c.base+c.v0) c.s0=c.rk6/\ Sv (c.base+c.v0) c.s0=c.lm6
  MD6:Qc (c.m0 -3) (c.s0 -1)=c.rk7/\ Sv (c.m0 -3) (c.s0 -1)=c.lm7
  MD7:Qc (c.m0 -2) (c.s0 -1)=c.rk8/\ Sv (c.m0 -2) (c.s0 -1)=c.lm8
  HsA:Qc c.m0 c.s0=c.rk9/\ Sv c.m0 c.s0=c.lm9
private theorem CHM:0<1476660:=by decide+kernel
private theorem B6k:1<wY:=by decide+kernel
private theorem Erx:(wY -1:ℕ)=1048574:=by decide+kernel
theorem G1y {c:SG} (cert:Cert c) (q H:ℕ) (n:Fin 6 ->ℕ):
    uxv c.AHA q H n=c.uie q H (fun ci=>n ci):=by
  have ok:=of_decide_eq_true cert.RI
  obtain ⟨hs2,_,_,_,_,hbm,_,_,h2m,FRj,hukY_eq,hreb_nn,_,hJs,_⟩:=ok
  have LP:c.m0 -c.b0+c.b0=c.m0:=Nat.sub_add_cancel hbm.le
  unfold uxv SG.uie
  apply Finset.sum_congr rfl;intro ci _
  have hp:C53 c.AHA q H ci=
      (c.ukW ci).1*(q*c.A2S+1)+(c.ukW ci).2.1*H+(c.ukW ci).2.2*q:=by
    fin_cases ci
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.sub_zero,add_zero,zero_add]
      change (Qc c.base c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv c.base c.s0) -
        ((Qc c.base (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv c.base (c.s0 -1)))=_
      rw [cert.Hr9.1,cert.Hr9.2,cert.MD1.1,cert.MD1.2];push_cast;ring
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,add_zero,zero_add]
      change (Qc c.base c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv c.base c.s0) -
        ((Qc (c.base -1) (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv (c.base -1) (c.s0 -1)))=_
      rw [cert.Hr9.1,cert.Hr9.2,cert.MD0.1,cert.MD0.2];push_cast;ring
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,add_zero,zero_add]
      change (Qc (c.base+c.u0) c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv (c.base+c.u0) c.s0) -
        ((Qc (c.base+c.u0 -1) (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv (c.base+c.u0 -1) (c.s0 -1)))=_
      rw [cert.MD3.1,cert.MD3.2,cert.MD2.1,cert.MD2.2];push_cast;ring
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,add_zero,zero_add]
      have hmb:c.m0 -c.b0+c.b0=c.m0:=LP
      change (Qc (c.m0 -c.b0+c.b0) c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv (c.m0 -c.b0+c.b0) c.s0) -
        ((Qc (c.m0 -c.b0+c.b0 -2) (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv (c.m0 -c.b0+c.b0 -2) (c.s0 -1)))=_
      rw [hmb,cert.HsA.1,cert.HsA.2,cert.MD7.1,cert.MD7.2];push_cast;ring
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,add_zero,zero_add]
      change (Qc (c.base+c.v0) c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv (c.base+c.v0) c.s0) -
        ((Qc (c.base+c.v0 -2) (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv (c.base+c.v0 -2) (c.s0 -1)))=_
      rw [cert.MD5.1,cert.MD5.2,cert.MD4.1,cert.MD4.2];push_cast;ring
    . simp only [C53,SG.ukW,SG.AHA,Yf.base,DmY,DDw,Bud,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,add_zero,zero_add]
      have hmb:c.m0 -c.b0+c.b0=c.m0:=LP
      change (Qc (c.m0 -c.b0+c.b0) c.s0:ℤ)*(↑(q*c.A2S)+1) -↑q*↑(Sv (c.m0 -c.b0+c.b0) c.s0) -
        ((Qc (c.m0 -c.b0+c.b0 -3) (c.s0 -1):ℤ)*(↑(q*c.A2S) -↑H+1) -↑q*↑(Sv (c.m0 -c.b0+c.b0 -3) (c.s0 -1)))=_
      rw [hmb,cert.HsA.1,cert.HsA.2,cert.MD6.1,cert.MD6.2];push_cast;ring
  have hr:CCh c.AHA q H ci=
      c.ukY ci*(q*c.A2S+(c.s0:ℤ)*H+1) -c.BfP ci*q:=by
    fin_cases ci
    . simp [CCh,SG.BfP,SG.ukY,ubo.ARz,ubo.Slice]
    . simp [CCh,SG.BfP,SG.ukY,ubo.ARz,ubo.Slice,SG.AHA,Yf.base,DDw,Bud]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
    . simp [CCh,SG.BfP,SG.ukY,ubo.ARz,ubo.Slice]
    . change (Fintype.card (ubo.ARz (c.m0 -c.b0+c.b0) c.s0 c.b0 c.J0 q
        (q*c.A2S+c.s0*H)):ℤ)=c.IFR*((q:ℤ)*c.A2S+(c.s0:ℤ)*H+1) -c.FWG*q
      rw [LP]
      have hc:q*(c.J0+4*c.s0)<=q*c.A2S+c.s0*H+1:=by
        have:=Nat.mul_le_mul_left q hJs;omega
      have ct:=ubo.uvV c.m0 c.s0 c.b0 c.J0 q (q*c.A2S+c.s0*H) h2m FRj hc
      rw [cert.EeI] at ct
      have Mp:((c.b0*(c.J0+c.s0 -2*c.m0+1)+c.b0*(c.b0 -1):ℕ):ℤ)=c.IFR:=hukY_eq.symm
      have MT:(((6*c.FWG).toNat:ℕ):ℤ)=6*c.FWG:=Int.toNat_of_nonneg (by omega)
      have Lw:(6*(Fintype.card (ubo.ARz c.m0 c.s0 c.b0 c.J0 q (q*c.A2S+c.s0*H)):ℤ))+
          (q:ℤ)*(((6*c.FWG).toNat:ℕ):ℤ)=
          6*(((c.b0*(c.J0+c.s0 -2*c.m0+1)+c.b0*(c.b0 -1):ℕ):ℤ)*((q:ℤ)*c.A2S+(c.s0:ℤ)*H+1)):=by
        have h0:=congrArg (Nat.cast (R:=ℤ)) ct
        push_cast [Nat.cast_mul,Nat.cast_add] at h0 ⊢
        exact h0
      rw [MT,Mp] at Lw
      linarith only [Lw]
    . simp [CCh,SG.BfP,SG.ukY,ubo.ARz,ubo.Slice]
    . simp [CCh,SG.BfP,SG.ukY,ubo.ARz,ubo.Slice]
  have ht:unv c.AHA q H ci=c.ukw ci*(q*c.A2S+1)+c.ukx ci*H:=by
    fin_cases ci
    . simp [unv,SG.ukw,SG.ukx]
    . simp [unv,SG.ukw,SG.ukx]
    . change usa c.s0 (c.J0+c.s0) (q*c.A2S) H c.u0 4=
        Fnh c.s0 c.u0 4*((q:ℤ)*c.A2S+1)+Fni c.s0 c.J0 c.u0 4*H
      rw [u81,Lo,Lq];push_cast;ring
    . simp [unv,SG.ukw,SG.ukx]
    . change usa c.s0 (c.J0+c.s0) (q*c.A2S) H c.v0 1=
        Fnh c.s0 c.v0 1*((q:ℤ)*c.A2S+1)+Fni c.s0 c.J0 c.v0 1*H
      rw [u81,Lo,Lq];push_cast;ring
    . simp [unv,SG.ukw,SG.ukx]
  rw [hp,hr,ht];ring
noncomputable def SG.ulZ (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
  2*(c.AHA.base*ACO+(∑ i,ATl c.AHA f i)+(c.AHA.b+c.AHA.Ov)*(three f).card) -1
def SG.u3c (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (rho:K[X]):Prop:=
  let S:=c.s0;let J:=c.J0;let T:=q*c.A2S;let H:=UT q f.F
  let W:=c.ulZ f+c.s0*rho.natDegree
  let R:=↥(AZg f);let E:=↥(DY6 f)
  (∑ i,Fintype.card (sS (ABd c.AHA f i) S q T))+
   (∑ i:R,Fintype.card (ubo.ARz (DZQ c.AHA f i.val) S (ATl c.AHA f i.val) J q (T+S*H)))+
   Fintype.card (ud2 E S (J+S) T H (fun e=>ATl c.AHA f e.val))+
   Fintype.card (uwS c.D2v J S (T+S*H) rho.natDegree)+
   Fintype.card (AJh wY (W -f.WF) (S -1) q (T -H) (J -4) d.natDegree (AND d))<
  Fintype.card (AJh wY W S q T J d.natDegree (AND d))+
   (∑ i,Fintype.card (sS (ABd c.AHA f i -f.k i) (S -1) q (T -H)))+
   Fintype.card (ud7 E S (J+S) T H (fun e=>ATl c.AHA f e.val) (fun e=>CLs f e.val))
def SG.u3b (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (rho:K[X]):Prop:=
  ∀ u:Ajn K wY (c.ulZ f+2*c.D2v*rho.natDegree) c.AHA.s q (q*c.AHA.AAq),
   (BAr (A3Q d) (source q (q*c.AHA.AAq) u)).natDegree<=c.AHA.J ->
   u0J f.F rho c.D2v c.AHA.J (q*c.AHA.AAq+c.AHA.s*UT q f.F) u=0 ->
   umZ (rho ^ (2*c.D2v))∣resultant f.F (source q (q*c.AHA.AAq) u) 1 c.AHA.s
private theorem G1k (c:SG) (q H h:ℕ) (hq:q=1 \/q=2) (hi:H<=42*q)
    (vK:h+5*q<=H) (a:Profile) (r:ℤ)
    (positive:∀ ci:Fin 3,0<c.uf6 q (uiF q ci) (uiG q ci) a r):
    0<c.uf6 q H h a r:=by
  have p₀:0<c.uf6 q (5*q) 0 a r:=positive 0
  have AlY:0<c.uf6 q (42*q) 0 a r:=positive 1
  have A9Z:0<c.uf6 q (42*q) (37*q) a r:=positive 2
  have GUT:37*(q:ℤ)*c.uie q H a.AET=
      (42*(q:ℤ) -H)*c.uie q (5*q) a.AET+
      ((H:ℤ) -5*q -h)*c.uie q (42*q) a.AET+
      h*c.uie q (42*q) a.AET:=by
    unfold SG.uie;push_cast
    simp only [Finset.mul_sum, <-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro ci _;ring
  have eq:37*(q:ℤ)*c.ukX q H h a=
      (42*(q:ℤ) -H)*c.ukX q (5*q) 0 a+
      ((H:ℤ) -5*q -h)*c.ukX q (42*q) 0 a+
      h*c.ukX q (42*q) (37*q) a:=by
    unfold SG.ukX;push_cast
    have lhs:=GAC c.umw q H h (c.unW a.AET) (q*c.A2S) a.MW 1 0
    have rhs:=GAC c.umg q H h (c.unW a.AET -a.wf) (q*c.A2S) a.MW 2 1
    simp only [zero_mul,sub_zero,one_mul] at lhs rhs
    linear_combination lhs -rhs -2*GUT
  have delta:37*(q:ℤ)*c.ukQ q H h=
      (42*(q:ℤ) -H)*c.ukQ q (5*q) 0+
      ((H:ℤ) -5*q -h)*c.ukQ q (42*q) 0+
      h*c.ukQ q (42*q) (37*q):=by
    unfold SG.ukQ umU;push_cast;ring
  have eq':37*(q:ℤ)*c.uf6 q H h a r=
      (42*(q:ℤ) -H)*c.uf6 q (5*q) 0 a r+
      ((H:ℤ) -5*q -h)*c.uf6 q (42*q) 0 a r+
      h*c.uf6 q (42*q) (37*q) a r:=by
    unfold SG.uf6;linear_combination eq+r*delta
  have qp:0<q:=by omega
  have AF7:0<=42*(q:ℤ) -H:=by omega
  have AeX:0<=(H:ℤ) -5*q -h:=by omega
  have Am4:0<=(h:ℤ):=by omega
  by_contra! KG
  have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
  rcases (show 0<42*(q:ℤ) -H \/0<(H:ℤ) -5*q -h \/0<(h:ℤ) by omega) with e | e | e
  . have:=mul_pos e p₀;have:=mul_nonneg AeX AlY.le;have:=mul_nonneg Am4 A9Z.le;omega
  . have:=mul_nonneg AF7 p₀.le;have:=mul_pos e AlY;have:=mul_nonneg Am4 A9Z.le;omega
  . have:=mul_nonneg AF7 p₀.le;have:=mul_nonneg AeX AlY.le;have:=mul_pos e A9Z;omega
private theorem HCh {c:SG} (cert:Cert c) {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (height:UT q f.F<=42*q)
    {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
    (Kw:∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho:K[X]) (pass:c.uxV (A88 native d.natDegree) rho.natDegree):
    c.u3c f d rho:=by
  have ok:=of_decide_eq_true cert.RI
  obtain ⟨hs2,_,hsJ,_,humj,hbm,hbpos,h5500,_,_,_,_,Ero,_,Fo6,FGk,_⟩:=ok
  let H:=UT q f.F;let h:=AND d
  let MW:=d.natDegree;let r:=rho.natDegree
  let W:=c.ulZ f+c.s0*r;let T:=q*c.A2S
  let a:=A88 native MW
  have Mc:(c.ulZ f:ℤ)=c.unW (fun ci=>CLp f ci):=
    M63 c.AHA (Nat.mul_pos hbpos CHM) (ATl c.AHA f) (BhR f) (CLp f) (three f)
      (fun i=>(F9R c.AHA f i (Kw i)).2.1) (HTw f (Bud c.AHA))
      (IA1 f Kw).2.2.2.2.2.symm
  have wEq:(W:ℤ)=c.unW a.AET+(c.s0:ℤ)*(r:ℤ):=by
    dsimp only [W];push_cast;rw [<-F9X native Kw MW,Mc]
  have aW:a.wf=(f.WF:ℤ):=by simp only [a,A88,native.weight]
  have aT:a.MW=(MW:ℤ):=rfl
  have GYi:f.WF<=W/\ 1048575*(c.J0+c.s0)+MW*c.s0<=W/\
      1048575*(c.J0 -4+(c.s0 -1))+MW*(c.s0 -1)<=W -f.WF:=by
    have sr:=pass.1;have cr:=pass.2.1
    rw [<-wEq,aT] at sr;rw [<-wEq,aW,aT] at cr
    have Md:(MW:ℤ)*(c.s0:ℤ)=((MW*c.s0:ℕ):ℤ):=by push_cast;rfl
    have Mo:(MW:ℤ)*((c.s0:ℤ) -1)=((MW*(c.s0 -1):ℕ):ℤ):=by
      rw [Nat.cast_mul,Nat.cast_sub (by omega:1<=c.s0)];push_cast;rfl
    rw [Md] at sr;rw [Mo] at cr
    clear * - sr cr hs2 hsJ; omega
  obtain ⟨wle,sr,cr⟩:=GYi
  have FHz:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
  have GS3:H<=T/\ q*(c.J0+c.s0)+h*c.s0<=T+1/\
      q*(c.J0 -4+(c.s0 -1))+h*(c.s0 -1)<=T -H+1:=by
    dsimp only [T,H,h] at*
    rcases hq with rfl | rfl
    . have hhs:AND d*c.s0<=42*c.s0:=Nat.mul_le_mul_right c.s0 (by omega)
      have LR:AND d*(c.s0 -1)<=42*(c.s0 -1):=Nat.mul_le_mul_right (c.s0 -1) (by omega)
      clear * - height FHz Ero Fo6 hs2 hsJ hhs LR; omega
    . have hhs:AND d*c.s0<=84*c.s0:=Nat.mul_le_mul_right c.s0 (by omega)
      have LR:AND d*(c.s0 -1)<=84*(c.s0 -1):=Nat.mul_le_mul_right (c.s0 -1) (by omega)
      clear * - height FHz Ero Fo6 hs2 hsJ hhs LR; omega
  obtain ⟨hT,ss,cs⟩:=GS3
  have pos:=G1k c q H h hq height FHz a r (pass.2.2 q hq)
  have src:=(ufl 1048575 W c.s0 q T c.J0 MW h (by omega) sr ss).1
  have cof:=(ufl 1048575 (W -f.WF) (c.s0 -1) q (T -H) (c.J0 -4) MW h (by omega) cr cs).2
  have GYk:AhM 1048575 W c.s0 q T c.J0 MW h 1=
      BBm c.umw W ((q:ℤ)*c.A2S) q h MW 1:=by
    have ht:((q*c.A2S:ℕ):ℤ)=(q:ℤ)*c.A2S:=by push_cast;rfl
    rw [<-ht]
    have h1:=ufm 1048575 W c.s0 q (q*c.A2S) c.J0 MW h 1 (by omega) (by omega)
    have h2:c.J0+c.s0+1=c.J0+c.s0+1:=rfl
    exact h1.trans (congrArg (fun m=>BBm m W (q*c.A2S:ℕ) q h MW 1) cert.O9a)
  have GYQ:AhM 1048575 (W -f.WF) (c.s0 -1) q (T -H) (c.J0 -4) MW h 2=
      BBm c.umg ((W:ℤ) -f.WF) ((q:ℤ)*c.A2S -H) q h MW 2:=by
    have ht:((q*c.A2S -H:ℕ):ℤ)=(q:ℤ)*c.A2S -H:=by
      rw [Nat.cast_sub hT,Nat.cast_mul]
    rw [<-Nat.cast_sub wle, <-ht]
    have CEo:c.J0 -4+(c.s0 -1)+1=c.J0+c.s0 -4:=by omega
    have h1:=ufm 1048575 (W -f.WF) (c.s0 -1) q (q*c.A2S -H) (c.J0 -4) MW h 2 (by omega) (by omega)
    rw [CEo] at h1
    exact h1.trans (congrArg (fun m=>BBm m (W -f.WF:ℕ) (q*c.A2S -H:ℕ) q h MW 2) cert.O9Z)
  rw [GYk] at src;rw [GYQ] at cof
  have CMj:∀ i:I,ABd c.AHA f i<=5500:=by
    intro i;have hi0:=Kw i;unfold uoj.ABd ATl;dsimp only [SG.AHA,Yf.base]
    clear * - hi0 h5500 hbm; interval_cases e0 : f.k i <;> split_ifs <;> omega
  have K5:c.AHA.s=c.s0:=rfl
  have M8:c.AHA.J=c.J0:=rfl
  have Lg:c.AHA.AAq=c.A2S:=rfl
  have Ag7:=Jpg c.AHA f Kw H hT (by rw [K5,M8];omega)
    (fun i => by have h1 := CMj i; rw [K5, Lg]; clear * - h1 hq FGk; rcases hq with rfl | rfl <;> omega)
    (fun i => by have h1 := CMj i; have h2 := Nat.sub_le (ABd c.AHA f i) (f.k i); rw [K5, Lg]; dsimp only [H]; clear * - h1 h2 hq FGk height; rcases hq with rfl | rfl <;> omega)
  have de:uxv c.AHA q H (CLp f)<=c.uie q H a.AET:=
    le_of_eq ((G1y cert q H (CLp f)).trans (congrArg (c.uie q H) (F9X native Kw MW)))
  have EZf:=le_trans Ag7 de
  simp only [K5,M8,Lg] at EZf
  let CxP:=Fintype.card (uwS c.D2v c.J0 c.s0 (T+c.s0*H) r)
  have Gbq:(CxP:ℤ)=(c.umj:ℤ)*((q:ℤ)*c.A2S+(c.s0:ℤ)*H+1)*r:=by
    dsimp only [CxP,T];rw [Jmw,G2S, <-humj];push_cast;rfl
  have Gci:BBm c.umw W ((q:ℤ)*c.A2S) q h MW 1 -
      BBm c.umg ((W:ℤ) -f.WF) ((q:ℤ)*c.A2S -H) q h MW 2 -
      2*c.uie q H a.AET -2*(CxP:ℤ)=c.uf6 q H h a r:=by
    unfold SG.uf6 SG.ukX SG.ukQ umU BBm;rw [wEq, <-aW, <-aT,Gbq];ring
  have Et3:0<BBm c.umw W ((q:ℤ)*c.A2S) q h MW 1 -
      BBm c.umg ((W:ℤ) -f.WF) ((q:ℤ)*c.A2S -H) q h MW 2 -
      2*c.uie q H a.AET -2*(CxP:ℤ):=Gci.symm ▸ pos
  dsimp only [SG.u3c]
  rw [uf2 wY (c.ulZ f+c.s0*rho.natDegree -f.WF) (c.s0 -1) q (q*c.A2S -UT q f.F) (c.J0 -4) d.natDegree (AND d) B6k,
      uf2 wY (c.ulZ f+c.s0*rho.natDegree) c.s0 q (q*c.A2S) c.J0 d.natDegree (AND d) B6k]
  dsimp only [T,H,h,MW,r,W,CxP] at src cof EZf Et3 ⊢
  dsimp only [wY]
  apply Int.ofNat_lt.mp;simp only [Nat.cast_add];linarith only [src,cof,EZf,Et3]
def SG.u3a (c:SG) (Kc Kl:I ->K) (q:ℕ) (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I):Prop:=
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q ≠ 0/\ Q.natDegree<=c.FWC/\
   E.card<=2097152*(42*q)+10000000000000000*q/\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=c.CHI*q)/\
   Vi Q wY<=c.pWt/\
   (∀ z∈S,z ∉ E ->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
   (∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(c.base:ℤ)*((Az z).card -(ACO:ℤ))<=c.BSu)
private theorem MN (s0 W base b0 u0 v0 pWt reg e1 e2 e3 wf:ℤ)
    (hs0:0<=s0) (hu0:0<=u0) (K4:0<=9*v0 -u0) (he3:0<=e3)
    (hwt:W+2*b0*reg<=2*(base*1476660+b0*reg+u0*e1+v0*e2+b0*e3) -1+s0*(wf -1048574))
    (hwf:wf -1048574<=4622976)
    (hev:e2+3*e3<=289413) (hv:e3<=96471) (hu:e2+9*e1+16*e3<=2154040)
    (FRr:(2*(base*1476660) -1+s0*4622976)*9+2*u0*2154040+
      2*max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471)<=9*pWt):
    W<=pWt:=by
  have h1:0<=u0*(2154040 -e2 -9*e1 -16*e3):=mul_nonneg hu0 (by linarith only [hu])
  have M9:s0*((wf -1048574) -4622976)<=0:=mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hwf])
  by_cases hcmp:3*(9*v0 -u0)<=9*b0 -16*u0
  . have h2:0<=(9*v0 -u0)*(289413 -e2 -3*e3):=mul_nonneg K4 (by linarith only [hev])
    have h3:0<=((9*b0 -16*u0) -3*(9*v0 -u0))*(96471 -e3):=
      mul_nonneg (by linarith only [hcmp]) (by linarith only [hv])
    have hm:(9*b0 -16*u0)*96471<=max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471):=le_max_right _ _
    have hid:9*W -9*pWt=
        9*((W+2*b0*reg) -(2*(base*1476660+b0*reg+u0*e1+v0*e2+b0*e3) -1+s0*(wf -1048574)))+
        9*(s0*((wf -1048574) -4622976)) -
        2*(u0*(2154040 -e2 -9*e1 -16*e3)) -2*((9*v0 -u0)*(289413 -e2 -3*e3)) -
        2*(((9*b0 -16*u0) -3*(9*v0 -u0))*(96471 -e3))+
        2*((9*b0 -16*u0)*96471 -max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471))+
        (((2*(base*1476660) -1+s0*4622976)*9+2*u0*2154040+
          2*max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471)) -9*pWt):=by ring
    linarith only [hid,hwt,M9,h1,h2,h3,hm,FRr]
  . have h2:0<=(3*(9*v0 -u0) -(9*b0 -16*u0))*e3:=
      mul_nonneg (by linarith only [hcmp]) he3
    have h3:0<=(9*v0 -u0)*(289413 -e2 -3*e3):=mul_nonneg K4 (by linarith only [hev])
    have hm:(9*v0 -u0)*289413<=max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471):=le_max_left _ _
    have hid:9*W -9*pWt=
        9*((W+2*b0*reg) -(2*(base*1476660+b0*reg+u0*e1+v0*e2+b0*e3) -1+s0*(wf -1048574)))+
        9*(s0*((wf -1048574) -4622976)) -
        2*(u0*(2154040 -e2 -9*e1 -16*e3)) -2*((3*(9*v0 -u0) -(9*b0 -16*u0))*e3) -
        2*((9*v0 -u0)*(289413 -e2 -3*e3))+
        2*((9*v0 -u0)*289413 -max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471))+
        (((2*(base*1476660) -1+s0*4622976)*9+2*u0*2154040+
          2*max ((9*v0 -u0)*289413) ((9*b0 -16*u0)*96471)) -9*pWt):=by ring
    linarith only [hid,hwt,M9,h1,h2,h3,hm,FRr]
private theorem MP (s0 W base b0 u0 v0 BSu reg e1 e2 e3 wf cardA lineSum ordSum O1:ℤ)
    (hs0:0<=s0) (hu0:0<=u0) (K4:0<=9*v0 -u0) (he3:0<=e3)
    (hwt:W+2*b0*reg<=2*(base*1476660+b0*reg+u0*e1+v0*e2+b0*e3) -1+s0*(wf -1048574))
    (AdN:2*base*cardA+2*b0*e3+s0*ordSum<=lineSum)
    (Bc0:O1=wf -1048574 -ordSum) (hg:O1<=82994)
    (he:e2<=289413) (hu:e2+9*e1+16*e3<=2154040)
    (Fr8:(s0*82994 -1)*9+2*u0*2154040+2*(9*v0 -u0)*289413<=9*BSu):
    W -lineSum+2*base*(cardA -1476660)<=BSu:=by
  have h1:0<=u0*(2154040 -e2 -9*e1 -16*e3):=mul_nonneg hu0 (by linarith only [hu])
  have h2:0<=(9*v0 -u0)*(289413 -e2):=mul_nonneg K4 (by linarith only [he])
  have h3:0<=u0*e3:=mul_nonneg hu0 he3
  have hsg:s0*(O1 -82994)<=0:=mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hg])
  have hsc:s0*(wf -1048574 -ordSum -O1)=0:=by rw [Bc0];ring
  have hid:9*(W -lineSum+2*base*(cardA -1476660)) -9*BSu=
      9*((W+2*b0*reg) -(2*(base*1476660+b0*reg+u0*e1+v0*e2+b0*e3) -1+s0*(wf -1048574)))+
      9*((2*base*cardA+2*b0*e3+s0*ordSum) -lineSum)+
      9*(s0*(wf -1048574 -ordSum -O1))+9*(s0*(O1 -82994)) -
      2*(u0*(2154040 -e2 -9*e1 -16*e3)) -2*((9*v0 -u0)*(289413 -e2)) -32*(u0*e3)+
      (((s0*82994 -1)*9+2*u0*2154040+2*(9*v0 -u0)*289413) -9*BSu):=by ring
  linarith only [hid,hwt,AdN,hsc,hsg,h1,h2,h3,Fr8]
theorem Dgp {c:SG} (cert:Cert c) {K7:ℤ ->Prop}
    (Mr:∀ (a:Profile) (r B:ℤ),0<=B ->a.wf<=5671550 ->0<=a.wf -5242874 ->
      0<=a.n0 ->0<=a.n1 ->0<=a.n3 ->0<=a.e2 ->0<=a.e1 ->0<=r ->a.e1<=a.n1 ->
      2097176+16*a.n3+a.e2+4*B<=8*(a.wf -5242874)+12*a.n0+7*a.n1 ->
      a.MW<=a.wf -5242874 ->a.MW<=r+a.n0+a.n3+a.e2+a.e1+B ->
      (a.wf -5242874)+2*(a.n0+a.n1)<=531402 ->
      1000*(a.wf -5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3 ->
      20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf -5242874)+12*a.n0+7*a.n1 -2097176) ->
      a.e2+3*a.n3<=289413 ->K7 a.n1 ->Geo (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 B ->
      c.uxV a r)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q)
    (Sk:(f.WF -5242874)+2*(count f.k 0+count f.k 1)<=531402)
    (deriv:ujF.CLg f)
    (BdH:ucu.VF f+3*(three f).card<=289413)
    (A9d:(three f).card<=96471)
    (Axq:ujF.Geometry f)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
    (BAu:∀ t∈S,ACO<=(Az t).card)
    (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
    {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
    (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
    (R T:FractionRing K[X])
    (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
      (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
    (LN:20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+
      85*(8*((d.D.Mg:ℤ) -5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) -2097176))
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
    (ZU:1000000<S.card)
    (side:K7 (d.D.n1:ℤ))
    (RU:∀ B:Finset (AlgebraicClosure K),
      (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i) ≠ x)/\
       ((d.D.gj 2).map ucP.ι).eval x=0/\ ((d.D.gj 0).map ucP.ι).eval x=0) ->
      Geo ((d.D.Mg:ℤ) -5242874) d.D.n0 d.D.n1 d.D.n3 (yY d.D) B.card):
    c.u3a Kc Kl q S P Az:=by
  have ok:=of_decide_eq_true cert.RI
  obtain ⟨hs2,h2hs,hsJ,hqD,_,_,hbpos,_,_,_,_,_,Ero,_,_,_,GYj,FRr,K4,_,Fr8⟩:=ok
  let use (t:K) (ht:t∈S):yK f t (P t) (Az t):=
    if eq:t=z then eq ▸ d else (native t ht).some
  have anchor:use z hz=d:=by simp [use]
  have DgM:A0F (use z hz):=anchor.symm ▸ low
  have FV3:(use z hz).D.gj 1=0:=anchor.symm ▸ mid
  obtain ⟨AeX,ACX,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
  have Qm:2*(f.WF -5242874)<S.card:=by omega
  have many:UT q f.F+(f.WF -5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
  obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
    Jpi hq S P Az use hz ACX sep.symm DgM Axq clean FV3 Qm many den red
  rw [anchor] at degree countSup points
  have CXL:=d.generic_middle_zero clean mid
  obtain ⟨KG,X7,units⟩:=Jpj S P Az use z d CXL rho mon
    (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
  have Drn:=d.D.uh3 2
  change (d.D.gj 2).natDegree<=d.D.Mg+1 -5242875 at Drn
  rw [d.weight] at Drn
  have dr:rho.natDegree<=428676:=by omega
  have cm:rho.natDegree*UT q f.F<=428676*(42*q):=Nat.mul_le_mul dr height
  have B1G:428676*(42*q)<=10000000000000000*q:=by
    rw [<-Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide+kernel)
  have GWD:KG.card<=10000000000000000*q:=X7.trans (cm.trans B1G)
  have away:∀ i:I,rho.eval (BinaryIRSProfile.domain i) ≠ 0:=by
    intro i DQn
    have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
        (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
      rw [eval_map_apply,DQn,map_zero]
    exact (points _ mapped).1 i rfl
  have Gzf:c.u3b f den rho:=by
    intro u Ex6 Acf
    exact Jph f den red CXL
      (c.ulZ f+2*c.D2v*rho.natDegree) c.AHA.s (q*c.AHA.AAq) c.AHA.J c.D2v
      rho mon simple (fun x hx=>(points x hx).2.2) u Ex6 Acf
  have US:∀ i,f.k i<=3:=fun i=>d.orders ▸ low.Ajd i
  have C8x:∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ US i
  obtain ⟨c0,c1,_,c3⟩:=ueQ d US
  have FJ8:ucu.VF f=yY d.D:=ucu.uss d
  have BGV:(three f).card=count f.k 3:=rfl
  have FnE:(d.D.Mg -5242874)+2*(d.D.n0+d.D.n1)<=531402:=by rw [d.weight,c0,c1];exact Sk
  have EzS:yY d.D+3*d.D.n3<=289413:=by rw [<-FJ8,c3, <-BGV];exact BdH
  obtain ⟨B,_,countB,common⟩:=countSup
  have hZ:=uqc.IEM s mid C8x R T normal B common
  have hwD:5242874<=d.D.Mg:=by rw [d.weight];exact ACs
  have F8y:tax d.D<=rho.natDegree+d.D.n0+BW8 d.D+yY d.D+d.D.n3+B.card:=countB
  have GYL:(d.D.gj 2).natDegree<=d.D.Mg -5242874:=by
    have h:=d.D.uh3 2
    have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide+kernel
    rw [hw5] at h
    exact (Nat.succ_sub_succ d.D.Mg 5242874) ▸ h
  have hzt:tax d.D<=d.D.Mg -5242874:=by
    have BSg:(Px (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
      obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
      have hdn:Px (d.D.gj 2) ≠ 0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
      have hd:=congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd;omega
    exact BSg.trans GYL
  have A4y:c.uxV (A88 d den.natDegree) rho.natDegree:=by
    apply Mr (A88 d den.natDegree) rho.natDegree B.card
    . exact Int.natCast_nonneg _
    . simp only [A88,d.weight];omega
    . simp only [A88];rw [d.weight];omega
    . simp only [A88];exact Int.natCast_nonneg _
    . simp only [A88];exact Int.natCast_nonneg _
    . simp only [A88];exact Int.natCast_nonneg _
    . simp only [A88];exact Int.natCast_nonneg _
    . simp only [A88];exact Int.natCast_nonneg _
    . exact Int.natCast_nonneg _
    . simp only [A88];exact_mod_cast u0L d.D
    . simp only [A88];omega
    . simp only [A88, <-ASX];rw [d.weight] at hzt ⊢;omega
    . simp only [A88, <-ASX];unfold yY BW8 at F8y;omega
    . simp only [A88]
      have h1:((d.D.Mg -5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=531402:=by exact_mod_cast FnE
      rwa [Nat.cast_sub hwD] at h1
    . unfold ujF.CLg at deriv;simp only [A88,d.weight,c0,c1];omega
    . exact LN
    . simp only [A88];unfold yY at EzS;exact_mod_cast EzS
    . exact side
    . exact RU B common
  have A5i:=HCh cert hq f height d US den red rho A4y
  have hH:UT q f.F<=q*c.A2S:=
    height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q Ero)
  have hwf:wY -1<=f.WF:=(by decide+kernel:wY -1<=5242874).trans ACs
  obtain ⟨Q,Eold,qn,qd,lossOld,AAq,wt,ord,Bx1⟩:=
    JpX c.AHA rfl (by change 1<=c.s0;omega) (by change 4<=c.J0+c.s0;omega) (c.ulZ f) c.D2v
     f CXL den red hH hwf rho mon.ne_zero away Gzf
     (by rw [h2hs];exact A5i)
  have qd':Q.natDegree<=c.FWC:=qd.trans (by change c.J0+4*c.s0<=c.FWC;exact hqD)
  let E:=Eold ∪ KG
  have Gb7:E.card<=2097152*(42*q)+10000000000000000*q:=
    (Finset.card_union_le Eold KG).trans
     (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) GWD)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=c.CHI*q:=by
    intro j a
    have h1:((Q.coeff j).coeff a).natDegree<=q*c.A2S+c.s0*UT q f.F:=AAq j a
    have h2:c.s0*UT q f.F<=c.s0*(42*q):=Nat.mul_le_mul_left c.s0 height
    have h3:(c.A2S+c.s0*42)*q<=c.CHI*q:=Nat.mul_le_mul_right q GYj
    have h4:q*c.A2S+c.s0*(42*q)=(c.A2S+c.s0*42)*q:=by ring
    omega
  have Ern:(ex2 f).card=ucu.VF f:=by
    have oY:ujU d.D=ex2 f:=(ICr d).2
    rw [<-oY,urY];exact (ucu.uss d).symm
  have Ls:(ex2 f).card+9*(ex1 f).card+16*(three f).card<=2154040:=by
    have cnt:(ex1 f).card<=count f.k 1:=by
      apply Finset.card_le_card;intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    rw [Ern,FJ8,BGV, <-c3];unfold yY;rw [<-c1] at cnt
    clear * - cnt FnE hZ; omega
  have hms:(∑ i,ATl c.AHA f i)=c.b0*(regular f).card+c.u0*(ex1 f).card+c.v0*(ex2 f).card:=
    (JpU c.AHA rfl f US).trans (by simp only [SG.AHA,Nat.zero_mul,Nat.add_zero])
  have hpb:c.AHA.base=c.base:=rfl
  have Lx:c.AHA.b=c.b0:=rfl
  have M5:c.AHA.Ov=0:=rfl
  have K5:c.AHA.s=c.s0:=rfl
  have FRz:(Vi Q wY:ℤ)+2*(c.b0:ℤ)*((regular f).card:ℤ)<=
      2*((c.base:ℤ)*1476660+c.b0*((regular f).card:ℤ)+c.u0*((ex1 f).card:ℤ)+
        c.v0*((ex2 f).card:ℤ)+c.b0*((three f).card:ℤ)) -1+(c.s0:ℤ)*((f.WF:ℤ) -1048574):=by
    unfold SG.ulZ at wt;rw [hms,Erx,hpb,Lx,M5,K5] at wt;dsimp only [ACO] at wt
    have hfl:1048574<=f.WF:=by omega
    have hx:1<=2*(c.base*1476660+(c.b0*(regular f).card+c.u0*(ex1 f).card+c.v0*(ex2 f).card)+(c.b0+0)*(three f).card):=
      Nat.le_trans (Nat.mul_pos hbpos CHM) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide))))
    have Oj:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hx,Nat.cast_sub hfl] at Oj
    linarith only [Oj]
  have Bhi:Vi Q wY<=c.pWt:=by
    have I8H:((ex2 f).card:ℤ)+3*((three f).card:ℤ)<=289413:=by rw [Ern];exact_mod_cast BdH
    have hv':((three f).card:ℤ)<=96471:=by exact_mod_cast A9d
    have hu':((ex2 f).card:ℤ)+9*((ex1 f).card:ℤ)+16*((three f).card:ℤ)<=2154040:=by exact_mod_cast Ls
    have Mx:(f.WF:ℤ) -1048574<=4622976:=by omega
    exact Int.ofNat_le.mp (MN (c.s0:ℤ) (Vi Q wY:ℤ) c.base c.b0 c.u0 c.v0 c.pWt
      ((regular f).card:ℤ) ((ex1 f).card:ℤ) ((ex2 f).card:ℤ) ((three f).card:ℤ) (f.WF:ℤ)
      (Int.natCast_nonneg c.s0) (Int.natCast_nonneg c.u0) K4 (Int.natCast_nonneg _) FRz Mx I8H hv' hu' FRr)
  have Bhg:∀ t∈S,t ∉ E ->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
    intro t ht he;obtain ⟨b⟩:=native t ht
    have pd:(P t).natDegree<=wY:=b.message ▸ b.D.Azg
    have eq:ABm (ZG f.F t) (P t)=0:=by
      rw [<-b.message, <-b.AV0];unfold ubY.Mt.F;exact b.D.A1m
    have SP (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval t:=by
      rw [udz, <-b.ARs,b.BR9,b.message,b.Atw]
    have MZ:c.ulZ f<∑ i,if i∈Az t then 2*ABd c.AHA f i else 2*ATl c.AHA f i:=
      MqB f.k (ATl c.AHA f) (Az t) c.AHA.base (c.AHA.b+c.AHA.Ov) ACO (uld.upI b) (Nat.mul_pos hbpos CHM) (BAu t ht)
    exact Bx1 t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq SP
      (units t ht (fun h=>he (Finset.mem_union_right _ h))) MZ
  have BiU:∀ t∈S,(Vi Q wY:ℤ) -
      (∑ i∈Az t,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
      2*(c.base:ℤ)*((Az t).card -(ACO:ℤ))<=c.BSu:=by
    intro t ht;obtain ⟨b⟩:=native t ht
    have hg:VJ f.WF f.k (Az t)<=82994:=by have:=O1 t ht;omega
    have Bc0:=uld.uz9 b US
    have AdN:=Jp7 c.AHA rfl rfl b US
      (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) ord
    simp only [hpb,Lx,M5,K5,Nat.add_zero] at AdN
    push_cast at AdN
    dsimp only [ACO] at AdN ⊢
    have Gb4:((ex2 f).card:ℤ)<=289413:=by rw [Ern];omega
    have hu':((ex2 f).card:ℤ)+9*((ex1 f).card:ℤ)+16*((three f).card:ℤ)<=2154040:=by exact_mod_cast Ls
    exact MP (c.s0:ℤ) (Vi Q wY:ℤ) c.base c.b0 c.u0 c.v0 c.BSu
      ((regular f).card:ℤ) ((ex1 f).card:ℤ) ((ex2 f).card:ℤ) ((three f).card:ℤ) (f.WF:ℤ)
      ((Az t).card:ℤ) (∑ i∈Az t,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ)) _ _
      (Int.natCast_nonneg c.s0) (Int.natCast_nonneg c.u0) K4 (Int.natCast_nonneg _) FRz AdN Bc0 hg Gb4 hu' Fr8
  exact ⟨Q,E,qn,qd',Gb7,Bhh,Bhi,Bhg,BiU⟩
end ProximityPrize.SubmissionBinaryLower.Z45Core
namespace ProximityPrize.SubmissionBinaryLower.uAQcMid
section
open udR ucF
open udH (AOD)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:=![15298484,81353514835,839965411,85305248711132414,563997510209197424115,8613237550932429116,8214232296787,720060899845]
private theorem EgT:
  PU 1048575 1714 8922 1715=![1471470,1681399720,0,1763072870699140,2266870943501419255,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgU:
  PU 1048575 1714 8922 8923=![13829586,67408041468,0,70682375653791456,424918999240668967723,0,0,0]:=AGB EgT (by decide+kernel)
theorem FXK:
  PU 1048575 1714 8922 10637=umw:=AI6 EgU (by decide+kernel)
def umg:Fin 8->ℕ:=![15282707,81231409925,838496513,85177212576287463,562890001191625293177,8594218546307989796,8196094340855,718382437921]
private theorem EgJ:
  PU 1048575 1713 8918 1714=![1469755,1678460210,0,1759990575470645,2261587889479778825,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgK:
  PU 1048575 1713 8918 8918=![13813809,67293281048,0,70562040766079357,423957680441881414073,0,0,0]:=AGB EgJ (by decide+kernel)
private theorem EgL:
  PU 1048575 1713 8918 8919=![13815522,67308557582,0,70578059356252079,424100534229041748869,0,0,0]:=AG9 EgK (by decide+kernel)
private theorem EgM:
  PU 1048575 1713 8918 10631=![15282706,81231399294,838494800,85177201428888351,562889882683625333505,8594199450813310940,8196076129952,718379503552]:=AI6 EgL (by decide+kernel)
theorem FXD:
  PU 1048575 1713 8918 10632=umg:=AG9 EgM (by decide+kernel)
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):AQc:=
 ⟨true,1139,10587726381,103,109,427976,12387037805,(if q=1 then 22972667034 else 39752896242),0,0⟩
theorem FXJ (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 3028 15778 17039684243 315502135 q (478597347*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
private def SI:Z45Core.SG:=
  ⟨1714,8922,857,15778,3763,735,478525359,108,222,17039684243,315502135,478597347,2826075,39091917760,umw,umg,12787297,
   12099524863,32046071358687,12108433778,32077483872540,12113883639,32096835541212,13081488889,35559938243571,13096698489,35615035570380,14151705448,39504927834940,14177504730,39601010348940,19549148264,61087310779196,19560569170,61135774687957,19592603454,61269147199317⟩
private theorem K8:Qc 3027 1713=12099524863/\ Sv 3027 1713=32046071358687:=ubt.O3 (by decide+kernel)
private theorem K9:Qc 3028 1713=12108433778/\ Sv 3028 1713=32077483872540:=ubt.O3 (by decide+kernel)
private theorem Kj:Qc 3028 1714=12113883639/\ Sv 3028 1714=32096835541212:=ubt.O3 (by decide+kernel)
private theorem L5:Qc 3135 1713=13081488889/\ Sv 3135 1713=35559938243571:=ubt.O3 (by decide+kernel)
private theorem L6:Qc 3136 1714=13096698489/\ Sv 3136 1714=35615035570380:=ubt.O3 (by decide+kernel)
private theorem L7:Qc 3248 1713=14151705448/\ Sv 3248 1713=39504927834940:=ubt.O3 (by decide+kernel)
private theorem L8:Qc 3250 1714=14177504730/\ Sv 3250 1714=39601010348940:=ubt.O3 (by decide+kernel)
private theorem L9:Qc 3760 1713=19549148264/\ Sv 3760 1713=61087310779196:=ubt.O3 (by decide+kernel)
private theorem LC:Qc 3761 1713=19560569170/\ Sv 3761 1713=61135774687957:=ubt.O3 (by decide+kernel)
private theorem LI:Qc 3763 1714=19592603454/\ Sv 3763 1714=61269147199317:=ubt.O3 (by decide+kernel)
private theorem ASK:Z45Core.Cert SI:=
  ⟨FXK,FXD,by decide+kernel,by decide+kernel,K8,K9,Kj,L5,L6,L7,L8,L9,LC,LI⟩
private theorem LL:SI.checkUnW 12025466399 (-1470) (-1026) 216=true:=by decide+kernel
private theorem AUM:SI.checkUF6 1 5 0 (-2105595454125691216237) 7313081561126060 17049171118599934 8522950517547990 (-8225621899711758) 514538826511450 (-702890998779913) 701787262498910 63120942789048=true:=by decide+kernel
private theorem AOc:SI.checkUF6 1 42 0 (-2105737363546392478135) 7313080995665901 17049249798233912 8523029856441678 (-8225262606516014) 514357166660920 (-702922023150894) 701134571609144 63008375836680=true:=by decide+kernel
private theorem ASA:SI.checkUF6 1 42 37 (-2105849892003375498108) 7313049971294920 17049329691596132 8523109749803898 (-8225262606516014) 514412928966796 (-702859920059706) 701041417035780 62996636403864=true:=by decide+kernel
private theorem Adk:SI.checkUF6 2 10 0 (-4211190903851379682398) 14626163106969413 34098342201571062 17045901017285004 (-16451243782233854) 1029077651947532 (-1405781996090928) 1403574523530636 126241885446120=true:=by decide+kernel
private theorem AvG:SI.checkUF6 2 84 0 (-4211474722692782206194) 14626161976049095 34098499560839018 17046059695072380 (-16450525195842366) 1028714332246472 (-1405844044832890) 1402269141751104 126016751541384=true:=by decide+kernel
private theorem Aqd:SI.checkUF6 2 84 74 (-4211699779606748246140) 14626099927307133 34098659347563458 17046219481796820 (-16450525195842366) 1028825856858224 (-1405719838650514) 1402082832604376 125993272675752=true:=by decide+kernel
private theorem FXE (t n₀ LG v E z r B F:ℤ) (hf:0<=F) (hle:F<=LG)
  (h₀:0<=n₀) (ACX:0<=LG) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=428676) (hzt:z<=t) (B9P:z<=r+n₀+v+E+F+B)
  (EHz:t+2*(n₀+LG)<=531402)
  (BIj:1000*t+1360*(n₀+LG)<334947001+1053*v)
  (hEv:E+3*v<=289413)
  (K3:50000<=LG/\ LG<=100000)
  (RU:Geo t n₀ LG v E B)
  (LN:(20971520+690*v<=110*n₀+175*LG+85*(8*t+12*n₀+7*LG-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*LG):
  0< -2105595454125691216237+7313081561126060*t+17049171118599934*n₀+8522950517547990*LG-8225621899711758*v+514538826511450*E-702890998779913*z+701787262498910*r+63120942789048*F/\
  0< -2105737363546392478135+7313080995665901*t+17049249798233912*n₀+8523029856441678*LG-8225262606516014*v+514357166660920*E-702922023150894*z+701134571609144*r+63008375836680*F/\
  0< -2105849892003375498108+7313049971294920*t+17049329691596132*n₀+8523109749803898*LG-8225262606516014*v+514412928966796*E-702859920059706*z+701041417035780*r+62996636403864*F/\
  0< -4211190903851379682398+14626163106969413*t+34098342201571062*n₀+17045901017285004*LG-16451243782233854*v+1029077651947532*E-1405781996090928*z+1403574523530636*r+126241885446120*F/\
  0< -4211474722692782206194+14626161976049095*t+34098499560839018*n₀+17046059695072380*LG-16450525195842366*v+1028714332246472*E-1405844044832890*z+1402269141751104*r+126016751541384*F/\
  0< -4211699779606748246140+14626099927307133*t+34098659347563458*n₀+17046219481796820*LG-16450525195842366*v+1028825856858224*E-1405719838650514*z+1402082832604376*r+125993272675752*F:=by
 obtain ⟨sp,alt⟩:=RU
 rcases alt with g|g|g|g<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
private theorem K6 (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5671550)
    (ht:0<=a.wf -5242874) (Sf:0<=a.n0) (TI:0<=a.n1) (hv:0<=a.n3)
    (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (DId:a.e1<=a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf -5242874)+12*a.n0+7*a.n1)
    (hzt:a.MW<=a.wf -5242874) (Gck:a.MW<=r+a.n0+a.n3+a.e2+a.e1+B)
    (EHz:(a.wf -5242874)+2*(a.n0+a.n1)<=531402)
    (BIj:1000*(a.wf -5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)
    (LN:20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf -5242874)+12*a.n0+7*a.n1 -2097176))
    (hEv:a.e2+3*a.n3<=289413)
    (K3:50000<=a.n1/\ a.n1<=100000)
    (RU:Geo (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 B):
    SI.uxV a r:=by
  have B1V:=Z45Core.Iaz LL a
  refine ⟨?_,?_,?_⟩
  . change 1048575*((8922:ℤ)+1714)+a.MW*1714<=SI.unW a.AET+(1714:ℤ)*r
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . change 1048575*((8922:ℤ)+1714 -5)+a.MW*(1714 -1)<=SI.unW a.AET+(1714:ℤ)*r -a.wf
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . have all:=FXE (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 a.MW r B a.e1 _hf DId Sf TI hv hE hr hb
      (by omega) hzt (by omega) EHz BIj hEv K3 RU LN hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq ci
    rcases hq with rfl | rfl<;>fin_cases ci
    . change 0<SI.uf6 1 5 0 a r;rw [Z45Core.Cpq AUM];linarith only [c0]
    . change 0<SI.uf6 1 42 0 a r;rw [Z45Core.Cpq AOc];linarith only [c1]
    . change 0<SI.uf6 1 42 37 a r;rw [Z45Core.Cpq ASA];linarith only [c2]
    . change 0<SI.uf6 2 10 0 a r;rw [Z45Core.Cpq Adk];linarith only [c3]
    . change 0<SI.uf6 2 84 0 a r;rw [Z45Core.Cpq AvG];linarith only [c4]
    . change 0<SI.uf6 2 84 74 a r;rw [Z45Core.Cpq Aqd];linarith only [c5]
def u3a (Kc Kl:I ->K) (q:ℕ) (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I):Prop:=
  SI.u3a Kc Kl q S P Az
theorem Dgp {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q)
    (Sk:(f.WF -5242874)+2*(count f.k 0+count f.k 1)<=531402)
    (deriv:ujF.CLg f)
    (BdH:ucu.VF f+3*(three f).card<=289413)
    (A9d:(three f).card<=96471)
    (Axq:ujF.Geometry f)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
    (BAu:∀ t∈S,ACO<=(Az t).card)
    (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
    {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
    (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
    (R T:FractionRing K[X])
    (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
      (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
    (LN:20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+
      85*(8*((d.D.Mg:ℤ) -5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) -2097176))
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
    (ZU:1000000<S.card)
    (side:50000<=d.D.n1/\ d.D.n1<=100000)
    (RU:∀ B:Finset (AlgebraicClosure K),
      (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i) ≠ x)/\
       ((d.D.gj 2).map ucP.ι).eval x=0/\ ((d.D.gj 0).map ucP.ι).eval x=0) ->
      Geo ((d.D.Mg:ℤ) -5242874) d.D.n0 d.D.n1 d.D.n3 (yY d.D) B.card):
    u3a Kc Kl q S P Az:=
  Z45Core.Dgp ASK (K7:=fun n=>50000<=n/\ n<=100000) K6 hq f ACs ALl height Sk deriv BdH A9d Axq
    S P Az native BAu O1 hz d low s mid clean R T normal LN den red ASX ZU (by exact ⟨by exact_mod_cast side.1,by exact_mod_cast side.2⟩) RU
end
end ProximityPrize.SubmissionBinaryLower.uAQcMid
namespace ProximityPrize.SubmissionBinaryLower.uAQcLow
section
open udR ucF
open udH (AOD)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:=![21448004,121132966305,2346013311,127016974260884834,876171194866580506485,24819258378499564291,23669515891247,2832225662945]
private theorem EgT:
  PU 1048575 2414 8882 2415=![2917320,4694940320,0,4922994698573840,8914312650442580780,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgU:
  PU 1048575 2414 8882 8883=![18534306,92907487358,0,97420447363146026,588475584582364849538,0,0,0]:=AGB EgT (by decide+kernel)
theorem FXK:
  PU 1048575 2414 8882 11297=umw:=AI6 EgU (by decide+kernel)
def umg:Fin 8->ℕ:=![21429467,120974700295,2343099613,126851020512533343,874637465040923455767,24777377275561417721,23629574914235,2827536550021]
private theorem EgJ:
  PU 1048575 2413 8878 2414=![2914905,4689110510,0,4916881708467995,8899555892327070950,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgK:
  PU 1048575 2413 8878 8878=![18515769,92763789838,0,97269769766282587,587237743640147826278,0,0,0]:=AGB EgJ (by decide+kernel)
private theorem EgL:
  PU 1048575 2413 8878 8879=![18518182,92785212452,0,97292232980847559,587437172059055647694,0,0,0]:=AG9 EgK (by decide+kernel)
private theorem EgM:
  PU 1048575 2413 8878 11291=![21429466,120974689004,2343097200,126851008673075431,874637331361604171375,24777348706949476065,23629547669052,2827530727452]:=AI6 EgL (by decide+kernel)
theorem FXD:
  PU 1048575 2413 8878 11292=umg:=AG9 EgM (by decide+kernel)
end
abbrev Geo:=ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):AQc:=
 ⟨true,1298,10966563464,117,99,427986,14114718289,(if q=1 then 25079184601 else 43102096873),0,0⟩
theorem FXJ (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 2942 18538 20048284081 359582273 q (420003672*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
private def SI:Z45Core.SG:=
  ⟨2414,8882,1207,18538,3933,991,419902284,63,230,20048284081,359582273,420003672,4381211,71374206328,umw,umg,20918517,
   14658627230,42349926986152,14669915773,42391695139637,14674384582,42411019936353,15379232570,45037173264505,15395516665,45101188647450,17369717239,52675368588941,17399829957,52796073904693,28181304339,99086682255261,28197366785,99161256670162,28238396809,99353428871802⟩
private theorem K8:Qc 2941 2413=14658627230/\ Sv 2941 2413=42349926986152:=ubt.O3 (by decide+kernel)
private theorem K9:Qc 2942 2413=14669915773/\ Sv 2942 2413=42391695139637:=ubt.O3 (by decide+kernel)
private theorem Kj:Qc 2942 2414=14674384582/\ Sv 2942 2414=42411019936353:=ubt.O3 (by decide+kernel)
private theorem L5:Qc 3004 2413=15379232570/\ Sv 3004 2413=45037173264505:=ubt.O3 (by decide+kernel)
private theorem L6:Qc 3005 2414=15395516665/\ Sv 3005 2414=45101188647450:=ubt.O3 (by decide+kernel)
private theorem L7:Qc 3170 2413=17369717239/\ Sv 3170 2413=52675368588941:=ubt.O3 (by decide+kernel)
private theorem L8:Qc 3172 2414=17399829957/\ Sv 3172 2414=52796073904693:=ubt.O3 (by decide+kernel)
private theorem L9:Qc 3930 2413=28181304339/\ Sv 3930 2413=99086682255261:=ubt.O3 (by decide+kernel)
private theorem LC:Qc 3931 2413=28197366785/\ Sv 3931 2413=99161256670162:=ubt.O3 (by decide+kernel)
private theorem LI:Qc 3933 2414=28238396809/\ Sv 3933 2414=99353428871802:=ubt.O3 (by decide+kernel)
private theorem ASK:Z45Core.Cert SI:=
  ⟨FXK,FXD,by decide+kernel,by decide+kernel,K8,K9,Kj,L5,L6,L7,L8,L9,LC,LI⟩
private theorem LL:SI.checkUnW 12845222703 (-1982) (-1522) 126=true:=by decide+kernel
private theorem AUM:SI.checkUF6 1 5 0 (-2502047911721089009915) 8998161077784465 18956140174358636 9476053823509526 (-9809842212768804) 490160680291218 (-1223440222520983) 1221826430402110 14153390005398=true:=by decide+kernel
private theorem AOc:SI.checkUF6 1 42 0 (-2502577951689213366229) 8998160284894186 18956352339208742 9476266823711814 (-9809058382139604) 489997598474280 (-1223526917206664) 1220003667332804 14066264605344=true:=by decide+kernel
private theorem ASA:SI.checkUF6 1 42 37 (-2502867682796283722156) 8998073590208505 18956566012337874 9476480496840946 (-9809058382139604) 490161680463452 (-1223353420028476) 1219743421654840 14052680945268=true:=by decide+kernel
private theorem Adk:SI.checkUF6 2 10 0 (-5004095817483772265638) 17996322134139463 37912280303572754 18952107624451620 (-19619684402175138) 980321359414956 (-2446880442128268) 2443652857892936 28306779977028=true:=by decide+kernel
private theorem AvG:SI.checkUF6 2 84 0 (-5005155897420020978266) 17996320548358905 37912704633272966 18952533624856196 (-19618116740916738) 979995195781080 (-2447053831499630) 2440007331754324 28132529176920=true:=by decide+kernel
private theorem Aqd:SI.checkUF6 2 84 74 (-5005735359634161690120) 17996147158987543 37913131979531230 18952960971114460 (-19618116740916738) 980323359759424 (-2446706837143254) 2439486840398396 28105361856768=true:=by decide+kernel
private theorem FXE (t n₀ LG v E z r B F:ℤ) (hf:0<=F) (hle:F<=LG)
  (h₀:0<=n₀) (ACX:0<=LG) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=428676) (hzt:z<=t) (B9P:z<=r+n₀+v+E+F+B)
  (EHz:t+2*(n₀+LG)<=531402)
  (BIj:1000*t+1360*(n₀+LG)<334947001+1053*v)
  (hEv:E+3*v<=289413)
  (K3:LG<=50000)
  (RU:Geo t n₀ LG v E B)
  (LN:(20971520+690*v<=110*n₀+175*LG+85*(8*t+12*n₀+7*LG-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*LG):
  0< -2502047911721089009915+8998161077784465*t+18956140174358636*n₀+9476053823509526*LG-9809842212768804*v+490160680291218*E-1223440222520983*z+1221826430402110*r+14153390005398*F/\
  0< -2502577951689213366229+8998160284894186*t+18956352339208742*n₀+9476266823711814*LG-9809058382139604*v+489997598474280*E-1223526917206664*z+1220003667332804*r+14066264605344*F/\
  0< -2502867682796283722156+8998073590208505*t+18956566012337874*n₀+9476480496840946*LG-9809058382139604*v+490161680463452*E-1223353420028476*z+1219743421654840*r+14052680945268*F/\
  0< -5004095817483772265638+17996322134139463*t+37912280303572754*n₀+18952107624451620*LG-19619684402175138*v+980321359414956*E-2446880442128268*z+2443652857892936*r+28306779977028*F/\
  0< -5005155897420020978266+17996320548358905*t+37912704633272966*n₀+18952533624856196*LG-19618116740916738*v+979995195781080*E-2447053831499630*z+2440007331754324*r+28132529176920*F/\
  0< -5005735359634161690120+17996147158987543*t+37913131979531230*n₀+18952960971114460*LG-19618116740916738*v+980323359759424*E-2446706837143254*z+2439486840398396*r+28105361856768*F:=by
 obtain ⟨sp,alt⟩:=RU
 rcases alt with g|g|g|g<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
private theorem K6 (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5671550)
    (ht:0<=a.wf -5242874) (Sf:0<=a.n0) (TI:0<=a.n1) (hv:0<=a.n3)
    (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (DId:a.e1<=a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf -5242874)+12*a.n0+7*a.n1)
    (hzt:a.MW<=a.wf -5242874) (Gck:a.MW<=r+a.n0+a.n3+a.e2+a.e1+B)
    (EHz:(a.wf -5242874)+2*(a.n0+a.n1)<=531402)
    (BIj:1000*(a.wf -5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)
    (LN:20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf -5242874)+12*a.n0+7*a.n1 -2097176))
    (hEv:a.e2+3*a.n3<=289413)
    (K3:a.n1<=50000)
    (RU:Geo (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 B):
    SI.uxV a r:=by
  have B1V:=Z45Core.Iaz LL a
  refine ⟨?_,?_,?_⟩
  . change 1048575*((8882:ℤ)+2414)+a.MW*2414<=SI.unW a.AET+(2414:ℤ)*r
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . change 1048575*((8882:ℤ)+2414 -5)+a.MW*(2414 -1)<=SI.unW a.AET+(2414:ℤ)*r -a.wf
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . have all:=FXE (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 a.MW r B a.e1 _hf DId Sf TI hv hE hr hb
      (by omega) hzt (by omega) EHz BIj hEv K3 RU LN hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq ci
    rcases hq with rfl | rfl<;>fin_cases ci
    . change 0<SI.uf6 1 5 0 a r;rw [Z45Core.Cpq AUM];linarith only [c0]
    . change 0<SI.uf6 1 42 0 a r;rw [Z45Core.Cpq AOc];linarith only [c1]
    . change 0<SI.uf6 1 42 37 a r;rw [Z45Core.Cpq ASA];linarith only [c2]
    . change 0<SI.uf6 2 10 0 a r;rw [Z45Core.Cpq Adk];linarith only [c3]
    . change 0<SI.uf6 2 84 0 a r;rw [Z45Core.Cpq AvG];linarith only [c4]
    . change 0<SI.uf6 2 84 74 a r;rw [Z45Core.Cpq Aqd];linarith only [c5]
def u3a (Kc Kl:I ->K) (q:ℕ) (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I):Prop:=
  SI.u3a Kc Kl q S P Az
theorem Dgp {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q)
    (Sk:(f.WF -5242874)+2*(count f.k 0+count f.k 1)<=531402)
    (deriv:ujF.CLg f)
    (BdH:ucu.VF f+3*(three f).card<=289413)
    (A9d:(three f).card<=96471)
    (Axq:ujF.Geometry f)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
    (BAu:∀ t∈S,ACO<=(Az t).card)
    (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
    {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
    (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
    (R T:FractionRing K[X])
    (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
      (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
    (LN:20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+
      85*(8*((d.D.Mg:ℤ) -5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) -2097176))
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
    (ZU:1000000<S.card)
    (side:d.D.n1<=50000)
    (RU:∀ B:Finset (AlgebraicClosure K),
      (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i) ≠ x)/\
       ((d.D.gj 2).map ucP.ι).eval x=0/\ ((d.D.gj 0).map ucP.ι).eval x=0) ->
      Geo ((d.D.Mg:ℤ) -5242874) d.D.n0 d.D.n1 d.D.n3 (yY d.D) B.card):
    u3a Kc Kl q S P Az:=
  Z45Core.Dgp ASK (K7:=fun n=>n<=50000) K6 hq f ACs ALl height Sk deriv BdH A9d Axq
    S P Az native BAu O1 hz d low s mid clean R T normal LN den red ASX ZU (by exact_mod_cast side) RU
end
end ProximityPrize.SubmissionBinaryLower.uAQcLow
namespace ProximityPrize.SubmissionBinaryLower.uAQcHigh
section
open udR ucF
open udH (AOD)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:=![12404252,66061946587,392548835,69270897396735510,465048940234220962795,4110920787803873260,3920483684355,261143444485]
private theorem EgT:
  PU 1048575 1330 9322 1331=![886446,785982120,0,824160808487940,822306446668842135,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgU:
  PU 1048575 1330 9322 9323=![11519802,57424554852,0,60213945142420440,376509110531692006995,0,0,0]:=AGB EgT (by decide+kernel)
theorem FXK:
  PU 1048575 1330 9322 10653=umw:=AI6 EgU (by decide+kernel)
def umg:Fin 8->ℕ:=![12389611,65952998253,391664385,69156656913338871,464070560165218458713,4099810388528715700,3909887970695,260359231265]
private theorem EgJ:
  PU 1048575 1329 9318 1330=![885115,784211890,0,822304590450805,819837676679452585,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgK:
  PU 1048575 1329 9318 9318=![11505161,57320028768,0,60104341718933101,375621276795216778153,0,0,0]:=AGB EgJ (by decide+kernel)
private theorem EgL:
  PU 1048575 1329 9318 9319=![11506490,57332412390,0,60117326874489295,375742272474689393845,0,0,0]:=AG9 EgK (by decide+kernel)
private theorem EgM:
  PU 1048575 1329 9318 10647=![12389610,65952987606,391663056,69156645749162175,464070441300229176401,4099795551337886716,3909873820832,260357465024]:=AI6 EgL (by decide+kernel)
theorem FXD:
  PU 1048575 1329 9318 10648=umg:=AG9 EgM (by decide+kernel)
end
abbrev Geo:=ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):AQc:=
 ⟨true,900,11126428414,91,133,427952,9781658697,(if q=1 then 20905989959 else 36922229321),0,0⟩
theorem FXJ (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 3228 14642 15820519737 249026717 q (590542101*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
private def SI:Z45Core.SG:=
  ⟨1330,9322,665,14642,3740,512,590486241,153,130,15820519737,249026717,590542101,1886208,24122035968,umw,umg,9294705,
   11388325067,29917388413143,11396024534,29945087451132,11403038291,29967906769948,12597262370,34358065831740,12613190261,34414614736075,12403509014,33634149633020,12427293796,33719721588908,15660178142,46388906475373,15669233699,46426050680212,15697253715,46535670674460⟩
private theorem K8:Qc 3227 1329=11388325067/\ Sv 3227 1329=29917388413143:=ubt.O3 (by decide+kernel)
private theorem K9:Qc 3228 1329=11396024534/\ Sv 3228 1329=29945087451132:=ubt.O3 (by decide+kernel)
private theorem Kj:Qc 3228 1330=11403038291/\ Sv 3228 1330=29967906769948:=ubt.O3 (by decide+kernel)
private theorem L5:Qc 3380 1329=12597262370/\ Sv 3380 1329=34358065831740:=ubt.O3 (by decide+kernel)
private theorem L6:Qc 3381 1330=12613190261/\ Sv 3381 1330=34414614736075:=ubt.O3 (by decide+kernel)
private theorem L7:Qc 3356 1329=12403509014/\ Sv 3356 1329=33634149633020:=ubt.O3 (by decide+kernel)
private theorem L8:Qc 3358 1330=12427293796/\ Sv 3358 1330=33719721588908:=ubt.O3 (by decide+kernel)
private theorem L9:Qc 3737 1329=15660178142/\ Sv 3737 1329=46388906475373:=ubt.O3 (by decide+kernel)
private theorem LC:Qc 3738 1329=15669233699/\ Sv 3738 1329=46426050680212:=ubt.O3 (by decide+kernel)
private theorem LI:Qc 3740 1330=15697253715/\ Sv 3740 1330=46535670674460:=ubt.O3 (by decide+kernel)
private theorem ASK:Z45Core.Cert SI:=
  ⟨FXK,FXD,by decide+kernel,by decide+kernel,K8,K9,Kj,L5,L6,L7,L8,L9,LC,LI⟩
private theorem LL:SI.checkUnW 11680800607 (-1024) (-764) 306=true:=by decide+kernel
private theorem AUM:SI.checkUF6 1 5 0 (-2185188717273486268573) 7315828824285554 18182471232618046 9089668039222666 (-8466752675733204) 400066194118570 (-522246919345165) 521284080087470 139090180715706=true:=by decide+kernel
private theorem AOc:SI.checkUF6 1 42 0 (-2185216268825062111727) 7315828365869947 18182503673106048 9089701049471226 (-8466566365030626) 399988047236492 (-522261410927410) 520978987978680 138950242799700=true:=by decide+kernel
private theorem ASA:SI.checkUF6 1 42 37 (-2185263411688777459092) 7315813874287702 18182537183147648 9089734559512826 (-8466566365030626) 400013048869092 (-522232395038270) 520935464194180 138940229056800=true:=by decide+kernel
private theorem Adk:SI.checkUF6 2 10 0 (-4370377430846452886542) 14631657636181497 36364942434443542 18179336063051716 (-16933505337127710) 800132387559580 (-1044493837805880) 1042568159291820 278180361195792=true:=by decide+kernel
private theorem AvG:SI.checkUF6 2 84 0 (-4370432533949604572850) 14631656719350283 36365007315419546 18179402083548836 (-16933132715722554) 799976093795424 (-1044522820970370) 1041957975074240 277900485363780=true:=by decide+kernel
private theorem Aqd:SI.checkUF6 2 84 74 (-4370526819677035267580) 14631627736185793 36365074335502746 18179469103632036 (-16933132715722554) 800026097060624 (-1044464789192090) 1041870927505240 277880457877980=true:=by decide+kernel
private theorem FXE (t n₀ LG v E z r B F:ℤ) (hf:0<=F) (hle:F<=LG)
  (h₀:0<=n₀) (ACX:0<=LG) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=428676) (hzt:z<=t) (B9P:z<=r+n₀+v+E+F+B)
  (EHz:t+2*(n₀+LG)<=531402)
  (BIj:1000*t+1360*(n₀+LG)<334947001+1053*v)
  (hEv:E+3*v<=289413)
  (K3:100000<=LG)
  (RU:Geo t n₀ LG v E B)
  (LN:(20971520+690*v<=110*n₀+175*LG+85*(8*t+12*n₀+7*LG-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*LG):
  0< -2185188717273486268573+7315828824285554*t+18182471232618046*n₀+9089668039222666*LG-8466752675733204*v+400066194118570*E-522246919345165*z+521284080087470*r+139090180715706*F/\
  0< -2185216268825062111727+7315828365869947*t+18182503673106048*n₀+9089701049471226*LG-8466566365030626*v+399988047236492*E-522261410927410*z+520978987978680*r+138950242799700*F/\
  0< -2185263411688777459092+7315813874287702*t+18182537183147648*n₀+9089734559512826*LG-8466566365030626*v+400013048869092*E-522232395038270*z+520935464194180*r+138940229056800*F/\
  0< -4370377430846452886542+14631657636181497*t+36364942434443542*n₀+18179336063051716*LG-16933505337127710*v+800132387559580*E-1044493837805880*z+1042568159291820*r+278180361195792*F/\
  0< -4370432533949604572850+14631656719350283*t+36365007315419546*n₀+18179402083548836*LG-16933132715722554*v+799976093795424*E-1044522820970370*z+1041957975074240*r+277900485363780*F/\
  0< -4370526819677035267580+14631627736185793*t+36365074335502746*n₀+18179469103632036*LG-16933132715722554*v+800026097060624*E-1044464789192090*z+1041870927505240*r+277880457877980*F:=by
 obtain ⟨sp,alt⟩:=RU
 rcases alt with g|g|g|g<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
private theorem K6 (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5671550)
    (ht:0<=a.wf -5242874) (Sf:0<=a.n0) (TI:0<=a.n1) (hv:0<=a.n3)
    (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (DId:a.e1<=a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf -5242874)+12*a.n0+7*a.n1)
    (hzt:a.MW<=a.wf -5242874) (Gck:a.MW<=r+a.n0+a.n3+a.e2+a.e1+B)
    (EHz:(a.wf -5242874)+2*(a.n0+a.n1)<=531402)
    (BIj:1000*(a.wf -5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)
    (LN:20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf -5242874)+12*a.n0+7*a.n1 -2097176))
    (hEv:a.e2+3*a.n3<=289413)
    (K3:100000<=a.n1)
    (RU:Geo (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 B):
    SI.uxV a r:=by
  have B1V:=Z45Core.Iaz LL a
  refine ⟨?_,?_,?_⟩
  . change 1048575*((9322:ℤ)+1330)+a.MW*1330<=SI.unW a.AET+(1330:ℤ)*r
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . change 1048575*((9322:ℤ)+1330 -5)+a.MW*(1330 -1)<=SI.unW a.AET+(1330:ℤ)*r -a.wf
    rw [B1V];obtain ⟨sp,alt⟩:=RU;rcases alt with g | g | g | g<;>linarith
  . have all:=FXE (a.wf -5242874) a.n0 a.n1 a.n3 a.e2 a.MW r B a.e1 _hf DId Sf TI hv hE hr hb
      (by omega) hzt (by omega) EHz BIj hEv K3 RU LN hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq ci
    rcases hq with rfl | rfl<;>fin_cases ci
    . change 0<SI.uf6 1 5 0 a r;rw [Z45Core.Cpq AUM];linarith only [c0]
    . change 0<SI.uf6 1 42 0 a r;rw [Z45Core.Cpq AOc];linarith only [c1]
    . change 0<SI.uf6 1 42 37 a r;rw [Z45Core.Cpq ASA];linarith only [c2]
    . change 0<SI.uf6 2 10 0 a r;rw [Z45Core.Cpq Adk];linarith only [c3]
    . change 0<SI.uf6 2 84 0 a r;rw [Z45Core.Cpq AvG];linarith only [c4]
    . change 0<SI.uf6 2 84 74 a r;rw [Z45Core.Cpq Aqd];linarith only [c5]
def u3a (Kc Kl:I ->K) (q:ℕ) (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I):Prop:=
  SI.u3a Kc Kl q S P Az
theorem Dgp {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
    (height:UT q f.F<=42*q)
    (Sk:(f.WF -5242874)+2*(count f.k 0+count f.k 1)<=531402)
    (deriv:ujF.CLg f)
    (BdH:ucu.VF f+3*(three f).card<=289413)
    (A9d:(three f).card<=96471)
    (Axq:ujF.Geometry f)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
    (BAu:∀ t∈S,ACO<=(Az t).card)
    (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
    {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
    (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
    (R T:FractionRing K[X])
    (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
      (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
    (LN:20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+
      85*(8*((d.D.Mg:ℤ) -5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) -2097176))
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
    (ZU:1000000<S.card)
    (side:100000<=d.D.n1)
    (RU:∀ B:Finset (AlgebraicClosure K),
      (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i) ≠ x)/\
       ((d.D.gj 2).map ucP.ι).eval x=0/\ ((d.D.gj 0).map ucP.ι).eval x=0) ->
      Geo ((d.D.Mg:ℤ) -5242874) d.D.n0 d.D.n1 d.D.n3 (yY d.D) B.card):
    u3a Kc Kl q S P Az:=
  Z45Core.Dgp ASK (K7:=fun n=>100000<=n) K6 hq f ACs ALl height Sk deriv BdH A9d Axq
    S P Az native BAu O1 hz d low s mid clean R T normal LN den red ASX ZU (by exact_mod_cast side) RU
end
end ProximityPrize.SubmissionBinaryLower.uAQcHigh
end UnitZ45OuterExteriorJetCap1_6430

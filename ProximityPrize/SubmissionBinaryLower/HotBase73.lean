import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.ExcRows73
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
open udj (regular three interpolate)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
open uht
namespace uiv.Exc73
section
private theorem uow:
  PU 1048575 1860 12150 1861=
   ![1732591,2148412840,0,2252770919496580,3143178625427603245,0,0,0]:=
 AGC (by decide+kernel)
private theorem HDA:
  PU 1048575 1860 12150 12149=
   ![20873415,136220317120,0,142837200153715180,1164894354016824712525,0,0,0]:=AGB uow (by decide+kernel)
private theorem uox:
  PU 1048575 1860 12150 12150=
   ![20875275,136242914260,0,142860894948061810,1165182222073341920395,0,0,0]:=AG9 HDA (by decide+kernel)
private theorem uoy:
  AiE 1048575 1860 12150=
   (20875275,136242914260,142860894948061810,1165182222073341920395):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 1859 12145 1860=
   ![1730730,2144951380,0,2249141320807810,3136427571866491045,0,0,0]:=
 AGC (by decide+kernel)
private theorem HC9:
  PU 1048575 1859 12145 12144=
   ![20853828,136035324598,0,142643221647732058,1162831676265423597103,0,0,0]:=AGB uot (by decide+kernel)
private theorem uou:
  PU 1048575 1859 12145 12145=
   ![20855687,136057900294,0,142666893956438247,1163119152782351556319,0,0,0]:=AG9 HC9 (by decide+kernel)
private theorem uov:
  AiE 1048575 1859 12145=
   (20855687,136057900294,142666893956438247,1163119152782351556319):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*12149<=W) (r:q*12149<=T+1):
  (AUh 1048575 W 1860 q T 12149 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
    (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395):=by
 have ss:=ulF 1048575 W 1860 q T 12149 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*12144<=W-WF) (r:q*12144<=T-H+1):
  (AUh 1048575 (W-WF) 1859 q (T-H) 12144 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
    (((T:ℤ)-H+1)*142666893956438247-q*1163119152782351556319):=by
 have cs:=ulF 1048575 (W-WF) 1859 q (T-H) 12144 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
theorem ulu:
  Qc 0 1860=0/\Sv 0 1860=0:=
 ubt.O3 (by decide+kernel)
theorem ult:
  Qc 0 1859=0/\Sv 0 1859=0:=
 ubt.O3 (by decide+kernel)
theorem ulx:
  Qc 4072 1860=24881811918/\Sv 4072 1860=84250754381197:=
 ubt.O3 (by decide+kernel)
theorem ulw:
  Qc 4071 1859=24857656814/\Sv 4071 1859=84143011667275:=
 ubt.O3 (by decide+kernel)
theorem ulv:
  Qc 4070 1859=24844245635/\Sv 4070 1859=84081389938975:=
 ubt.O3 (by decide+kernel)
theorem ulz:
  Qc 4426 1860=29866719381/\Sv 4426 1860=108046466448435:=
 ubt.O3 (by decide+kernel)
theorem uly:
  Qc 4424 1859=29824169840/\Sv 4424 1859=107841941311865:=
 ubt.O3 (by decide+kernel)
theorem ul1:
  Qc 4772 1860=35189586668/\Sv 4772 1860=135290846202097:=
 ubt.O3 (by decide+kernel)
theorem ul0:
  Qc 4769 1859=35125913525/\Sv 4769 1859=134963408792535:=
 ubt.O3 (by decide+kernel)
end
section
noncomputable def uhu {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476660
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (L:ℕ):ℕ:=
 8144*A48+708*(regular f).card+708*(uhu f).card+5580*L+1400*(three f).card+11378*(U).card-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4072)
 else if f.k i=2 then 4426
 else 4772
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 354 else if i∈uhu f then 354 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 1860:ℤ)*(T+1)-q*Sv m 1860 -
  ((Qc (m-k) 1859:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 1859)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0+
 (LG:ℤ)*uc6 q T H 4072 1+
 (nX:ℤ)*uc6 q T H 4426 2+
 (ABk:ℤ)*uc6 q T H 4426 2+
 (Lc:ℤ)*uc6 q T H 4772 3+
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4072 1)
theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (US:∀ i,f.k i<=3):
  let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (jQ f U i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f U i) (f.k i)=
   (if i∈s0 then uc6 q T H 0 0 else 0)+
   (if i∈s1 then uc6 q T H 4072 1 else 0)+
   (if i∈s2e then uc6 q T H 4426 2 else 0)+
   (if i∈s2r then uc6 q T H 4426 2 else 0)+
   (if i∈s3 then uc6 q T H 4772 3 else 0)+
   (if i∈U then uc6 q T H 0 1-uc6 q T H 4072 1 else 0):=by
  intro i
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  .have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ,hj]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<=Az.card) (ACC:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L<∑ i:I,if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 6862 (9761) (i∈U) else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (708:ℤ) else 0)+
    (if i∈uhu f then (708:ℤ) else 0)+
    (if i∈three f then (1400:ℤ) else 0)+
    (if i∈Az then (8144:ℤ)+(if f.k i=0 then 5580 else 0) else 0)+
    (if i∈U then (11378:ℤ) else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  .have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,uhu,jQ,ub7.A6W,hj]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
  .have n3:i ∉ three f:=fun h3=>hA (ACC h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,uhu,hj]<;>split_ifs<;>simp
 have ACa:((∑ i:I,if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
   708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+1400*((three f).card:ℤ)+8144*(Az.card:ℤ)+
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+11378*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[ACa]
 unfold ufJ A48 at*
 omega
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=19589/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q)/\
  Vi Q wY<=24500000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=437000000)
def FDi (q:ℕ):AQc:=
 ⟨true,1586,10248356911,153,89,427996,17149139338,(if q=1 then 27395399097 else 46217323830),0,0⟩
open ucb
theorem EaW {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (4580000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (4579999999900000000*q):=
  AaN.lineOrder Q 4072 19589 (260092400*q) 24500000000 437000000
   (FDi q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=AsM z (Finset.mem_sdiff.mp hz).1
    have ha:A48<=ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
end
section
def AsB (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*23546953*((T:ℤ)+15584*H+1)+
 (dt:ℤ)*57490164*((T:ℤ)+1860*H+1)+
 ((dt:ℤ)*930^2+(M:ℤ)*(10691^2-930^2))*((T:ℤ)+21449*H+1)
def A9A (q o d:ℕ):ℤ:=
 (q:ℤ)*(429182588501054740*o+32958895297218000*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
  (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
  (((T:ℤ)-H+1)*142666893956438247-q*1163119152782351556319)) -
 2*(uhE q T H n₀ LG Lc ABk nX M+
  (ABk:ℤ)*(AEF 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1)+
  nX*(1567512*((T:ℤ)+1)+20614769389*H)+AsB q H n₀ M dt)-A9A q o d
end
section
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ} (bl:β<=1) (AD1:β=0->p.AD1=true):
  (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*UT q f.F) 6862 9761):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)*(260000000*q+1860*UT q f.F+1)
   <=AsB q (UT q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=UT q f.F
 let T:=260000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
 have Kw:(Fintype.card (ub7.Fixed.upc p.AD1 1860 12149 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)<=57490164*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  .rw[AD1 rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.LqX _ _ le]
   omega
  cases p.AD1 with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.Cx7 1860 12149 t.natDegree) by rfl,
    ub7.Fixed.PfC]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.LqX _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right Kw
  (show (0:ℤ)<=260000000*q+1860*UT q f.F+1 by positivity)
 unfold ub7.Bcg.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,HUA,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold AsB count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=930^2*((260000000:ℤ)*q+21449*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6862*(6862+1)/2:ℕ)=23546953 by decide,show (1860/2:ℕ)=930 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def BCd (U:Finset I) (L dt B:ℕ):=ufJ f U L+7440*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=BCd f U L dt B+1860*(f.WF-1048574)
end
end
open ub7.u3ZH
section
def uky (q H e β:ℕ):ℤ:=
 (147593790+3459600*(β:ℤ))*e*(260000000*q+1860*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1180524*dt+3163056*M)*(260000000*q+1860*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d e β:ℕ):ℤ:=
 ueB q (W+9300*e) WF H n₀ LG Lc ABk nX M dt o d
    +2*ula q H M dt β-uky q H e β
def ugR (t n₀ LG Lc L M dt B o d e β E:ℕ):Prop:=
 31931271261416+118866745*Lc+7915078255*o+607835086*d<
 100000000*t+133911500*n₀+128611622*LG+524087515*L+208910870*M+139072641*dt+93922*B+3650301*E+
  (if β=0 then 165690299*e+11321572*dt+30334637*M else 149096615*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<=H) (hi:H<=42*q)
  (p0:0<uhF q W WF (5*q) n₀ LG Lc ABk nX M dt o d e β)
  (p1:0<uhF q W WF (42*q) n₀ LG Lc ABk nX M dt o d e β):
  0<uhF q W WF H n₀ LG Lc ABk nX M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ LG Lc ABk nX M dt o d e β=
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ LG Lc ABk nX M dt o d e β+
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ LG Lc ABk nX M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 AsB
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ LG Lc ABk nX M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 1 (8144*A48-1+708*(ABk:ℤ)+708*nX+5580*L+1400*Lc+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7A
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 1 (8144*A48-1+708*(ABk:ℤ)+708*nX+5580*L+1400*Lc+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
theorem u7D
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 2 (8144*A48-1+708*(ABk:ℤ)+708*nX+5580*L+1400*Lc+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7C
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 2 (8144*A48-1+708*(ABk:ℤ)+708*nX+5580*L+1400*Lc+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
def Cwy (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*UT q f.F) 6862 9761):ℤ)
   +ula q (UT q f.F) U.card t.natDegree β<=
   AsB q (UT q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (ACs:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F)
  (nX:ℕ) (cnt:nX=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nX=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nX):
  0<uhF q ((ufJ f U L+7440*dt+B:ℕ):ℤ) f.WF (UT q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nX U.card dt o d e β:=by
 have W:((ufJ f U L+7440*dt+B:ℕ):ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*nX+5580*L+
   1400*(count f.k 3:ℤ)+11378*U.card+7440*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 .rcases hq with rfl|rfl
  .exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 .rcases hq with rfl|rfl
  .exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX

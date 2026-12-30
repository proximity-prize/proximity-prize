import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.ExcRows73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
section
private theorem uow:
  affineMoments 1048575 1860 12150 1861 =
   ![1732591,2148412840,0,2252770919496580,3143178625427603245,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAe5:
  affineMoments 1048575 1860 12150 12149 =
   ![20873415,136220317120,0,142837200153715180,1164894354016824712525,0,0,0]:=by
 apply udB 1048575 1860 12150 1861 5144 0 1860 0 1861 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  affineMoments 1048575 1860 12150 12150 =
   ![20875275,136242914260,0,142860894948061810,1165182222073341920395,0,0,0]:=by
 rw[show (12150:ℕ)=12149+1 by decide,momentsNext,uAe5]
 decide +kernel
private theorem uoy:
  moments 1048575 1860 12150 =
   (20875275,136242914260,142860894948061810,1165182222073341920395):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 1859 12145 1860 =
   ![1730730,2144951380,0,2249141320807810,3136427571866491045,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAe4:
  affineMoments 1048575 1859 12145 12144 =
   ![20853828,136035324598,0,142643221647732058,1162831676265423597103,0,0,0]:=by
 apply udB 1048575 1859 12145 1860 5142 0 1859 0 1860 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  affineMoments 1048575 1859 12145 12145 =
   ![20855687,136057900294,0,142666893956438247,1163119152782351556319,0,0,0]:=by
 rw[show (12145:ℕ)=12144+1 by decide,momentsNext,uAe4]
 decide +kernel
private theorem uov:
  moments 1048575 1859 12145 =
   (20855687,136057900294,142666893956438247,1163119152782351556319):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*12149≤ W) (r:q*12149≤ T+1):
  (linearDimension 1048575 W 1860 q T 12149 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
    (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395):=by
 have ss:=ulF 1048575 W 1860 q T 12149 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*12144≤ W-WF) (r:q*12144≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1859 q (T-H) 12144 2:ℤ) =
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
  rankKerD 0 1860=0∧localMoment 0 1860=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ult:
  rankKerD 0 1859=0∧localMoment 0 1859=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulx:
  rankKerD 4072 1860=24881811918∧localMoment 4072 1860=84250754381197:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulw:
  rankKerD 4071 1859=24857656814∧localMoment 4071 1859=84143011667275:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulv:
  rankKerD 4070 1859=24844245635∧localMoment 4070 1859=84081389938975:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulz:
  rankKerD 4426 1860=29866719381∧localMoment 4426 1860=108046466448435:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uly:
  rankKerD 4424 1859=29824169840∧localMoment 4424 1859=107841941311865:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul1:
  rankKerD 4772 1860=35189586668∧localMoment 4772 1860=135290846202097:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul0:
  rankKerD 4769 1859=35125913525∧localMoment 4769 1859=134963408792535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
noncomputable def uhu {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2∧i ∉ regular f
def A48:ℕ:=1476660
noncomputable def ufJ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 8144*A48+708*(regular f).card+708*(uhu f).card+5580*L+1400*(three f).card+11378*(U).card-1
noncomputable def ucC {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4072)
 else if f.k i=2 then 4426
 else 4772
noncomputable def ufg {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 354 else if i∈uhu f then 354 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 1860:ℤ)*(T+1)-q*localMoment m 1860 -
  ((rankKerD (m-k) 1859:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1859)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 4072 1 +
 (nₑ:ℤ)*uc6 q T H 4426 2 +
 (nᵣ:ℤ)*uc6 q T H 4426 2 +
 (n₃:ℤ)*uc6 q T H 4772 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4072 1)
theorem un7 {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f U i) (f.k i) =
   (if i∈s0 then uc6 q T H 0 0 else 0) +
   (if i∈s1 then uc6 q T H 4072 1 else 0) +
   (if i∈s2e then uc6 q T H 4426 2 else 0) +
   (if i∈s2r then uc6 q T H 4426 2 else 0) +
   (if i∈s3 then uc6 q T H 4772 3 else 0) +
   (if i∈U then uc6 q T H 0 1-uc6 q T H 4072 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5618568)
  (L:ℕ) (Az:Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many:A48≤ Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (708:ℤ) else 0) +
    (if i∈uhu f then (708:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (8144:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (11378:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,uhu,hj]<;>split_ifs<;>simp
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+1400*((three f).card:ℤ)+8144*(Az.card:ℤ) +
   5580*((Az.filter fun i=> f.k i=0).card:ℤ)+11378*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold ufJ A48 at *
 omega
def uj2 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤19589 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤260092400*q) ∧
  ubm Q wY≤24500000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4072:ℤ)*((Az z).card-(A48:ℤ))≤437000000)
def gateWitness (q:ℕ):CapWitness:=
 ⟨true,1423,10248356911,153,97,427988,14621692393,(if q=1 then 24867952152 else 42426153413),0,0⟩
open ucb
theorem pay47 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 4072 19589 (260092400*q) 24500000000 437000000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48≤ ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 4579999999900000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*23546953*((T:ℤ)+15584*H+1)+
 (dt:ℤ)*57490164*((T:ℤ)+1860*H+1)+
 ((dt:ℤ)*930^2+(M:ℤ)*(10691^2-930^2))*((T:ℤ)+21449*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(429182588501054740*o+32958895297218000*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
  (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
  (((T:ℤ)-H+1)*142666893956438247-q*1163119152782351556319)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
  nₑ*(1567512*((T:ℤ)+1)+20614769389*H)+slot q H n₀ M dt)-graphBill q o d
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
  (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)*(260000000*q+1860*mixed q f.F+1)
   ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree≤ t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 1860 12149 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)≤57490164*t.natDegree:=by
  rcases (show β=0∨β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.uAWSH _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.Col50 1860 12149 t.natDegree) by rfl,
    ub7.Fixed.uAr3H]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.uAWSH _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)≤260000000*q+1860*mixed q f.F+1 by positivity)
 unfold ub7.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)≤ t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)≤930^2*((260000000:ℤ)*q+21449*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6862*(6862+1)/2:ℕ)=23546953 by decide,show (1860/2:ℕ)=930 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I) (L dt B:ℕ):=ufJ f U L+7440*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +1860*(f.WF-1048574)
end
end
open ub7.u3ZH
section
def uky (q H e β:ℕ):ℤ:=
 (147593790+3459600*(β:ℤ))*e*(260000000*q+1860*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1180524*dt+3163056*M)*(260000000*q+1860*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+9300*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 31931270901936+118866745*n₃+7915078255*o+607835086*d <
 100000000*t+133911500*n₀+128611622*n₁+524087515*L+208910870*M+139072641*dt+93922*B+3650301*E+
  (if β=0 then 165690299*e+11321572*dt+30334637*M else 149096615*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q≤ H) (hi:H≤42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ)-5*q:=by omega
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 1 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 1 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 2 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 2 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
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
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)
   + ula q (mixed q f.F) U.card t.natDegree β ≤
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β≤1)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F)
  (nₑ:ℕ) (cnt:nₑ=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nₑ):
  0< uhF q ((ufJ f U L+7440*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+7440*dt+B:ℕ):ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*nₑ+5580*L+
   1400*(count f.k 3:ℤ)+11378*U.card+7440*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX

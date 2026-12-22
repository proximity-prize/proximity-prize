import ProximityPrize.SubmissionBinaryLower.FlexRow60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48
section
def A48:ℕ:=1478101
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 9176*A48+352*(regular f).card+6224*L+2300*(three f).card+10346*(U).card-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4588)
 else if f.k i=2 then (if i∈regular f then 4764 else 4588)
 else 5738
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 176 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2072:ℤ)*(T+1)-q*localMoment m 2072 -
  ((rankKerD (m-k) 2071:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2071)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 0 0 +
 (n₁:ℤ)*gate2LocalCost q T H 4588 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 4588 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 4764 2 +
 (n₃:ℤ)*gate2LocalCost q T H 5738 3 +
 (M:ℤ)*(gate2LocalCost q T H 0 1-gate2LocalCost q T H 4588 1)
theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 0 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 4588 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 4588 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 4764 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 5738 3 else 0) +
   (if i∈U then gate2LocalCost q T H 0 1-gate2LocalCost q T H 4588 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5578391)
  (L:ℕ) (Az:Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many:A48≤ Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  gate2Weight f U L < ∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (352:ℤ) else 0) +
    (if i∈three f then (2300:ℤ) else 0) +
    (if i∈Az then (9176:ℤ)+(if f.k i=0 then 6224 else 0) else 0) +
    (if i∈U then (10346:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss,hj]
 have hsum:((∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
   352*((regular f).card:ℤ)+2300*((three f).card:ℤ)+9176*(Az.card:ℤ) +
   6224*((Az.filter fun i=> f.k i=0).card:ℤ)+10346*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold gate2Weight A48 at *
 omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤21825 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤412087024*q) ∧
  weightedSupportDegree Q wY≤23310000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4588:ℤ)*((Az z).card-(A48:ℤ))≤185000000)
def gateWitness (q:ℕ):CapWitness:=
 ⟨true,863,(if q=1 then 7206908439 else 5424836534),(if q=1 then 207 else 275),(if q=1 then 154 else 162),(if q=1 then 429372 else 429364),8831395653,(if q=1 then 7245445000 else 10868369998),0,0⟩
open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (3650000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (3649999999900000000*q):=
  SliceTicket.lineOrder Q 4588 21825 (412087024*q) 23310000000 185000000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48≤ B6407HybridP64.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 3649999999900000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private theorem g2_src_early:
  affineMoments 1048575 2072 13538 2073 =
   ![2149701,2969453648,0,3113693374224776,4839457926888858098,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_long:
  affineMoments 1048575 2072 13538 13537 =
   ![25908841,188397664644,0,197549055110824788,1795158605351198347050,0,0,0]:=by
 apply extendPairReceipt 1048575 2072 13538 2073 5732 0 2072 0 2073 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 2072 13538 13538 =
   ![25910913,188425713308,0,197578466236533032,1795556743759910846078,0,0,0]:=by
 rw[show (13538:ℕ)=13537+1 by decide,momentsNext,g2_src_long]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 2072 13538 =
   (25910913,188425713308,197578466236533032,1795556743759910846078):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 2071 13533 2072 =
   ![2147628,2965158392,0,3109189478312204,4830125854558008914,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_long:
  affineMoments 1048575 2071 13533 13532 =
   ![25887018,188168012342,0,197308247482728524,1792305423830972974604,0,0,0]:=by
 apply extendPairReceipt 1048575 2071 13533 2072 5730 0 2071 0 2072 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 2071 13533 13533 =
   ![25889089,188196037114,0,197337633555884939,1792703076172925582384,0,0,0]:=by
 rw[show (13533:ℕ)=13532+1 by decide,momentsNext,g2_cof_long]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 2071 13533 =
   (25889089,188196037114,197337633555884939,1792703076172925582384):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*13537≤ W) (r:q*13537≤ T+1):
  (linearDimension 1048575 W 2072 q T 13537 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*25910913-q*188425713308) -
    (((T:ℤ)+1)*197578466236533032-q*1795556743759910846078):=by
 have ss:=dimension_eq_moments 1048575 W 2072 q T 13537 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*13532≤ W-WF) (r:q*13532≤ T-H+1):
  (linearDimension 1048575 (W-WF) 2071 q (T-H) 13532 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*25889089-q*188196037114) -
    (((T:ℤ)-H+1)*197337633555884939-q*1792703076172925582384):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 2071 q (T-H) 13532 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=412000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17472*H+1)+
 (dt:ℤ)*71354068*((T:ℤ)+2072*H+1)+
 ((dt:ℤ)*1036^2+(M:ℤ)*(10797^2-1036^2))*((T:ℤ)+23897*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(369633398007720680*o+44312276862080000*d)
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=412000000*q
 ((W+1)*(((T:ℤ)+1)*25910913-q*188425713308) -
  (((T:ℤ)+1)*197578466236533032-q*1795556743759910846078)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*25889089-q*188196037114) -
  (((T:ℤ)-H+1)*197337633555884939-q*1792703076172925582384)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4764 2072 176 13537:ℤ)*((T:ℤ)+2072*H+1) +
  slot q H n₀ M dt)-graphBill q o d
def Pressure (t n₀ n₁ n₃ L M dt B o d:ℕ):Prop:=
 30417500000000+120076100*n₃+3466500000*o+415500000*d <
 100000000*t+136862000*n₀+130236400*n₁+524674280*L+213850000*M+139074000*dt+84298*B
end
section
theorem local_0_2072:
  rankKerD 0 2072=0∧localMoment 0 2072=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_0_2071:
  rankKerD 0 2071=0∧localMoment 0 2071=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4588_2072:
  rankKerD 4588 2072=35264365002∧localMoment 4588 2072=134213233239254:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4587_2071:
  rankKerD 4587 2071=35233808922∧localMoment 4587 2071=134060166925158:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4586_2071:
  rankKerD 4586 2071=35216950537∧localMoment 4586 2071=133973012706176:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4764_2072:
  rankKerD 4764 2072=38297982754∧localMoment 4764 2072=150166431404422:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4762_2071:
  rankKerD 4762 2071=38247828497∧localMoment 4762 2071=149904877685008:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5738_2072:
  rankKerD 5738 2072=57407706427∧localMoment 5738 2072=261806237276204:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5735_2071:
  rankKerD 5735 2071=57319651120∧localMoment 5735 2071=261269784301790:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
abbrev Data (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]):=
 Pole48.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
theorem charge50 (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
  (Fintype.card (p.Charge 2072 13537 (412000000*q+2072*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1460000*t.natDegree+3750000*U.card)*(412000000*q+2072*mixed q f.F+1)
   ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=412000000*q
 have le:p.E.natDegree≤ t.natDegree:=by omega
 have cap:(Fintype.card (Pole48.Fixed.DuoRows50 p.tight 2072 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1460000*t.natDegree+3750000*U.card)≤71354068*t.natDegree:=by
  rcases (show β=0∨β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2072 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2072 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 false 2072 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Col50 2072 13537 t.natDegree) by rfl,
    Pole48.Fixed.col_count]
   omega
  | true=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2072 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2072 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)≤412000000*q+2072*mixed q f.F+1 by positivity)
 unfold Pole48.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,Pole48.Mandatory.count,
  Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)≤ t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)≤1036^2*((412000000:ℤ)*q+23897*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2072/2:ℕ)=1036 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I) (L dt B:ℕ):=gate2Weight f U L+8288*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2072*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card
theorem part (kcap:∀i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 exact hpart
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor (kcap:∀i,f.k i≤3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3∧(high f).card≤2097152:=by
 refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
theorem high_ord (U:Finset I) (i:I) (hi:i∈high f):
  15392≤ resultantOrder (gate2Depth f U i) (f.k i) 2072:=by
 have h:f.k i=2:=(Finset.mem_filter.mp hi).2
 simp[gate2Depth,resultantOrder,h]
 split_ifs<;>decide
def Toll (dt B:ℕ):Prop:=
 2072*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8288*dt+B ≤
  2072*(240003+2*count f.k 3)+185000000
theorem toll (wfLo:5242874≤ f.WF) (kcap:∀i,f.k i≤3) (dt B:ℕ) (tl:Toll f dt B)
  (Az:Finset I) (many:A48≤ Az.card) (forced:three f⊆Az):
  2072*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8288*dt+B≤185000000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have cnt (i:ℕ):a i≤ count f.k i:=Finset.card_le_card fun j hj=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
 have a3:count f.k 3≤ a 3:=Finset.card_le_card fun i hi=>
  Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
 have x3:(Az.filter fun j=>3≤ f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (kcap j) h,fun h=>h.ge⟩
 have hpart:a 0+a 1+a 2+a 3=Az.card:=by
  have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=kcap i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[x3]
 have h0:=cnt 0
 have h1:=cnt 1
 unfold Toll at tl
 unfold A48 at many
 unfold a at h0 h1 a3 hpart ⊢
 rw[show wY-1=1048574 by decide]
 omega

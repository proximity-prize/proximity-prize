import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false

set_option linter.all false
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48.Exc73
section
noncomputable def missed73 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2∧i ∉ regular f
def A48:ℕ:=1477060
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+392*(missed73 f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then 4765
 else 5669
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 196 else if i∈missed73 f then 196 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*localMoment m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2199)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 0 0 +
 (n₁:ℤ)*gate2LocalCost q T H 4569 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 4765 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 4765 2 +
 (n₃:ℤ)*gate2LocalCost q T H 5669 3 +
 (M:ℤ)*(gate2LocalCost q T H 0 1-gate2LocalCost q T H 4569 1)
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
   (if i∈s1 then gate2LocalCost q T H 4569 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 4765 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 4765 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 5669 3 else 0) +
   (if i∈U then gate2LocalCost q T H 0 1-gate2LocalCost q T H 4569 1 else 0):=by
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
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5607050)
  (L:ℕ) (Az:Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many:A48≤ Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  gate2Weight f U L < ∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈missed73 f then (392:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,missed73,gate2Depth,Pole48.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,missed73,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,missed73,gate2Depth,Pole48.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,missed73,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,missed73,gate2Depth,Pole48.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss,missed73,hj]<;>split_ifs<;>simp
 have hsum:((∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+392*((missed73 f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=> f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold gate2Weight A48 at *
 omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤22337 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤260092400*q) ∧
  weightedSupportDegree Q wY≤24500000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))≤390000000)
def gateWitness (q:ℕ):CapWitness:=
 ⟨true,1500,15000000000,128,128,428357,16000000000,80000000000,0,0⟩
open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 4569 22337 (260092400*q) 24500000000 390000000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48≤ B6407HybridP64.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 4281999999900000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(626239996725310080*o+39473659046448000*d)
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  nₑ*(939232*((T:ℤ)+1)+12070166766*H)+slot q H n₀ M dt)-graphBill q o d

end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem charge50 (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*mixed q f.F+1)
   ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree≤ t.natDegree:=by omega
 have cap:(Fintype.card (Pole48.Fixed.DuoRows50 p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)≤76761722*t.natDegree:=by
  rcases (show β=0∨β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Col50 2200 13537 t.natDegree) by rfl,
    Pole48.Fixed.col_count]
   omega
  | true=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)≤260000000*q+2200*mixed q f.F+1 by positivity)
 unfold Pole48.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,Pole48.Mandatory.count,
  Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)≤ t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)≤1100^2*((260000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I) (L dt B:ℕ):=gate2Weight f U L+8800*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2200*(f.WF-1048574)
end
end
open Pole48.Infinity51
section
def tester51 (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(260000000*q+2200*H+1)
def taper51 (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(260000000*q+2200*H+1)
def margin51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 gate2ExactMargin q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*taper51 q H M dt β-tester51 q H e β
def Pressure51 (t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 31549431071574+120384519*n₃+8807519647*o+555162605*d <
 100000000*t+138041932*n₀+129266907*n₁+511442709*L+217246502*M+148387888*dt+81674*B+2298235*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
theorem interpolate51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q≤ H) (hi:H≤42*q)
  (p0:0 < margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold margin51 gate2ExactMargin taper51 tester51 gate2GroupedCost gate2LocalCost slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ)-5*q:=by omega
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem ep51_1_5
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < margin51 1 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>omega
theorem ep51_1_42
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < margin51 1 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>omega
end
section
theorem ep51_2_5
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < margin51 2 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>omega
theorem ep51_2_42
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < margin51 2 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>omega
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)
   + taper51 q (mixed q f.F) U.card t.natDegree β ≤
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem positive51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β≤1)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F)
  (nₑ:ℕ) (cnt:nₑ=(missed73 f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nₑ):
  0< margin51 q ((gate2Weight f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((gate2Weight f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*nₑ+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold gate2Weight A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply interpolate51 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact ep51_1_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact ep51_2_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact ep51_1_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact ep51_2_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass

end
end Motion48.Exc73
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

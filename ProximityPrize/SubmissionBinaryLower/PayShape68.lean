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
set_option maxRecDepth 13000
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion68
open Pole48.Infinity68
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
private theorem finalize51 {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
  (h1:u≤2*x) (h2:2*y≤ v) (h3:2*(cheap:ℤ)≤ ct) (h4:(paid:ℤ)+discount≤ dt)
  (h5:2*(tests:ℤ)≤ cost)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem tester_cap (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (470000000*q+2200*H)):ℤ)≤ tester51 q H e β:=by
 have t:=card_bound e (β*2200) (470000000*q+2200*H)
 zify at t
 unfold tester51
 linarith only[t]
theorem surplus51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5604747)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤382*322200+B+8800*t.natDegree∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=workload f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (gate2Depth f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2200 191 10789 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 10789 (T+2200*H) 6390 9761) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 10784) <
    Fintype.card (TotalSlots wY W 2200 q T 10789) +
     ∑ i,Fintype.card (Seeds (gate2Depth f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=workload f U L t.natDegree B+11000*e
  have hpos:=positive51 f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:382*1774952≤382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*10789≤ W∧1048575*10784≤ W-f.WF∧f.WF≤ W:=by
   unfold W workload gate2Weight A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*10789≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*10784≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f U i) 2200 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f U i-f.k i) 2199 q (T-H)):=by
   have hd:gate2Depth f U i≤7200:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(2200+2*gate2Depth f U i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2199+2*(gate2Depth f U i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f U i) 2200 q T hr1
   have b:=seeds_exact (gate2Depth f U i-f.k i) 2199 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 2200 q T 10789 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 2199 q (T-H) 10784 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f U r.val=3791:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2200 191 10789 (T+2200*H))) =
     (regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):=by
   exact fixed_tests_sum48 3791 2200 191 10789 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 10784 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
      slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d+
       tester51 q H e β-2*taper51 q H U.card t.natDegree β <
     (linearDimension wY W 2200 q T 10789 1:ℤ):=by
    rw[gate2_local_cost_grouped f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 10784 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2200 q T 10789 1:ℤ)
    rw[hse,hce]
    unfold margin51 gate2ExactMargin at hpos
    dsimp only[T,H,W,exceptional,workload] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[←hcast] at hlin
  exact finalize51 hlow hhigh cheap rule (tester_cap q H e β) hlin
end Motion68
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
section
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
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion68
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem cert51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5604747)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤382*322200+B+8800*t.natDegree∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,5580*L+B≤5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000≤ S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)≤231900000)
  (tr:t.natDegree≤5120) (eff:effective f U L t.natDegree B≤21805000000)
  (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 12990 gain):Gate2Certificate u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=surplus51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+2200*H+(10789+4*2200)*H< S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[←eval_linePow]
   exact p.force i hi z hz
  have edge:wY*(10789+4*2200)≤ W+2200*(f.WF-(wY-1)):=by
   have hRegLo:382*1774952≤382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   unfold W workload gate2Weight A48 wY
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=Pole48.capture68
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=10789) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f U) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 191) (regular f) 191
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) U S P t p room
   (by rw[BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
   (high f) (high_ord f U) mov rfl rfl rfl edge ready hsurp
  clear hsurp edge rule ready pass
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤470092400*q:=by
   intro j a
   have:T+2200*H≤470092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤24100000000:=by
   have h1:weightedSupportDegree Q wY+382*(regular f).card ≤
     W+2200*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   have hRegLo:382*1774952≤382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   have rg:1330000≤(regular f).card:=by omega
   change W+2200*(f.WF-1048574)≤21805000000 at eff
   omega
  have hRoot: ∀z∈S,z∉E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[eval_linePow];exact agree z hz i) (unitfit z hz) ?_
   have hload:=gate2_load f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
   unfold W workload
   have hl:=low z hz
   unfold gate2Weight A48 at hload ⊢
   omega
  have hWint:(W:ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+12322*U.card+8800*t.natDegree+B:=by
   unfold W workload gate2Weight A48
   omega
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))≤231900000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (7200:ℤ)+2200*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (12322:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=> unitfit z hz i hk hi (by rw[h,eval_zero]))
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold Pole48.bill resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    ·have h:=u1 i hj
     have nr:=notreg (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i hi=> hsite i hi)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=tl z hz
   rw[←hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at hintW
   rw[hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
   push_cast at hsumL ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card≤ count f.k 0:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have bb:=low z hz
   omega
  exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
end
section
open B6407NativeLabelAssembly
theorem pay51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5604747)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤382*322200+B+8800*t.natDegree∧B≤120000000)
  (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (Pole48.Count68.charged53 lite d) e β)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,5580*L+B≤5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000≤ S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)≤231900000)
  (tr:t.natDegree≤5120) (eff:effective f U L t.natDegree B≤21805000000)
  (mid:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)≤21980000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)≤22225000000+13028*13000)
  (mode:(o=0∧d=0∧gain=0)∨(o=1∧36≤ d∧d≤8690 ∧
    ∃g:Pole48.Graph K q d,g.S=S∧∃A:K[X],A≠0∧A.natDegree≤361873 ∧
     g.Passage A f.F BinaryIRSProfile.domain P t (Pole48.Count68.factor53 lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o (Pole48.Count68.charged53 lite d)) (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 12990 gain):
   Gate2Certificate u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (Pole48.Count68.charged53 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,Pole48.Count68.charged53]) (Pole48.travel_zero _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (Pole48.rows 2200 (Pole48.Count68.factor53 lite) 19589 q (Pole48.Count68.height (d+1)))≤ graphBill q 1 (Pole48.Count68.charged53 lite d):=by
  simp only[graphBill,Nat.cast_one,mul_one]
  exact Pole48.Count68.costRows60 lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000≤ effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload gate2Weight A48
  omega
 rw[←ge]
 exact Pole48.Count68.forcePad60 (Pole48.Count68.factor53 lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (B6407HybridP64.linePow_natDegree_le _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)

theorem pay71 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5604747)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤382*322200+B+8800*t.natDegree∧B≤120000000)
  (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (Pole48.Count68.charged53 lite d) e β)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,5580*L+B≤5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000≤ S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)≤231900000)
  (tr:t.natDegree≤5120) (eff:effective f U L t.natDegree B≤21805000000)
  (mid:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)≤21980000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)≤22225000000+13028*13000)
  (mode:(o=0∧d=0∧gain=0)∨(o=4∧36≤ d∧d≤8690 ∧
    ∃g:Pole48.Graph K q d,g.S=S∧∃A:K[X],A≠0∧A.natDegree≤361873 ∧
     g.Passage71 A f.F BinaryIRSProfile.domain P t (Pole48.Count68.factor53 lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o (Pole48.Count68.charged53 lite d)) (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 12990 gain):
   Gate2Certificate u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (Pole48.Count68.charged53 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,Pole48.Count68.charged53]) (Pole48.travel_zero _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (Pole48.rows 2200 (Pole48.Count68.factor53 lite) 19589 q (Pole48.Count68.height (d+1)) ⊕ Pole48.Graph.Tail71 q d)≤ graphBill q 4 (Pole48.Count68.charged53 lite d):=by
  have c:=Pole48.Count68.costRows60 lite q d hlo
  have fee:2*(310*(621*((q:ℤ)*(90000000000+470114800*d))))≤(q:ℤ)*(3*546015220487564996):=by
    have r:=mul_le_mul_of_nonneg_left (show 2*(310:ℤ)*621*(90000000000+470114800*d)≤3*546015220487564996 by omega) (Int.natCast_nonneg q)
    linarith only[r]
  rw[Fintype.card_sum]
  simp only[Pole48.Graph.Tail71,Fintype.card_prod,Fintype.card_fin,graphBill]
  push_cast
  linarith only[c,fee]
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000≤ effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload gate2Weight A48
  omega
 rw[←ge]
 exact Pole48.Count68.forcePad71 (Pole48.Count68.factor53 lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (B6407HybridP64.linePow_natDegree_le _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)

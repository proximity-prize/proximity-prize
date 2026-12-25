import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.sub (.add (.sub (.k 21877120799) (.mul 2400 (.add (.v 1) (.v 2)))) (.mul 800 (.v 3))) (.mul 600 (.v 4))) (.add (.mul 1048575 (.add (.k 16935) (.k 2800))) (.mul 2800 (.v 0)))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.add (.v 4) (.mul 3 (.v 3))) (.k 251999)
private noncomputable def fr7:FQ.R:=.le (.add (.mul 1000 (.v 5)) (.mul 1317 (.add (.v 1) (.v 2)))) (.add (.k 315000000) (.mul 1145 (.v 3)))
private noncomputable def fr8:FQ.R:=.le (.v 5) (.k 406126)
private noncomputable def fr9:FQ.R:=.le (.v 0) (.v 5)
private noncomputable def fr10:FQ.R:=.le (.add (.v 5) (.mul 2 (.add (.v 1) (.v 2)))) (.k 508140)
private noncomputable def fr11:FQ.R:=.lt (.add (.sub (.sub (.add (.add (.mul 1000000 (.v 5)) (.mul 2434298 (.v 1))) (.mul 1217079 (.v 2))) (.mul 1122903 (.v 3))) (.mul 74742 (.v 0))) (.mul 31034 (.v 4))) (.mul 289363 (.k 1000000))
private noncomputable def fr12:FQ.R:=.lt (.sub (.sub (.add (.sub (.k 21877120799) (.mul 2400 (.add (.v 1) (.v 2)))) (.mul 800 (.v 3))) (.mul 600 (.v 4))) (.add (.v 5) (.k 5242874))) (.add (.mul 1048575 (.sub (.add (.k 16935) (.k 2800)) (.k 5))) (.mul 2799 (.v 0)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[229,135240,135240,0,0,0,137400,520,121200,641200,0,0]⟩,⟨[fr12,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[229,135240,135240,0,0,0,137400,520,121200,640971,0,0]⟩]
private theorem frk0:FQ.allOk 6 frc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B64CrossE8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 60000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem sourcePrefix2801:affineMoments 1048575 2800 16935 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16935:affineMoments 1048575 2800 16935 16935 = ![43506468,397903198356,0,417231287148275100,4748323503966446547300,0,0,0]:=by
 apply extendPairReceipt 1048575 2800 16935 2801 7067 0 2800 0 2801 0 0 (by decide) _ _ sourcePrefix2801
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16936:affineMoments 1048575 2800 16935 16936 = ![43509268,397950616356,0,417281008473706500,4749165534612627306300,0,0,0]:=by
 rw[show (16936:ℕ)=16935+1 by decide,momentsNext,sourcePrefix16935]
 decide +kernel
theorem source_moments:affineMoments 1048575 2800 16935 19736 = ![47429268,467996442556,3660626200,490729303364037700,6063391177882026931400,70378769301640753100,67118496043200,5125791346200]:=by
 apply extendPairReceipt 1048575 2800 16935 16936 1400 1 2800 2 2798 2 (-2) (by decide) _ _ sourcePrefix16936
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2800:affineMoments 1048575 2799 16931 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16932:affineMoments 1048575 2799 16931 16932 = ![43483934,397621515110,0,416935921189924584,4744108680839879018910,0,0,0]:=by
 apply extendPairReceipt 1048575 2799 16931 2800 7066 0 2799 0 2800 0 0 (by decide) _ _ cofactorPrefix2800
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix19730:affineMoments 1048575 2799 16931 19730 = ![47401134,467600334510,3656706200,490313954432784384,6056758311031627095810,70286149356888803100,67030166686000,5118474013800]:=by
 apply extendPairReceipt 1048575 2799 16931 16932 1399 1 2798 2 2798 2 (-2) (by decide) _ _ cofactorPrefix16932
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2799 16931 19731 = ![47401134,467600334510,3656706200,490313954432784384,6056758311031627095810,70286149356888803100,67030166686000,5118474013800]:=by
 rw[show (19731:ℕ)=19730+1 by decide,momentsNext,cofactorPrefix19730]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2496,9657133302,200,69,428896,25922339939,(if q=1 then 35577376089 else 58194688345),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5700 28135 30178750599 662198200 q (228931374*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5700_2800:rankKerD 5700 2800=72310894050∧localMoment 5700 2800=348336909345000:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5699_2799:rankKerD 5699 2799=72262444050∧localMoment 5699 2799=348027893126900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5700_2799:rankKerD 5700 2799=72290439750∧localMoment 5700 2799=348209776641200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6600_2800:rankKerD 6600 2800=99785689500∧localMoment 6600 2800=539340137924700:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6598_2799:rankKerD 6598 2799=99690620299∧localMoment 6598 2799=538657155786702:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6900_2800:rankKerD 6900 2800=109952134650∧localMoment 6900 2800=615912584784600:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6898_2799:rankKerD 6898 2799=109850495749∧localMoment 6898 2799=615156914625602:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7300_2800:rankKerD 7300 2800=124291534850∧localMoment 7300 2800=728882588597800:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7297_2799:rankKerD 7297 2799=124143913447∧localMoment 7297 2799=727724812672108:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 900,((2800:ℤ)+2*i+1))=3330000:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 900,((2800:ℤ)+2*i+1)*(2*(i:ℤ)+19735+5*i+1))=77049223950:=by
 decide +kernel
/-- Thin exceptional sites use one fewer column of the residual fibre.
    Keep the old height allowance for both kinds of sites. -/
noncomputable def width65 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈thinTwos46 f then 1 else 2
private theorem thin_le65 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):thinTwos46 f ⊆ excTwo f:=by
 intro i hi
 obtain ⟨k,ex,_⟩:=mem_thinTwos46.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,ex⟩
theorem narrow_eq65 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):AlphaTerminalLog6430.narrowSites65 d.D=thinTwos46 f:=by
 ext i
 rw[mem_thinTwos46,AlphaTerminalLog6430.narrowSites65,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,d.slopeFibre i,d.oddStable i 3 (.inl rfl),d.oddStable i 5 (.inr rfl)]
theorem thin_count65 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
    ((thinTwos46 f).card:ℤ)≤(exceptionalCount f:ℤ):=by
 rw[← excTwo_card_eq]
 exact Int.ofNat_le.mpr (Finset.card_le_card (thin_le65 f))
private theorem tail_debt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows49 ↥(excTwo f) 2800 19735 T H (fun _=> 900)):ℤ) -
   Fintype.card (ExceptionalColumns49 ↥(excTwo f) 2800 19735 T H (fun _=> 900) (fun i=>width65 f i)) ≤
   (exceptionalCount f:ℤ)*(6660000*((T:ℤ)+1)+77049223950*H) -
    ((thinTwos46 f).card:ℤ)*3330000*((T:ℤ)+1):=by
 have single (db:ℕ) (one:ℤ) (hd:db=1∧one=1∨db=2∧one=0):
   (∑ i:Fin 900,(((testBox49 2800 19735 T H i.val).card:ℤ)-(auxBox49 2800 19735 T H db i.val).card)) ≤
    6660000*((T:ℤ)+1)+77049223950*H-3330000*(one*((T:ℤ)+1)):=by
  have hsum:(∑ i∈Finset.range 900,((2800:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(19735+5*(i:ℤ)+1)*H)) =
    6660000*((T:ℤ)+1)+77049223950*H:=by
   have hsplit:(∑ i∈Finset.range 900,((2800:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(19735+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 900,((2800:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 900,((2800:ℤ)+2*i+1)*(2*(i:ℤ)+19735+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← tail_col_sum,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:db≤19735+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2800:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  have nt:0≤((2800:ℤ)+2*(i:ℕ)+1)*((i:ℤ)*H):=by positivity
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> nlinarith only[nn,nt]
 have point (i:↥(excTwo f)):
    (∑ j:Fin 900,(((testBox49 2800 19735 T H j.val).card:ℤ)-(auxBox49 2800 19735 T H (width65 f i) j.val).card)) ≤
    6660000*((T:ℤ)+1)+77049223950*H-3330000*((if i.val∈thinTwos46 f then (1:ℤ) else 0)*((T:ℤ)+1)):=by
  apply single
  unfold width65
  split <;> simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
 have cnt:(∑ i:↥(excTwo f),if i.val∈thinTwos46 f then (1:ℤ) else 0)=((thinTwos46 f).card:ℤ):=by
  have eq:(excTwo f).filter (·∈thinTwos46 f)=thinTwos46 f:=
   (Finset.filter_mem_eq_inter).trans (Finset.inter_eq_right.mpr (thin_le65 f))
  rw[←Finset.attach_eq_univ]
  simpa only[←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one] using
   (Finset.sum_attach (excTwo f) (fun i=>if i∈thinTwos46 f then (1:ℤ) else 0))
 rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,cnt,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,excTwo_card_eq,nsmul_eq_mul] at all
 simp only[ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,
   Nat.cast_sum]
 simp only[Finset.sum_sub_distrib] at all
 linarith only[all]
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5700*A+1200*(regular f).card+1600*(three f).card+900*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5700+(if i∈regular f then 1200 else 0)+(if i∈three f then 1600 else 0)+(if i∈excTwo f then 900 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1200 else 0)+(if i∈excTwo f then 900 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (21877120799:ℤ)-2400*(n₀+n₁)+800*n₃-600*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2800:ℤ)*(T+1)-q*(localMoment m 2800) -
  ((rankKerD (m-k) 2799:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2799))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=228813774*q
 (W+1)*((T+1)*47429268-q*467996442556-h*3660626200) -
  (T+1)*490729303364037700+q*6063391177882026931400+h*70378769301640753100 -
  tau*((T+1)*3660626200-q*67118496043200-h*5125791346200)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=228813774*q
 (W-WF+2)*((T-H+1)*47401134-q*467600334510-h*3656706200) -
  (T-H+1)*490313954432784384+q*6056758311031627095810+h*70286149356888803100 -
  tau*((T-H+1)*3656706200-q*67030166686000-h*5118474013800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=228813774*q
 n₀*localCost q T H 5700 0 +
 n₁*localCost q T H 5700 1 +
 nₑ*localCost q T H 6600 2 +
 nᵣ*localCost q T H 6900 2 +
 n₃*localCost q T H 7300 3 +
 nᵣ*(feeRows 6900 2800 1200 16935)*((T:ℤ)+2800*H+1) +
 nₑ*(6660000*((T:ℤ)+1)+77049223950*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*(groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E-N*3330000*((228813774:ℤ)*q+1))
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N:ℤ):Prop:=
 1048575*(16935+2800)+2800*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(16935+2800-5)+2799*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤508140) (ec:E+3*n₃≤251999)
  (tight42:1000*t+1317*(n₀+n₁)≤315000000+1145*n₃) (upper:t≤406126) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<289363*1000000)
  (small:0≤N) (sub:N≤E)
  (row:286221*1000000≤1000000*t+2362291*n₀+1181049*n₁-1104039*n₃-82709*tau+141404*N):
  AffinePassH41 q t n₀ n₁ n₃ E tau N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  exact Int.not_lt.mp fun ζ=>FQ.f6 frk0 0 ⟨ζ,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,trivial⟩
 ·unfold affineWeight
  exact Int.not_lt.mp fun ζ=>FQ.f6 frk0 1 ⟨ζ,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved,trivial⟩
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_5700_2800.1,local_5700_2800.2,
    local_5699_2799.1,local_5699_2799.2,
    local_5700_2799.1,local_5700_2799.2,
    local_6600_2800.1,local_6600_2800.2,
    local_6598_2799.1,local_6598_2799.2,
    local_6900_2800.1,local_6900_2800.2,
    local_6898_2799.1,local_6898_2799.2,
    local_7300_2800.1,local_7300_2800.2,
    local_7297_2799.1,local_7297_2799.2] <;>
   linarith only[small,sub,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau N):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5700*1477540+1200*nr+1600*n₃+900*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5700*1477540+1200*nr+1600*n₃+900*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5700 else 0) +
    (if i∈regular f then 2*1200 else 0) +
    (if i∈three f then 2*1600 else 0) +
    (if i∈excTwo f then 2*900 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477540:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477540≤a)=>
  (by omega:2*(5700*1477540+1200*r+1600*t+900*e)-1 <
   a*(2*5700)+r*(2*1200)+t*(2*1600)+e*(2*900)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5700+r+t+e) k 2800≤l+2*r):
  (2*5700:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2800*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5649000) (h2:ne+3*nt≤251999)
  (h3:w+2*1200*nr≤2*(5700*1477540+1200*nr+1600*nt+900*ne)-1+2800*(wf-1048574)):
  w≤30178750599:=by
 have up : wf-1048574≤4600426 := Nat.sub_le_sub_right h1 1048574
 have top : w+2*1200*nr≤2*(5700*1477540+1200*nr+1600*nt+900*ne)+2800*4600426 :=
  h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left 2800 up))
 linarith only [top,h2,Nat.zero_le nt]
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5649000) (charge:(excTwo f).card+3*(three f).card≤251999)
  (wt:weightedSupportDegree Q wY+2*1200*(regular f).card≤weight f+2800*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤30178750599:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477540:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤251999)
  (wt:weightedSupportDegree Q wY+2*1200*(regular f).card≤weight f+2800*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2800≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2400 else 0))
  (gapHi:G_val f.WF f.k Az<74501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5700:ℤ)*((Az.card:ℤ)-(A:ℤ))≤662198200:=by
 classical
 have site (i:I):
   (11400:ℤ)+(if i∈three f then (3200:ℤ) else 0)+(if i∈excTwo f then (1800:ℤ) else 0)+2800*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1200 else 0) (if i∈three f then 1600 else 0)
   (if i∈excTwo f then 900 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2400*((regular f).card:ℤ) ≤
   2*(5700*1477540+1200*((regular f).card:ℤ)+1600*((three f).card:ℤ)+900*((excTwo f).card:ℤ))-1+2800*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5700*1477540+1200*(regular f).card+1600*(three f).card+900*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5700*1477540+1200*r+1600*t+900*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5700*1477540+1200*((regular f).card:ℤ)+1600*((three f).card:ℤ)+900*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477540:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤74500:=by omega
 have hEC:((excTwo f).card:ℤ)≤251999:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5700:ℤ)*((Az.card:ℤ)-(1477540:ℕ))≤(662198200:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5700 0 +
   (count f.k 1:ℤ)*localCost q T H 5700 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6600 2 +
   ((regular f).card:ℤ)*localCost q T H 6900 2 +
   (count f.k 3:ℤ)*localCost q T H 7300 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5700 0 else 0) +
   (if i∈s1 then localCost q T H 5700 1 else 0) +
   (if i∈s2e then localCost q T H 6600 2 else 0) +
   (if i∈s2r then localCost q T H 6900 2 else 0) +
   (if i∈s3 then localCost q T H 7300 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6900∧missDepth f i=1200:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=900:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤9400:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤228813774*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5649000):
  wf≤2*(5700*1477540+1200*r+1600*t+900*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16935+2800)+h*2800≤228813774*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16935+2800-5)+h*2799≤228813774*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9400):
  q*(2800+2*pd)≤228813774*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9400):
  q*(2799+2*(pd-k))≤228813774*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤228813774*q+2800*H):d≤228931374*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5649000) (n3:(three f).card≤84000)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<74501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=228813774*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤251999:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477540:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(16935+2800)+2800*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477540:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(16935+2800-5)+2799*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16935+2800)+h*2800≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(16935+2800-5)+h*2799≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2800 q T 16935 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2800 q T 16935 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2800 q T 16935 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2800 q T 16935 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2800 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2800+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2799+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2800 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2799 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6900 2800 1200 16935)*((T:ℤ)+2800*H+1) +
    (exceptionalCount f:ℤ)*(6660000*((T:ℤ)+1)+77049223950*H)-
    ((thinTwos46 f).card:ℤ)*3330000*((T:ℤ)+1)) <
   rectangleDimension 1048575 (weight f) 2800 q T 16935 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16935 (T+2800*H)):ℤ) =
   (feeRows 6900 2800 1200 16935:ℤ)*((T:ℤ)+2800*H+1):=by
  rw[B6402RegularSystem.card_tests 6900 2800 1200 16935 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16935 (T+2800*H)) +
    Fintype.card (ExceptionalRows49 ↥(excTwo f) 2800 19735 T H (fun _=> 900)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 16935 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(excTwo f) 2800 19735 T H (fun _=> 900) (fun i=>width65 f i)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let e:↥(excTwo f)→I:=Subtype.val
 have emem (i:↥(excTwo f)):e i∈excTwo f:=i.property
 have eonto (i:I) (hi:i∈excTwo f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(excTwo f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (width65 f (e i)) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  unfold width65
  split
  ·rename_i hi
   exact thin_fibre46 f le_rfl _ hi
  exact ⟨3,by decide,exc_tail f le_rfl (e i) (emem i)⟩
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2800 1200 16935 (T+2800*H))) +
    Fintype.card (ExceptionalRows49 ↥(excTwo f) 2800 19735 T H (fun _=> 900)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 16931 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 16935 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(excTwo f) 2800 19735 T H (fun _=> 900) (fun i=>width65 f i)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2800 1200 16935 (T+2800*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16935 (T+2800*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 16931 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16931 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1200:ℕ)=1200:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1200=missDepth f i)∨(∃ j,e j=i∧900=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared49
  (J:=16935) (JB:=19735) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1200 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1200) (fun _=> 900) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun i=>width65 f (e i)) (fun i=> by unfold width65;split <;> decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤228931374*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤251999:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤30178750599:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5700:ℤ)*((Az z).card-(A:ℤ))≤662198200:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5700 28135 (228931374*q) 30178750599 662198200
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.B64CrossE8

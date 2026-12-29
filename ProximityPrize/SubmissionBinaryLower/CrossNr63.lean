import ProximityPrize.SubmissionBinaryLower.CrossResidue64
import ProximityPrize.SubmissionBinaryLower.CrossMu63
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace uAQO
private theorem ufc0:affineMoments 1048575 2724 15444 2725=![3714175,6744941800,0,7072573975464100,0xc88c6561dfdb96f5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2724 15444 15445=![38369815,321574106560,0,0x4adf4a0b6cb124c,0xbdeb95fa982224c495,0,0,0]:=by
 apply udB 1048575 2724 15444 2725 6360 0 2724 0 2725 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2724 15444 18169=![42079903,382243321488,3370615856,0x58ff73d1209eaf6,0xf666af5170ae7c020c,0x33853d627e0f04daf,56647414121864,4591622841800]:=by
 apply udB 1048575 2724 15444 15445 1362 1 2723 2 2723 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2723 15440 2724=![3711450,6737518900,0,7064790511808050,0xc84112227aaa31ed,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2723 15440 15440=![38343476,321248266198,0,0x4acbde1eec2858a,0xbdaa8fc171d060ce57,0,0,0]:=by
 apply udB 1048575 2723 15440 2724 6358 0 2723 0 2724 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2723 15440 15441=![38346199,321290309318,0,0x4ace5fa5b087207,0xbdb402027409a80167,0,0,0]:=by
 rw[show (15441:ℕ)=15440+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 2723 15440 18163=![42053563,381898912523,3366903045,0x58eaec8f1a55afa,0xf61cd41c0d0e6872ce,0x33732edbd2d1eb177,56569860920247,4584877905447]:=by
 apply udB 1048575 2723 15440 15441 1361 1 2723 2 2721 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2723 15440 18164=![42053564,381898930686,3366905768,0x58eaecd60d50964,0xf61cd556a9a25bfd6c,0x337331ce7d54ae2f5,56569910378096,4584885320176]:=by
 rw[show (18164:ℕ)=18163+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem uA5W:rankKerD 5245 2724=58867557315/\localMoment 5245 2724=0xf07646a25587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5V:rankKerD 5245 2723=58850620699/\localMoment 5245 2723=0xf05f17a32c1f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5X:rankKerD 5246 2724=58892431319/\localMoment 5246 2724=0xf0992f6bfc97:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5U:rankKerD 5244 2723=58825759910/\localMoment 5244 2723=0xf03c35892215:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6j:rankKerD 6471 2724=93454876544/\localMoment 6471 2724=494480342921795:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6i:rankKerD 6469 2723=93363842335/\localMoment 6469 2723=493840276436255:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6n:rankKerD 6506 2724=94562525429/\localMoment 6506 2724=502509714307355:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6m:rankKerD 6503 2723=94439032478/\localMoment 6503 2723=501631366074755:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,887,10069591837,180,146,428019,9117205543,(if q=1 then 19184700228 else 33811900278),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5245 26340 28320847799 232112999 q (651007264*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨5245,2724,1226,1261,1,15444,650892856,28320847799,232112999,5936200000000000000,182532080079,5450,49510525⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
abbrev excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):=Plan.excTwo f
abbrev weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):=plan.weight f
abbrev primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):=plan.primaryDepth f i
abbrev missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):=plan.missDepth f i
abbrev affineWeight:=plan.affineWeight
abbrev localCost:=plan.localCost
abbrev sourcePart:=plan.sourcePart
abbrev cofactorPart:=plan.cofactorPart
abbrev groupedDebt:=plan.groupedDebt
abbrev rawMargin:=plan.rawMargin
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 plan.Pass q t n₀ n₁ n₃ E tau\/
 uAQe.udx q t n₀ n₁ n₃ E tau\/uAQM.plan.Pass q t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:28974574794916<100000000*t+236443205*n₀+118208729*n₁-112365360*n₃-8822649*tau+10746*E):
 udx q t n₀ n₁ n₃ E tau:=by
 left
 have hn:0<=t:=hz.trans ht
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> linarith only[ec,tight42,ht,hn0,hn1,hv]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    uA5W.1,uA5W.2,uA5V.1,uA5V.2,uA5X.1,uA5X.2,uA5U.1,uA5U.2,uA6j.1,uA6j.2,uA6i.1,uA6i.2,uA6n.1,uA6n.2,uA6m.1,uA6m.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:289755*1000000<=1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases a:28974574794916<100000000*t+236443205*n₀+118208729*n₁-112365360*n₃-8822649*tau+10746*E
 ·exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht a
 by_cases b:28875233978192<100000000*t+234047879*n₀+117010894*n₁-111305912*n₃-9053546*tau+10555*E
 ·exact Or.inr (Or.inl (uAQe.wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht b))
 right;right
 have w:uAQM.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [uAQM.plan]
  constructor <;> norm_num <;> linarith only[ec,ht,hn0,row,a,b]
 by_contra bad
 have fail:=uAQM.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w bad
 unfold uAQM.rawFail at fail
 linarith only[ec,ht,hn0,row,a,b,fail]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:plan.Pass q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 exact plan.ugr q H h hq hlo hhi hseed t n₀ n₁ n₃ E tau pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass|pass
 ·exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
 ·exact uAQe.ugZ hq f window kcap hi n3 d red S P Az native gap pass
 ·exact uAQM.pay hq f window kcap hi n3 d red S P Az native gap pass
end uAQO
end ProximityPrize.SubmissionBinaryLower

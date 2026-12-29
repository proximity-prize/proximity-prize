import ProximityPrize.SubmissionBinaryLower.CrossPlan433
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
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
namespace B71QA
private theorem ufc0:affineMoments 1048575 2760 11890 2761=![3812941,7015811440,0,7356600972792280,0xd35bd72f81b7fd06,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2760 11890 11891=![29016306,191643064030,0,0x2c9ecdbe542232a,0x57a8414785506accce,0,0,0]:=by
 apply udB 1048575 2760 11890 2761 4565 0 2760 0 2761 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2760 11890 14651=![32825106,240435697350,3506001320,0x37fb116e5c51b76,0x7b477e201c39fb3450,0x2a508dc3926a02daa,46525515445720,4839159750920]:=by
 apply udB 1048575 2760 11890 11891 1380 1 2759 2 2759 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2759 11886 2760=![3810180,7008191080,0,7348610457615460,0xd30d7d59f624b266,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2759 11886 11886=![28993377,191412153394,0,0x2c910a54ae86db7,0x5783d3c4f2ce805580,0,0,0]:=by
 apply udB 1048575 2759 11886 2760 4563 0 2759 0 2760 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2759 11886 11887=![28996136,191444946868,0,0x2c92feb80d9fc40,0x57897fd2cf63e8325e,0,0,0]:=by
 rw[show (11887:ℕ)=11886+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 2759 11886 14645=![32802176,240185728069,3502189761,0x37ec2b34f785ebf,0x7b1bf68183b16e8a62,0x2a411b5b90fc53372,46459171444245,4832143944999]:=by
 apply udB 1048575 2759 11886 11887 1379 1 2759 2 2757 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2759 11886 14646=![32802177,240185742714,3502192520,0x37ec2b6e2c81ac3,0x7b1bf74e0df1cd5b36,0x2a411dc41b018828e,46459211849800,4832151557080]:=by
 rw[show (14646:ℕ)=14645+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem uA4Y:rankKerD 4022 2760=32845838393/\localMoment 4022 2760=0x6f1c2e2f0a3c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4X:rankKerD 4022 2759=32836951187/\localMoment 4022 2759=0x6f1143907ea8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4Z:rankKerD 4023 2760=32864239196/\localMoment 4023 2760=0x6f30fb0c137a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4W:rankKerD 4021 2759=32818561189/\localMoment 4021 2759=0x6efc7b46b3ba:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA59:rankKerD 5230 2760=59098972005/\localMoment 5230 2760=0xf1a885f17514:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5T:rankKerD 5228 2759=59032132874/\localMoment 5228 2759=0xf14b3a71640a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4b:rankKerD 4047 2760=33307514768/\localMoment 4047 2760=0x71274b9c162a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4a:rankKerD 4044 2759=33242927450/\localMoment 4044 2759=0x70dd188b4faa:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,898,8760502955,180,145,428020,9237113852,(if q=1 then 17995519655 else 31373577955),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4022 22930 24639032559 235172999 q (642570885*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨4022,2760,1208,25,1,11890,642454965,24639032559,235172999,5936200000000000000,131631443212,5522,40451411⟩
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
 uAQa.udx q t n₀ n₁ n₃ E tau\/uAYW.udx q t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:28256158352033<100000000*t+224220766*n₀+112093643*n₁-111897774*n₃-11611941*tau+6771*E):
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
    uA4Y.1,uA4Y.2,uA4X.1,uA4X.2,uA4Z.1,uA4Z.2,uA4W.1,uA4W.2,uA59.1,uA59.2,uA5T.1,uA5T.2,uA4b.1,uA4b.2,uA4a.1,uA4a.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:282503*1000000<=1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases a:28256158352033<100000000*t+224220766*n₀+112093643*n₁-111897774*n₃-11611941*tau+6771*E
 ·exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht a
 by_cases b:28459469616374<100000000*t+227636240*n₀+113804170*n₁-111324451*n₃-10541928*tau+7848*E
 ·exact Or.inr (Or.inl (uAQa.wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht b))
 exact Or.inr (Or.inr (uAYW.cross_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht
  (by linarith only[row,a,b,hn1,hv,he])))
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
 ·exact uAQa.ugZ hq f window kcap hi n3 d red S P Az native gap pass
 ·exact uAYW.ugZ hq f window kcap hi n3 d red S P Az native gap pass
end B71QA
end ProximityPrize.SubmissionBinaryLower

import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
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
namespace uAQ0
private theorem ufc0:affineMoments 1048575 3194 16661 3195=![5105610,10871545560,0,0x287fe6218211bc,0x17b02ede814fd7721,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3194 16661 16661=![48122747,437924176494,0,0x65f6492ee763952,0x1176bfec4af50202888,0,0,0]:=by
 apply udB 1048575 3194 16661 3195 6733 0 3194 0 3195 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3194 16661 16662=![48125941,437977391728,0,0x65f9752eb1c6a7b,0x11778e5ad953c3d99e5,0,0,0]:=by
 rw[show (16662:ℕ)=16661+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 3194 16661 19856=![53226759,528395341200,5433220774,0x7b06c82086510e4,0x172be38a27e3e85b645,0x5a390819c2911ccc3,99201102558884,8678211243270]:=by
 apply udB 1048575 3194 16661 16662 1597 1 3194 2 3192 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 3193 16657 3194=![5102415,10861340730,0,0x28762ab88ba3a9,0x17a8981ac82641e13,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3193 16657 16658=![48099699,437630886438,0,0x65e4cdefeeb1531,0x1172f07df8a1bbada7b,0,0,0]:=by
 apply udB 1048575 3193 16657 3194 6732 0 3193 0 3194 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 3193 16657 19850=![53197323,527970129362,5428119956,0x7aed6feaa4056f5,0x1725a4da74ec4df5c51,0x5a1da9129a2c85fd2,99083544009632,8667349902540]:=by
 apply udB 1048575 3193 16657 16658 1596 1 3192 2 3192 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3193 16657 19851=![53197323,527970129362,5428119956,0x7aed6feaa4056f5,0x1725a4da74ec4df5c51,0x5a1da9129a2c85fd2,99083544009632,8667349902540]:=by
 rw[show (19851:ℕ)=19850+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5584 3194=76564506485/\localMoment 5584 3194=375169102185190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5584 3193=76546055920/\localMoment 5584 3193=375047582104670:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5583 3193=76515490133/\localMoment 5583 3193=374848459265785:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5582 3193=76484930733/\localMoment 5582 3193=374649407744142:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7048 3194=128175928409/\localMoment 7048 3194=749975493745062:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7046 3193=128063832825/\localMoment 7046 3193=749102272962702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6716 3194=115271129079/\localMoment 6716 3194=649492666630150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6713 3193=115129000938/\localMoment 6713 3193=648421391426235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1004,11188725351,180,132,428033,10322324327,(if q=1 then 21508952526 else 37857851486),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5584 29437 31468468999 262866199 q (575342993*q)
  (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5584,3194,1464,1132,0,16661,575208845,31468468999,262866199,5939900000000000000,272573349892,0,0⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999976110179*t+2298031162720*n₀+1148896625028*n₁-1098945098280*n₃-95888471273*tau+2207538*E<=286917809071883188
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 uAQ0.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (short41b:1000*t+1278*(2*n₀+n₁)<=317345000+1210*n₃)
 (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295393000000)
 (row:287028000000<=1000000*t+2297518*n₀+1148640*n₁-1098530*n₃-95867*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:uAQ0.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact good
 have w0:uAQ0.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [uAQ0.plan]
  constructor <;> norm_num <;> linarith only[row,small0,short41b,tight42,upper,hn1]
 have f0:=uAQ0.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold uAQ0.rawFail at f0
 exfalso
 linarith only[row,f0,upper,ec,he,small0,hn1]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 exact uAQ0.pay hq f window kcap hi n3 d red S P Az native gap pass
end uAQ0
namespace MuAb75
private theorem ufc0:affineMoments 1048575 3194 16665 3195=![5105610,10871545560,0,0x287fe6218211bc,0x17b02ede814fd7721,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3194 16665 16665=![48135525,438137089920,0,0x6602f9fb1ae17f8,0x1179f9edae79fc0d42a,0,0,0]:=by
 apply udB 1048575 3194 16665 3195 6735 0 3194 0 3195 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3194 16665 16666=![48138719,438190317930,0,0x6606262ccd41739,0x117ac8759d9ec464283,0,0,0]:=by
 rw[show (16666:ℕ)=16665+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 3194 16665 19860=![53239537,528628670674,5433220774,0x7b14b072d65695a,0x172fc61461b0381fae7,0x5a3e177aec330522b,99222835441980,8678211243270]:=by
 apply udB 1048575 3194 16665 16666 1597 1 3194 2 3192 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 3193 16661 3194=![5102415,10861340730,0,0x28762ab88ba3a9,0x17a8981ac82641e13,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3193 16661 16662=![48112473,437843694892,0,0x65f17d22164bfc9,0x117629f10d8177f6523,0,0,0]:=by
 apply udB 1048575 3193 16661 3194 6734 0 3193 0 3194 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 3193 16661 19854=![53210097,528203328312,5428119956,0x7afb563f182df2d,0x1729869776cc98e95d9,0x5a22b73c6f99e3982,99105256489456,8667349902540]:=by
 apply udB 1048575 3193 16661 16662 1596 1 3192 2 3192 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3193 16661 19855=![53210097,528203328312,5428119956,0x7afb563f182df2d,0x1729869776cc98e95d9,0x5a22b73c6f99e3982,99105256489456,8667349902540]:=by
 rw[show (19855:ℕ)=19854+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5494 3194=73838455940/\localMoment 5494 3194=357526648647550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5494 3193=73820715025/\localMoment 5494 3193=357410651469710:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5493 3193=73790724068/\localMoment 5493 3193=357217896022735:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5492 3193=73760739498/\localMoment 5492 3193=357025210743342:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7048 3194=128175928409/\localMoment 7048 3194=749975493745062:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7046 3193=128063832825/\localMoment 7046 3193=749102272962702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6716 3194=115271129079/\localMoment 6716 3194=649492666630150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6713 3193=115129000938/\localMoment 6713 3193=648421391426235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1004,11100365347,180,132,428033,10322323379,(if q=1 then 21420591574 else 37681129582),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5494 29441 31219813399 262866199 q (575343338*q)
  (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5494,3194,1554,1222,0,16665,575209190,31219813399,262866199,5939900000000000000,292543180909,0,0⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999976108292*t+2254268379973*n₀+1127015345256*n₁-1068807044275*n₃-95865450925*tau+2373171*E<=287436541506943681
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 MuAb75.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (short41b:1000*t+1278*(2*n₀+n₁)<=317345000+1210*n₃)
 (small0:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295393000000)
 (row:287506000000<=1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:MuAb75.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact good
 have w0:MuAb75.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [MuAb75.plan]
  constructor <;> norm_num <;> linarith only[small0,row,hn0,ec,hn1,ht]
 have f0:=MuAb75.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold MuAb75.rawFail at f0
 exfalso
 linarith only[row,f0,hn0,hn1,ec,he,upper]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 exact MuAb75.pay hq f window kcap hi n3 d red S P Az native gap pass
end MuAb75
end ProximityPrize.SubmissionBinaryLower

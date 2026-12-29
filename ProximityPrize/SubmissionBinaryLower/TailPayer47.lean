import ProximityPrize.SubmissionBinaryLower.NewTail711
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
namespace u51
private theorem ufc0:affineMoments 1048575 2276 15262 2277=![2593503,3935208552,0,4126359339809124,0x61c3e5ddcab73c25,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2276 15262 15263=![32156132,263184686814,0,0x3d470345cc58a1e,0x993ad734b728e155f3,0,0,0]:=by
 apply udB 1048575 2276 15262 2277 6493 0 2276 0 2277 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 2276 15262 17539=![34746220,304680919102,1966309232,0x46f060ddf27d3d8,0xbf100db89b3ad05ede,0x1d544e698f247aa1f,32247963953960,2238152455176]:=by
 apply udB 1048575 2276 15262 15263 1138 1 2275 2 2275 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2275 15258 2276=![2591226,3930026100,0,4120925152794450,0x6197f50b944b541d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2275 15258 15258=![32131767,262897182022,0,0x3d35e04d6f0e48d,0x99031904a494b837f9,0,0,0]:=by
 apply udB 1048575 2275 15258 2276 6491 0 2275 0 2276 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2275 15258 15259=![32134042,262931893972,0,0x3d37f1f6d97c2cc,0x990ace0f5baa526edf,0,0,0]:=by
 rw[show (15259:ℕ)=15258+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 2275 15258 17533=![34721854,304380446337,1963716869,0x46de78057f09cd7,0xbed244c6a508f2fa72,0x1d48596f9eaecd7f5,32196609238377,2234217251175]:=by
 apply udB 1048575 2275 15258 15259 1137 1 2275 2 2273 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2275 15258 17534=![34721855,304380463870,1963719144,0x46de7849fc04f77,0xbed245ebcf44cfb292,0x1d485bd0415ad3bd5,32196649125952,2234222426800]:=by
 rw[show (17534:ℕ)=17533+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 5187 2276=49785293922/\localMoment 5187 2276=212930144684803:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5187 2275=49767600428/\localMoment 5187 2275=212835133075747:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5186 2275=49746583341/\localMoment 5186 2275=212712709578915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5626 2276=59455078877/\localMoment 5626 2276=271387825542651:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5624 2275=59387611800/\localMoment 5624 2275=270979136534625:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 6160 2276=72400242530/\localMoment 6160 2276=355879899684925:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6158 2275=72322836111/\localMoment 6158 2275=355376819412543:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6530 2276=82131181665/\localMoment 6530 2276=423720832574675:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6527 2275=82019433978/\localMoment 6527 2275=422951308692627:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1674,9277800448,180,88,428077,17200358845,(if q=1 then 26476062141 else 44353043205),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5187 24366 26093810835 438389435 q (345277267*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5187,2276,973,1343,439,15262,345181675,26093810835,438389435,5939999900000000000,127979636729,2383770,22830335480⟩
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
 999968421523*t+2420893295010*n₀+1210316725177*n₁-1111809939297*n₃-74597923493*tau+32632690228*E<=294983942710533380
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
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem save2 (t n₀ n₁ n₃ E tau:ℤ) (hn0:0<=n₀) (ht:tau<=t)
 (bound:1000000*t+2418280*n₀+1209020*n₁-1109267*n₃-74517*tau+33050*E<295234000000):
 925483*t+1209020*(n₀+n₁)+33050*(E+n₃)<295234000000+1142317*n₃:=by
 linarith only[hn0,ht,bound]
theorem tl (t n₀ n₁ n₃ E tau:ℤ) (hn0:0<=n₀) (ht:tau<=t) (guard:2097163+11*n₃<=7*t+8*(n₀+n₁))
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (direct:1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E<294571006716)
 (hot:1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E<301158345376):
 1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295393000000:=by
 linarith only[hn0,ht,guard,saved,direct,hot]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 u51.plan.Pass q t n₀ n₁ n₃ E tau\/
 Direct76.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:295393000000<=1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:u51.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:u51.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [u51.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hn1,hv]
 have f0:=u51.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold u51.rawFail at f0
 by_cases good:Direct76.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr good)
 have w1:Direct76.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Direct76.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hv,hn1]
 have f1:=Direct76.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold Direct76.rawFail at f1
 exfalso
 linarith only[row,f0,f1,ec,ht,tight42,he]
theorem uBjV (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:295234000000<=1000000*t+2418280*n₀+1209020*n₁-1109267*n₃-74517*tau+33050*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:u51.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:u51.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [u51.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hn1,hv]
 have f0:=u51.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold u51.rawFail at f0
 by_cases good:Direct76.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr good)
 have w1:Direct76.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Direct76.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hv,hn1]
 have f1:=Direct76.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold Direct76.rawFail at f1
 exfalso
 linarith only[row,f0,f1,ec,ht,hn0,hv]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass
 ·exact u51.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact Direct76.pay hq f window kcap hi n3 d red S P Az native gap pass
end u51
end ProximityPrize.SubmissionBinaryLower

import ProximityPrize.SubmissionBinaryLower.TailPayer47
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
namespace uAYl
private theorem ufc0:affineMoments 1048575 2576 16614 2577=![3321753,5704557152,0,5981653163379824,0xa066709fb588205c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2576 16614 16615=![39490660,352763307780,0,0x52224f0cbbb9ccc,0xdfb09056d7baa198ac,0,0,0]:=by
 apply udB 1048575 2576 16614 2577 7019 0 2576 0 2577 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2576 16614 19191=![42808548,410737318644,2850619632,0x5fa1d3537970c84,0x119574932a83b036360,0x2e69eb360bd4d6b64,51032506551824,3672311985776]:=by
 apply udB 1048575 2576 16614 16615 1288 1 2575 2 2575 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2575 16610 2576=![3319176,5697918800,0,5974692356750600,0xa026bc709e6d19dc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2575 16610 16610=![39463743,352414681256,0,0x520d876fde7e867,0xdf66b0119c07fb984c,0,0,0]:=by
 apply udB 1048575 2575 16610 2576 7017 0 2575 0 2576 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2575 16610 16611=![39466318,352457452006,0,0x52101410f08b5c0,0xdf710698475a4720de,0,0,0]:=by
 rw[show (16611:ℕ)=16610+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 2575 16610 19185=![42781630,410372083495,2847299169,0x5f8c0e493e3701f,0x11904f82ade9c16a208,0x2e59183054a1f394c,50960246630865,3666607433775]:=by
 apply udB 1048575 2575 16610 16611 1287 1 2575 2 2573 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2575 16610 19186=![42781631,410372102680,2847301744,0x5f8c0e942f31b1f,0x11904f989e1f1449d08,0x2e591b22228b83e4c,50960296032240,3666614064400]:=by
 rw[show (19186:ℕ)=19185+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem uA5o:rankKerD 5605 2576=65202807615/\localMoment 5605 2576=304310361095900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5n:rankKerD 5605 2575=65182507865/\localMoment 5605 2575=304190109804940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5m:rankKerD 5604 2575=65156953110/\localMoment 5604 2575=304028311414920:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5p:rankKerD 5606 2576=65228376157/\localMoment 5606 2576=304472280074466:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA63:rankKerD 6820 2576=100068949410/\localMoment 6820 2576=546724820074400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA62:rankKerD 6818 2575=99973060621/\localMoment 6818 2575=546031443620138:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7N:rankKerD 7065 2576=108021184645/\localMoment 7065 2576=607581586572900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7M:rankKerD 7062 2575=107886936003/\localMoment 7062 2575=606572619752022:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,839,10217976992,180,153,428012,8624245321,(if q=1 then 18840125161 else 33369231050),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5605 26918 28738157199 219532999 q (688218680*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨5605,2576,1215,1460,1,16614,688110488,28738157199,219532999,5936200000000000000,193154628240,5154,49455207⟩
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
 plan.Pass q t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:29357061580561<100000000*t+238909227*n₀+119442645*n₁-110074443*n₃-7755673*tau+13348*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have hn:0<=t:=hz.trans ht
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> linarith only[ec,tight42,ht,hn0,hn1,hv]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    uA5o.1,uA5o.2,uA5n.1,uA5n.2,uA5m.1,uA5m.2,uA5p.1,uA5p.2,uA63.1,uA63.2,uA62.1,uA62.2,uA7N.1,uA7N.2,uA7M.1,uA7M.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:29357061580561<100000000*t+238909227*n₀+119442645*n₁-110074443*n₃-7755673*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht (by linarith only[row,he])
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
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
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end uAYl
end ProximityPrize.SubmissionBinaryLower

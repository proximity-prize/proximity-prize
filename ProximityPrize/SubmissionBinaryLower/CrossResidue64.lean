import ProximityPrize.SubmissionBinaryLower.FreshPayer49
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
namespace uAQe
private theorem ufc0:affineMoments 1048575 2758 15238 2759=![3807420,7000576240,0,7340625730569880,0xd2bf394f080668d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2758 15238 15239=![38233500,316783660240,0,0x49c1c1b2d74fd38,0xb8ad7fd26d152133f2,0,0,0]:=by
 apply udB 1048575 2758 15238 2759 6240 0 2758 0 2759 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2758 15238 17997=![42036782,378236457835,3498386479,0x58109ffa7757c34,0xf1361c2bbae21aa4db,0x34df42b97d372e501,58133564145083,4825150978081]:=by
 apply udB 1048575 2758 15238 15239 1379 1 2757 2 2757 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2757 15234 2758=![3804661,6992966918,0,7332646789558391,0xd2710b0aac9d814c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2757 15234 15234=![38207231,316461288472,0,0x49ae8ab385b1f37,0xb86ddcc033874568f0,0,0,0]:=by
 apply udB 1048575 2757 15234 2758 6238 0 2757 0 2758 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2757 15234 15235=![38209988,316503288610,0,0x49b10b9264047c3,0xb8772c4d1a25fc4408,0,0,0]:=by
 rw[show (15235:ℕ)=15234+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 2757 15234 17991=![42010512,377895051666,3494580440,0x57fc468a1a822ab,0xf0ed86f499b38ac7c7,0x34ccdf6f1f35de1ef,58054588830316,4818150407356]:=by
 apply udB 1048575 2757 15234 15235 1378 1 2757 2 2755 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2757 15234 17992=![42010513,377895069657,3494583197,0x57fc46d0617d19f,0xf0ed882948185b0573,0x34cce263f9a250bb3,58054638431503,4818158008405]:=by
 rw[show (17992:ℕ)=17991+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem uA5J:rankKerD 5147 2758=57005194718/\localMoment 5147 2758=0xe64430d04022:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5I:rankKerD 5147 2757=56989091485/\localMoment 5147 2757=0xe62e35a22abc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5K:rankKerD 5148 2758=57029791573/\localMoment 5148 2758=0xe6663a33ce7b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5H:rankKerD 5146 2757=56964507683/\localMoment 5146 2757=0xe60c32c98863:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6Z:rankKerD 6406 2758=92341608150/\localMoment 6406 2758=485873383415007:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6X:rankKerD 6404 2757=92251381894/\localMoment 6404 2757=485242115822807:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6S:rankKerD 6295 2758=88874655684/\localMoment 6295 2758=461175468915366:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6R:rankKerD 6292 2757=88755853550/\localMoment 6292 2757=460350329335351:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,898,10014879471,180,145,428020,9230463774,(if q=1 then 19243246093 else 33872362599),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5147 26270 28166947959 235002999 q (643019262*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨5147,2758,1259,1148,1,15238,642903426,28166947959,235002999,5936200000000000000,186634823493,5518,49653723⟩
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
 (row:28875233978192<100000000*t+234047879*n₀+117010894*n₁-111305912*n₃-9053546*tau+10555*E):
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
    uA5J.1,uA5J.2,uA5I.1,uA5I.2,uA5K.1,uA5K.2,uA5H.1,uA5H.2,uA6Z.1,uA6Z.2,uA6X.1,uA6X.2,uA6S.1,uA6S.2,uA6R.1,uA6R.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:28875233978192<100000000*t+234047879*n₀+117010894*n₁-111305912*n₃-9053546*tau+10555*E):
 udx q t n₀ n₁ n₃ E tau:=by
 exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht row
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
end uAQe
end ProximityPrize.SubmissionBinaryLower

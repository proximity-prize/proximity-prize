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
namespace uAQP
private theorem ufc0:affineMoments 1048575 2640 19091 2641=![3488761,6140219360,0,6438477445302320,0xb0f05ef73d0ab54c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2640 19091 19091=![46924986,478096526210,0,0x6f50be35786538e,0x15bdd3599329aedf410,0,0,0]:=by
 apply udB 1048575 2640 19091 2641 8225 0 2640 0 2641 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2640 19091 19092=![46927626,478146926450,0,0x6f53bf413502046,0x15beb360916c4fbb1b8,0,0,0]:=by
 rw[show (19092:ℕ)=19091+1 by decide,momentsNext,ufc1]
 decide +kernel
theorem ufc:affineMoments 1048575 2640 19091 21732=![50412426,547743609210,3068365960,0x7f8807411f51486,0x1ab01430432f6ecc91c,0x38f5fa6014a9e56a4,62629184265120,4051009722760]:=by
 apply udB 1048575 2640 19091 19092 1320 1 2640 2 2638 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2639 19087 2640=![3486120,6133247120,0,6431166532230440,0xb0abccfb1abaf2cc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2639 19087 19088=![46900616,477766628528,0,0x6f3d146014628e8,0x15b918fdd7b886fe6ac,0,0,0]:=by
 apply udB 1048575 2639 19087 2640 8224 0 2639 0 2640 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2639 19087 21726=![50382776,547295497608,3064881160,0x7f6d519f1603230,0x1aa8f7d8f4dbf398878,0x38e234b07918fa294,62544263176560,4044876475640]:=by
 apply udB 1048575 2639 19087 19088 1319 1 2638 2 2638 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2639 19087 21727=![50382776,547295497608,3064881160,0x7f6d519f1603230,0x1aa8f7d8f4dbf398878,0x38e234b07918fa294,62544263176560,4044876475640]:=by
 rw[show (21727:ℕ)=21726+1 by decide,momentsNext,ufa2]
 decide +kernel
theorem uA6y:rankKerD 6697 2640=98163682013/\localMoment 6697 2640=530778033454612:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6x:rankKerD 6697 2639=98133022107/\localMoment 6697 2639=530574713191668:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6z:rankKerD 6698 2640=98195568031/\localMoment 6698 2640=531014924148918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6w:rankKerD 6696 2639=98101152124/\localMoment 6696 2639=530337982919940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7r:rankKerD 7763 2640=135151910446/\localMoment 7763 2640=825587540249948:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7q:rankKerD 7761 2639=135033659839/\localMoment 7761 2639=824636457307780:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7z:rankKerD 8239 2640=153606335960/\localMoment 8239 2640=986557268479860:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7y:rankKerD 8236 2639=153436699314/\localMoment 8236 2639=985106682860880:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,860,11475429331,180,150,428015,8837434025,(if q=1 then 20310766204 else 36203925530),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6697 29651 32274782559 224972999 q (671601406*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨6697,2640,1066,1542,1,19091,671490526,32274782559,224972999,5936200000000000000,201445157771,5282,57394212⟩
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
 (row:30147385086043<100000000*t+253003302*n₀+126491233*n₁-117190489*n₃-6916892*tau+12241*E):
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
    uA6y.1,uA6y.2,uA6x.1,uA6x.2,uA6z.1,uA6z.2,uA6w.1,uA6w.2,uA7r.1,uA7r.2,uA7q.1,uA7q.2,uA7z.1,uA7z.2,uA7y.1,uA7y.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:30147385086043<100000000*t+253003302*n₀+126491233*n₁-117190489*n₃-6916892*tau+12241*E):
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
end uAQP
end ProximityPrize.SubmissionBinaryLower

import ProximityPrize.SubmissionBinaryLower.CrossPlan434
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
namespace Supplement431
private theorem ufc0:affineMoments 1048575 3044 11598 3045=![4637535,9411104360,0,9868244048734820,0x138b090df40cb8465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3044 11598 11599=![30680188,200082390438,0,0x2e95d36f1e7f0d6,0x5999efd0cbb766e813,0,0,0]:=by
 apply udB 1048575 3044 11598 3045 4277 0 3044 0 3045 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 3044 11598 14643=![35313156,258518788998,4703235696,0x3c30e72046e9d90,0x83a261c6e78cca599e,0x381f693da83fe1edf,61707629878568,7159502276360]:=by
 apply udB 1048575 3044 11598 11599 1522 1 3043 2 3043 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 3043 11594 3044=![4634490,9401835380,0,9858524832665810,0x1384775344664785d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3043 11594 11594=![30656415,199843295630,0,0x2e879324196caad,0x5974ba69392ffcd181,0,0,0]:=by
 apply udB 1048575 3043 11594 3044 4275 0 3043 0 3044 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 3043 11594 11595=![30659458,199878576172,0,0x2e89ad7a915d45c,0x597aae363a6f696117,0,0,0]:=by
 rw[show (11595:ℕ)=11594+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 3043 11594 14637=![35289382,258256514713,4698599685,0x3c214524875e5a7,0x8374ab152d424edc8a,0x380c5337cde164cc5,61625655925977,7150091178087]:=by
 apply udB 1048575 3043 11594 11595 1521 1 3043 2 3041 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3043 11594 14638=![35289383,258256529350,4698602728,0x3c21455db45a097,0x8374abe17e517228ba,0x380c55df6f9515f95,61625700466368,7150100437936]:=by
 rw[show (14638:ℕ)=14637+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 3865 3044=32279806845/\localMoment 3865 3044=120778273387975:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 3865 3043=32271998369/\localMoment 3865 3043=120735074512831:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 3864 3043=32253103560/\localMoment 3864 3043=120644164432065:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 3867 3044=32317624102/\localMoment 3867 3044=120960294509123:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5115 3044=60665012470/\localMoment 5115 3044=275218673265475:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5113 3043=60596781713/\localMoment 5113 3043=274806348979135:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 4291 3044=40884792354/\localMoment 4291 3044=163956482286275:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 4288 3043=40810360388/\localMoment 4288 3043=163563087561385:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,961,10763246323,152,133,428032,9883283627,(if q=1 then 20644432798 else 36348321115),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 3865 23774 25562907311 251665047 q (600549535*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨3865,3044,1250,426,2,11598,600421687,25562907311,251665047,5936200000000000000,147902100625,12184,89226485⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (invoice:279312*1000000<=1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E)
 (row:2787675234961346<10000000000*t+21413649916*n₀+10705110245*n₁-10605288934*n₃-1312920947*tau+947010*E):
 plan.Pass q t n₀ n₁ n₃ E tau:=by
 have hn:0<=t:=hz.trans ht
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> linarith only[ec,upper,hn0,hn1,saved,invoice]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
end Supplement431
namespace uAQX
private theorem ufc770:affineMoments 1048575 2664 10034 2665=![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc771:affineMoments 1048575 2664 10034 10035=![23189810,130996593230,0,0x1e7fff0d20ee2da,0x32c5b62b28c70fdf56,0,0,0]:=by
 apply udB 1048575 2664 10034 2665 3685 0 2664 0 2665 0 0 (by decide) _ _ ufc770
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc77:affineMoments 1048575 2664 10034 12699=![26738258,169754517398,3152796936,0x278625628c655d6,0x4aea603d430c7779e0,0x209796a19630ec152,35835479505144,4200315049320]:=by
 apply udB 1048575 2664 10034 10035 1332 1 2663 2 2663 2 (-2) (by decide) _ _ ufc771
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa770:affineMoments 1048575 2663 10030 2664=![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa771:affineMoments 1048575 2663 10030 10030=![23169121,130816192258,0,0x1e753e5aa49b307,0x32ad66021fa89caa58,0,0,0]:=by
 apply udB 1048575 2663 10030 2664 3683 0 2663 0 2664 0 0 (by decide) _ _ ufa770
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa772:affineMoments 1048575 2663 10030 10031=![23171784,130842902148,0,0x1e76d5ea09c0e00,0x32b14c03627744f216,0,0,0]:=by
 rw[show (10031:ℕ)=10030+1 by decide,momentsNext,ufa771]
 decide +kernel
private theorem ufa773:affineMoments 1048575 2663 10030 12693=![26717568,169556361493,3149245825,0x277a55c4ef640bf,0x4acc6bf73a368ec192,0x208ae3eb2ad59982a,35780941537077,4194005912327]:=by
 apply udB 1048575 2663 10030 10031 1331 1 2663 2 2661 2 (-2) (by decide) _ _ ufa772
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa77:affineMoments 1048575 2663 10030 12694=![26717569,169556374186,3149248488,0x277a55f684604c3,0x4acc6c90e036809be6,0x208ae5eeefa199dc6,35780975338536,4194013003896]:=by
 rw[show (12694:ℕ)=12693+1 by decide,momentsNext,ufa773]
 decide +kernel
def priceWitness77 (q:ℕ):CapWitness:=
 ⟨true,867,7975888487,180,149,428016,8917339017,(if q=1 then 16891130352 else 29324682557),0,0⟩
theorem priced77 (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 3397 20690 22432356759 227012999 q (665624047*q)
  (5936200000000000000*q) (priceWitness77 q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨3397,2664,1144,459,1,10034,665512159,22432356759,227012999,5936200000000000000,99459196980,5330,33842835⟩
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
 plan.Pass q t n₀ n₁ n₃ E tau\/Supplement431.plan.Pass q t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem wall_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:27988386140716<100000000*t+217775753*n₀+108868020*n₁-108422379*n₃-13281893*tau+4450*E):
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
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc77,ufa77,
    uA4H.1,uA4H.2,uA4G.1,uA4G.2,uA4I.1,uA4I.2,uA4F.1,uA4F.2,uA4v.1,uA4v.2,uA4u.1,uA4u.2,uA4V.1,uA4V.2,uA4U.1,uA4U.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:279312*1000000<=1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases a:27988386140716<100000000*t+217775753*n₀+108868020*n₁-108422379*n₃-13281893*tau+4450*E
 ·exact wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht a
 exact Or.inr (Supplement431.wall_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht saved row
  (by linarith only[hn0,hv,he,saved,row,a]))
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
 rcases pass with pass|pass
 ·exact plan.pay valid priceWitness77 hq (priced77 q hq) f window kcap hi n3 d red S P Az native gap pass
 ·exact Supplement431.plan.pay Supplement431.valid Supplement431.priceWitness hq (Supplement431.priced q hq) f window kcap hi n3 d red S P Az native gap pass
end uAQX
end ProximityPrize.SubmissionBinaryLower

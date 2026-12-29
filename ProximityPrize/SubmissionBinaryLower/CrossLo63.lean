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
namespace uAQL
private theorem ufc0:affineMoments 1048575 2856 18699 2857=![4082653,7773371312,0,8150958936794744,0xf253534fc6cf49ae,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2856 18699 18699=![49335326,495484058530,0,0x735d1e86a485446,0x16187af7cf06071d62e,0,0,0]:=by
 apply udB 1048575 2856 18699 2857 7921 0 2856 0 2857 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2856 18699 18700=![49338182,495537462874,0,0x73604d6925b3c02,0x161963796997d566742,0,0,0]:=by
 rw[show (18700:ℕ)=18699+1 by decide,momentsNext,ufc1]
 decide +kernel
theorem ufc:affineMoments 1048575 2856 18699 21556=![53416550,575683511150,3884645044,0x86095fc6bafd712,0x1bb3835687d8db0ea1c,0x471c5ca4a9980492a,78187221451696,5548243773940]:=by
 apply udB 1048575 2856 18699 18700 1428 1 2856 2 2854 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2855 18695 2856=![4079796,7765211720,0,8142402996693140,0xf1fc831ce654d20e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2855 18695 18696=![49310916,495153149240,0,0x73496541ace7db4,0x1613c823ecd5fe2375e,0,0,0]:=by
 apply udB 1048575 2855 18695 2856 7920 0 2855 0 2856 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2855 18695 21550=![53386428,575225412756,3880566676,0x85ee11c1d856728,0x1bac4504439e92cd91c,0x47052f12e4db82b92,78087672570040,5540478562220]:=by
 apply udB 1048575 2855 18695 18696 1427 1 2854 2 2854 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2855 18695 21551=![53386428,575225412756,3880566676,0x85ee11c1d856728,0x1bac4504439e92cd91c,0x47052f12e4db82b92,78087672570040,5540478562220]:=by
 rw[show (21551:ℕ)=21550+1 by decide,momentsNext,ufa2]
 decide +kernel
theorem uA6g:rankKerD 6451 2856=96456662102/\localMoment 6451 2856=514035685068506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6f:rankKerD 6451 2855=96429387366/\localMoment 6451 2855=513852814151930:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6h:rankKerD 6452 2856=96489442582/\localMoment 6452 2856=514273474788778:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6e:rankKerD 6450 2855=96396622645/\localMoment 6450 2855=513615181361540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7l:rankKerD 7686 2856=141293832337/\localMoment 7686 2856=867459075677236:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7k:rankKerD 7684 2855=141172994430/\localMoment 7684 2855=866477894350490:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7x:rankKerD 8179 2856=161625858806/\localMoment 8179 2856=0x3b630d0fa585a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7w:rankKerD 8176 2855=161450354016/\localMoment 8176 2855=0x3b4d0389233ce:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,930,11584667648,180,141,428024,9556904593,(if q=1 then 21139475089 else 37501608602),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6451 30123 32581953279 243332999 q (621035752*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
def plan:Plan:=⟨6451,2856,1235,1728,1,18699,620915800,32581953279,243332999,5936200000000000000,241675367895,5714,61585492⟩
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
 (row:29537038699553<100000000*t+245471170*n₀+122724966*n₁-114844448*n₃-7639660*tau+11161*E):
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
    uA6g.1,uA6g.2,uA6f.1,uA6f.2,uA6h.1,uA6h.2,uA6e.1,uA6e.2,uA7l.1,uA7l.2,uA7k.1,uA7k.2,uA7x.1,uA7x.2,uA7w.1,uA7w.2] <;>
   linarith only[row,hn,hn0,hn1,hv,he,hz]
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:29537038699553<100000000*t+245471170*n₀+122724966*n₁-114844448*n₃-7639660*tau+11161*E):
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
end uAQL
end ProximityPrize.SubmissionBinaryLower

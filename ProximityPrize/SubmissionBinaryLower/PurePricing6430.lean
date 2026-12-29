import ProximityPrize.SubmissionBinaryLower.P6Gates77
import ProximityPrize.SubmissionBinaryLower.P6Cross74x7
import ProximityPrize.SubmissionBinaryLower.P6Cross74x2
import ProximityPrize.SubmissionBinaryLower.CrossPlus73
import ProximityPrize.SubmissionBinaryLower.CrossEven73
import ProximityPrize.SubmissionBinaryLower.CrossEF71
import ProximityPrize.SubmissionBinaryLower.CrossQA71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.CrossFour68
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.FirstPlaces6430
import ProximityPrize.SubmissionBinaryLower.ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.FirstPlan60
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open ubi ueS udR ucF uda udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 34000
namespace ujB
namespace Invoice6477
open Residual6477
structure Bounds (t n m v E z:ℤ):Prop where
 ht:0<=t
 hn:0<=n
 hm:0<=m
 hv:0<=v
 he:0<=E
 hz:0<=z
 hd:z<=t
 top:t<=426756
 mid:1000*t+1317*(n+m)<=322017000+1145*v
 ch:E+3*v<=285962
 pl:t+2*(n+m)<=529398
namespace ex75
private theorem ufc0:affineMoments 1048575 3140 20857 3141=![4934511,10329576360,0,0x267b099ef6c284,0x162077843bfbd14ed,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3140 20857 20857=![60571609,677891301142,0,0x9dd56d292687976,0x21b667bb4818ad0d41d,0,0,0]:=by
 apply udB 1048575 3140 20857 3141 8858 0 3140 0 3141 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3140 20857 20858=![60574749,677956792122,0,0x9dd95479075f66c,0x21b7a5c3e2fe3baba63,0,0,0]:=by
 rw[show (20858:ℕ)=20857+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 3140 20857 23998=![65504549,785939952432,5162321710,0xb6fd9f0446f5700,0x2a214fd5bac50e908c2,0x694c548cd74c0d46b,115776678953980,8106135048510]:=by
 apply udB 1048575 3140 20857 20858 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 3139 20853 3140=![4931370,10319713620,0,0x2671a1ba988002,0x1619419f6ab955265,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3139 20853 20854=![60544473,677482308188,0,0x9dbd0c6e35b7e19,0x21aff040a69b4b9a7ef,0,0,0]:=by
 apply udB 1048575 3139 20853 3140 8857 0 3139 0 3140 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 3139 20853 23992=![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,115642908834120,8095815334890]:=by
 apply udB 1048575 3139 20853 20854 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3139 20853 23993=![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,115642908834120,8095815334890]:=by
 rw[show (23993:ℕ)=23992+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 7200 3140=132480124410/\localMoment 7200 3140=785540294457045:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 7200 3139=132445956980/\localMoment 7200 3139=785286284925265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 7199 3139=132405676410/\localMoment 7199 3139=784960821845835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 7201 3140=132520422521/\localMoment 7201 3140=785865951651615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 8640 3140=197017022730/\localMoment 8640 3140=1354448012902965:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 8638 3139=196865927479/\localMoment 8638 3139=1353075606610967:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9000 3140=215186291310/\localMoment 9000 3140=1530375271154445:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8997 3139=214973884607/\localMoment 8997 3139=1528358784735943:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨7200,3140,1440,1800,1,20857,583413437,36118323843,258993923,5936200000000000000,344120577360,6282,75377718⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,990,10955283510,211,137,428028,10170682804,(if q=1 then 21123869162 else 37163514388),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:295894000000<=1000000*t+2460846*n+1230349*m-1146553*v-75293*z+144*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv hz hd mid ch pl row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end ex75
namespace x16
private theorem ufc0:affineMoments 1048575 2856 18769 2857=![4082653,7773371312,0,8150958936794744,0xf253534fc6cf49ae,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2856 18769 18769=![49535281,499229915540,0,0x743c63b591eeb94,0x16584d65df2a2679b26,0,0,0]:=by
 apply udB 1048575 2856 18769 2857 7956 0 2856 0 2857 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2856 18769 18770=![49538137,499283519804,0,0x743f95a502ec660,0x165937a5f3253d001b2,0,0,0]:=by
 rw[show (18770:ℕ)=18769+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2856 18769 21626=![53616505,579715053840,3884645044,0x86f9ac2c47f36b0,0x1bfd90a047e2e4a16f4,0x475baca141cffbbf2,78459146604776,5548243773940]:=by
 apply udB 1048575 2856 18769 18770 1428 1 2856 2 2854 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2855 18765 2856=![4079796,7765211720,0,8142402996693140,0xf1fc831ce654d20e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2855 18765 18766=![49510801,498897095250,0,0x74288d47c454aa7,0x16538f9eb0b0ed99b38,0,0,0]:=by
 apply udB 1048575 2855 18765 2856 7955 0 2855 0 2856 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2855 18765 21620=![53586313,579254644606,3880566676,0x86de3ae4afb164b,0x1bf64333b3548d568a6,0x47446e0b5363bc91a,78359312237360,5540478562220]:=by
 apply udB 1048575 2855 18765 18766 1427 1 2854 2 2854 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2855 18765 21621=![53586313,579254644606,3880566676,0x86de3ae4afb164b,0x1bf64333b3548d568a6,0x47446e0b5363bc91a,78359312237360,5540478562220]:=by
 rw[show (21621:ℕ)=21620+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 6451 2856=96456662102/\localMoment 6451 2856=514035685068506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6451 2855=96429387366/\localMoment 6451 2855=513852814151930:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6450 2855=96396622645/\localMoment 6450 2855=513615181361540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 6452 2856=96489442582/\localMoment 6452 2856=514273474788778:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7686 2856=141293832337/\localMoment 7686 2856=867459075677236:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7684 2855=141172994430/\localMoment 7684 2855=866477894350490:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 8179 2856=161625858806/\localMoment 8179 2856=1044745710884954:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8176 2855=161450354016/\localMoment 8176 2855=1043231325434830:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨6451,2856,1235,1728,1,18769,641198653,32580061339,235620723,5936200000000000000,244282570220,5714,61785482⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,901,11091078384,188,145,428020,9254693704,(if q=1 then 20343674936 else 36061113738),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (saved:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<295248000000)
 (row:295432000000<=1000000*t+2446384*n+1223102*m-1143624*v-74742*z+147*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq hn hv he hd saved row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end x16
namespace x18
private theorem ufc0:affineMoments 1048575 2200 14363 2201=![2423301,3554174800,0,3726817063822600,0x5559d3ff4aa006d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2200 14363 14363=![29185782,225187664242,0,0x346e37564af70a6,0x7b6b1e9a38b4be348a,0,0,0]:=by
 apply udB 1048575 2200 14363 2201 6081 0 2200 0 2201 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2200 14363 14364=![29187982,225219262842,0,0x3470197e3285fca,0x7b71b953867fcf4d56,0,0,0]:=by
 rw[show (14364:ℕ)=14363+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2200 14363 16564=![31607982,261753599142,1775876300,0x3cf1b6a40bc1bda,0x9ad5557b3a601c7e5c,0x18f9b6a0bb094db56,27460818893200,1953907596300]:=by
 apply udB 1048575 2200 14363 14364 1100 1 2200 2 2198 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2199 14359 2200=![2421100,3549332600,0,3721739656378700,0x553224abff102f32,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2199 14359 14360=![29167020,224992180280,0,0x3462907debd31cc,0x7b48ff36053b016672,0,0,0]:=by
 apply udB 1048575 2199 14359 2200 6080 0 2199 0 2200 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2199 14359 16558=![31584820,261482826780,1773456300,0x3ce192fcab56b18,0x9aa0b0ccf5e2551194,0x18ef247bc277de54e,27415417275400,1950358263700]:=by
 apply udB 1048575 2199 14359 14360 1099 1 2198 2 2198 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2199 14359 16559=![31584820,261482826780,1773456300,0x3ce192fcab56b18,0x9aa0b0ccf5e2551194,0x18ef247bc277de54e,27415417275400,1950358263700]:=by
 rw[show (16559:ℕ)=16558+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4900 2200=42756063750/\localMoment 4900 2200=173578118333550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4900 2199=42740409950/\localMoment 4900 2199=173497902642750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4899 2199=42721273750/\localMoment 4899 2199=173392301788950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5300 2200=50766543950/\localMoment 5300 2200=219390562186750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5298 2199=50705902549/\localMoment 5298 2199=219042479541752:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5823 2200=62302491976/\localMoment 5823 2200=290637235371998:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5821 2199=62232581969/\localMoment 5821 2199=290205603001070:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6100 2200=68899984350/\localMoment 6100 2200=333971065893150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6097 2199=68800537547/\localMoment 6097 2199=333327133406358:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4900,2200,923,1200,400,14363,368985541,24867144799,409829599,5936200000000000000,108987887996,2080000,18753586200⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,1565,11051991040,144,88,428077,16081035590,(if q=1 then 27130929478 else 46222437167),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (saved:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<295248000000)
 (row:294713000000<=1000000*t+2418879*n+1209322*m-1118652*v-76475*z+30003*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq hn hm he hd top mid ch saved row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end x18
namespace y
private theorem ufc0:affineMoments 1048575 2800 14159 2801=![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2800 14159 14159=![35732280,277041783920,0,0x4080f568deaa5c0,0x9650f6c0648beaf16c,0,0,0]:=by
 apply udB 1048575 2800 14159 2801 5679 0 2800 0 2801 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2800 14159 14160=![35735080,277081429120,0,0x40835258c51eaa8,0x965921e3ed3d970d04,0,0,0]:=by
 rw[show (14160:ℕ)=14159+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2800 14159 16960=![39655080,336245335320,3660626200,0x4e49c2f1b3ab2e8,0xc9341c5f2ca84064d0,0x33cd3a1984dcdcc0c,56956597712000,5125791346200]:=by
 apply udB 1048575 2800 14159 14160 1400 1 2800 2 2798 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2799 14155 2800=![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2799 14155 14156=![35712522,276826571994,0,0x4074218a3f71460,0x962acf047ab9ae2b2a,0,0,0]:=by
 apply udB 1048575 2799 14155 2800 5678 0 2799 0 2800 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2799 14155 16954=![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 apply udB 1048575 2799 14155 14156 1399 1 2798 2 2798 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2799 14155 16955=![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 rw[show (16955:ℕ)=16954+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4800 2800=49372908600/\localMoment 4800 2800=209053314765300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4800 2799=49359385200/\localMoment 4800 2799=208975918580900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4799 2799=49336428600/\localMoment 4799 2799=208846940577500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 4801 2800=49395877601/\localMoment 4801 2800=209182392611500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 6080 2800=83357984440/\localMoment 6080 2800=422201982071540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 6078 2799=83273876319/\localMoment 6078 2799=421634651734742:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6000 2800=80965069200/\localMoment 6000 2800=405854754204900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 5997 2799=80852935197/\localMoment 5997 2799=405102681206708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4800,2800,1280,1200,1,14159,653990571,27344428803,231011923,5936200000000000000,173325073280,5602,47504960⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,883,10937696256,160,144,428021,9074000153,(if q=1 then 20009599257 else 35483299169),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:286555000000<=1000000*t+2316888*n+1158323*m-1124016*v-98910*z+129*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end y
namespace x5
private theorem ufc0:affineMoments 1048575 2800 12959 2801=![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2800 12959 12959=![32371680,231477088520,0,0x35e51810baa1128,0x732d17c67498f5fb3c,0,0,0]:=by
 apply udB 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2800 12959 12960=![32374480,231513373720,0,0x35e741bba449b10,0x7333ef7aa139e0f254,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2800 12959 15760=![36294480,285973279920,3660626200,0x4295510e18ebb50,0x9e4ec873ee2568e6a0,0x2fce75f5d0a316c8c,52563846272000,5125791346200]:=by
 apply udB 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2799 12955 2800=![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2799 12955 12956=![32353122,231288224994,0,0x35d9d63d6f131b0,0x730e2058cc045d02a2,0,0,0]:=by
 apply udB 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2799 12955 15754=![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 apply udB 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2799 12955 15755=![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4400 2800=40634508400/\localMoment 4400 2800=161615010952100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4400 2799=40623545400/\localMoment 4400 2799=161554554554100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4399 2799=40602828400/\localMoment 4399 2799=161446178631100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 4401 2800=40655237001/\localMoment 4401 2800=161723474877900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5660 2800=71195090830/\localMoment 5660 2800=341108654595680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5658 2799=71119441089/\localMoment 5658 2799=340625487270682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5500 2800=66821493950/\localMoment 5500 2800=313202919438400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 5497 2799=66722108947/\localMoment 5497 2799=312580488727708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4400,2800,1260,1100,1,12959,653996505,26143972803,231011923,5936200000000000000,152688173610,5602,44143760⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,883,11007950848,152,143,428022,9073974380,(if q=1 then 20079828076 else 35623767403),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:284533000000<=1000000*t+2284487*n+1142110*m-1125920*v-108072*z+117*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end x5
namespace x8
private theorem ufc0:affineMoments 1048575 3000 14235 3001=![4504501,9009002000,0,9446609767649000,0x12700dd5c4ae796ca,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3000 14235 14235=![38212118,299484394306,0,0x45baa40a7c80176,0xa3978c113345cc5672,0,0,0]:=by
 apply udB 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3000 14235 14236=![38215118,299527099306,0,0x45bd2faab77bcca,0xa3a064b09e4271ce4e,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 3000 14235 17236=![42715118,368086848806,4502249500,0x55b3a94b44bdf5a,0xdf2134c451b56e0bbc,0x406ea418a871e603e,70844020882000,6754499249500]:=by
 apply udB 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2999 14231 3000=![4501500,8999999000,0,9437169451425500,0x1269c3f9b95b28a2a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2999 14231 14232=![38191884,299259505160,0,0x45ad3c8245fa1fc,0xa36f293bd4616a97fa,0,0,0]:=by
 apply udB 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2999 14231 17230=![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 apply udB 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2999 14231 17231=![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4800 3000=52038721900/\localMoment 4800 3000=224615211223650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4800 2999=52025578600/\localMoment 4800 2999=224536973325850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4799 2999=52001281900/\localMoment 4799 2999=224398780662550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 4801 3000=52063031201/\localMoment 4801 3000=224753507569950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 6180 3000=91295568790/\localMoment 6180 3000=475537296877190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 6178 2999=91206267069/\localMoment 6178 2999=474917337023392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6000 3000=85527002500/\localMoment 6000 3000=435471746623250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 5997 2999=85410029497/\localMoment 5997 2999=434675651528758:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨4800,3000,1380,1200,1,14235,610565487,28268640003,247471923,5936200000000000000,199027933430,6002,51725236⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,946,11167826325,162,136,428029,9719007642,(if q=1 then 20884736815 else 36911072302),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:284598000000<=1000000*t+2276421*n+1138094*m-1113172*v-105408*z+125*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end x8
namespace x11
private theorem ufc0:affineMoments 1048575 2800 10855 2801=![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2800 10855 10855=![26479428,161320989556,0,0x258f78173a4cabc,0x43920ff177aae257a4,0,0,0]:=by
 apply udB 1048575 2800 10855 2801 4027 0 2800 0 2801 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2800 10855 10856=![26482228,161351383556,0,0x259147dda993924,0x4396dd03e93157d37c,0,0,0]:=by
 rw[show (10856:ℕ)=10855+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2800 10855 13656=![30402228,207563609756,3660626200,0x3053bdb2d7cf564,0x62a76989595e7dbb08,0x28cd35f4a76a2a9cc,44861888747200,5125791346200]:=by
 apply udB 1048575 2800 10855 10856 1400 1 2800 2 2798 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2799 10851 2800=![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2799 10851 10852=![26462974,161174847750,0,0x2586c2257862928,0x437d91e91d3d0691fe,0,0,0]:=by
 apply udB 1048575 2799 10851 2800 4026 0 2799 0 2800 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2799 10851 13650=![30380174,207337091150,3656706200,0x30463d4d8dc2e40,0x62829917c6ee1cdb62,0x28be31b698ffc611c,44797392990000,5118474013800]:=by
 apply udB 1048575 2799 10851 10852 1399 1 2798 2 2798 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2799 10851 13651=![30380174,207337091150,3656706200,0x30463d4d8dc2e40,0x62829917c6ee1cdb62,0x28be31b698ffc611c,44797392990000,5118474013800]:=by
 rw[show (13651:ℕ)=13650+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 3600 2800=25846188000/\localMoment 3600 2800=89680099325700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 3600 2799=25839385800/\localMoment 3600 2799=89645330500500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 3599 2799=25823148000/\localMoment 3599 2799=89572783698300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 3601 2800=25862435801/\localMoment 3601 2800=89752712370700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 4880 2800=51228127840/\localMoment 4880 2800=219550410151940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 4878 2799=51167250519/\localMoment 4878 2799=219202693355142:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 4500 2800=42735093450/\localMoment 4500 2800=172707249905400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 4497 2799=42659706447/\localMoment 4497 2799=172302908269708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨3600,2800,1280,900,1,10855,654007391,23743060803,231011923,5936200000000000000,128606506880,5602,38250456⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,883,11173132409,136,141,428024,9073922831,(if q=1 then 20244958088 else 35954048623),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:278959000000<=1000000*t+2137647*n+1068663*m-1070781*v-129025*z+104*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv hz hd mid ch row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end x11
namespace heavy
private theorem ufc0:affineMoments 1048575 2600 17917 2601=![3383901,5865428400,0,6150338651815800,0xa675ba3d75d3b3ee,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2600 17917 17917=![43213159,414453875422,0,0x607f596f213dbca,0x11b2ada93ef93b945d2,0,0,0]:=by
 apply udB 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2600 17917 17918=![43215759,414500459622,0,0x608220407997c36,0x11b36ffe28add05ec8e,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2600 17917 20518=![46595759,477990942522,2931022900,0x6f4a7320f516f06,0x15f144c2265e07382e0,0x333a73948ce308ec2,56326199402200,3811062102900]:=by
 apply udB 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2599 17913 2600=![3381300,5858665800,0,6143247561902100,0xa6343a0995d9244e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2599 17913 17914=![43190043,414157042208,0,0x606da81fadf59e3,0x11aea9eb18ba4c15c9a,0,0,0]:=by
 apply udB 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2599 17913 20512=![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 apply udB 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2599 17913 20513=![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 6200 2600=81944616000/\localMoment 6200 2600=415104864363150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6200 2599=81918911100/\localMoment 6200 2599=414943036959750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6199 2599=81890056000/\localMoment 6199 2599=414743216254850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 6550 2600=92366802425/\localMoment 6550 2600=489104791669700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 6548 2599=92276200374/\localMoment 6548 2599=488468537024202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7300 2600=116845471550/\localMoment 7300 2600=676353078219450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 7298 2599=116738632749/\localMoment 7298 2599=675536824246452:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 7750 2600=132936943025/\localMoment 7750 2600=808923538149300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 7747 2599=132782919022/\localMoment 7747 2599=807673826773658:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨6200,2600,1100,1550,350,17917,365101744,30621814999,414153399,5936200000000000000,191271395150,2065000,22496054175⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,1581,10768115015,182,92,428073,16250667965,(if q=1 then 27016685828 else 45909144655),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (row:297399000000<=1000000*t+2478426*n+1239127*m-1147673*v-72576*z+22780*E):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq ht hn hm hv he hd mid ch pl row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;> omega
end heavy
namespace neg
private theorem ufc0:affineMoments 1048575 3288 20239 3289=![5410405,11859607760,0,0x2c2e2fe8ab1ec8,0x1a99ff50b3a894a42,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3288 20239 20239=![61150480,667557984260,0,0x9b6d8355c1baed4,0x203f8bc945d333e786e,0,0,0]:=by
 apply udB 1048575 3288 20239 3289 8475 0 3288 0 3289 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3288 20239 20240=![61153768,667624530092,0,0x9b717abe251d178,0x2040c55dfb9c51b1c0a,0,0,0]:=by
 rw[show (20240:ℕ)=20239+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 3288 20239 23528=![66559240,782952977400,5927099500,0xb64b9557ab71a08,0x29019d6f72f88cc5d30,0x75f71487e945d90b6,129704199457280,9745632676780]:=by
 apply udB 1048575 3288 20239 20240 1644 1 3288 2 3286 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 3287 20235 3288=![5407116,11848793528,0,0x2c23dfb822a36c,0x1a91b7f1be198e4a2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3287 20235 20236=![61123666,667159000590,0,0x9b55bb558cd535c,0x20395ec50fed10d9a64,0,0,0]:=by
 apply udB 1048575 3287 20235 3288 8474 0 3287 0 3288 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 3287 20235 23522=![66525850,782393887858,5921694028,0xb62a42528eb28a8,0x28f7f0e490cd123c896,0x75d555a06d9fb8fee,129559262539832,9733783883252]:=by
 apply udB 1048575 3287 20235 20236 1643 1 3286 2 3286 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3287 20235 23523=![66525850,782393887858,5921694028,0xb62a42528eb28a8,0x28f7f0e490cd123c896,0x75d555a06d9fb8fee,129559262539832,9733783883252]:=by
 rw[show (23523:ℕ)=23522+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 6991 3288=128868654080/\localMoment 6991 3288=753978281657102:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6991 3287=128837355588/\localMoment 6991 3287=753744553882238:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6990 3287=128796793591/\localMoment 6990 3287=753423247361660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 6989 3287=128756238169/\localMoment 6989 3287=753102032759582:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 8376 3288=191374468600/\localMoment 8376 3288=1293210936552242:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 8374 3287=191227109139/\localMoment 8374 3287=1291890871210612:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 8343 3288=189738440668/\localMoment 8343 3288=1278043644228190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8340 3287=189542520166/\localMoment 8340 3287=1276278057195710:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def plan:Plan:=⟨6991,3288,1385,1352,0,20239,558770773,36099556087,270602399,5939900000000000000,330824058360,0,0⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];clear * - h;omega)
def witness (q:ℕ):CapWitness:=
 ⟨true,1034,11054419322,209,132,428033,10625570714,(if q=1 then 21677892884 else 38044117841),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (witness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem pass {q:ℕ} (hq:q=1\/q=2) {t n m v E z:ℤ} (w:Bounds t n m v E z)
 (room:0<=1787065694-t-3288*z-2770*(n+m+E)-66*v)
 (row:293775000000<=1000000*t+2438450*n+1219161*m-1153087*v-81240*z):plan.Pass q t n m v E z:=by
 obtain ⟨ht,hn,hm,hv,he,hz,hd,top,mid,ch,pl⟩:=w
 clear * - hq hn hm hv he hd top mid ch room row
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only [plan]
  constructor <;> norm_num <;> omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end neg
structure Misses (t n m v E z:ℤ):Prop where
 x10:1000000*t+2434298*n+1217079*m-1122903*v-74742*z+31034*E<295248000000
 ex75:1000000*t+2460846*n+1230349*m-1146553*v-75293*z+144*E<295894000000
 x16:1000000*t+2446384*n+1223102*m-1143624*v-74742*z+147*E<295432000000
 x18:1000000*t+2418879*n+1209322*m-1118652*v-76475*z+30003*E<294713000000
 y:1000000*t+2316888*n+1158323*m-1124016*v-98910*z+129*E<286555000000
 x5:1000000*t+2284487*n+1142110*m-1125920*v-108072*z+117*E<284533000000
 x8:1000000*t+2276421*n+1138094*m-1113172*v-105408*z+125*E<284598000000
 x11:1000000*t+2137647*n+1068663*m-1070781*v-129025*z+104*E<278959000000
 heavy:1000000*t+2478426*n+1239127*m-1147673*v-72576*z+22780*E<297399000000
 neg:1000000*t+2438450*n+1219161*m-1153087*v-81240*z<293775000000
 x19:1000000*t+2336795*n+1168273*m-1114047*v-90374*z+119*E<288783000000
 thin:100000000*t+213758822*n+106861078*m-107084527*v+5799*E-12903755*z<=27895651920759
end Invoice6477
end ujB
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uwG (u:G):Finset L:=
 (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset
private theorem jTu (u:E) (un:u≠0) (s:Finset L) (h:uwG (ext u) ⊆ s):
 (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem uCDh {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (Cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (On:rationalOdd (udN D)≠0):
 4*(1048576+spatialDegree (rationalOdd (udN D))) +
  spatialDegree A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ)<=
  4*spatialDegree (planeMap q*ud5 s q r) +
  4*spatialDegree (udG p q r)+2*spatialDegree A.P +
   4*spatialDegree A.discriminant+17*((D.n0+D.n1:ℕ):ℤ)-16*(D.n3:ℤ) +
    ((D.gj 2).natDegree:ℤ)/\
 19*(1048576+spatialDegree (rationalOdd (udN D))) +
  11*spatialDegree A.layer.next+7*((uby.denominator (D.gj 2)).natDegree:ℤ)<=
  19*spatialDegree (planeMap q*ud5 s q r) +
  19*spatialDegree (udG p q r)+5*spatialDegree A.P +
   28*spatialDegree A.discriminant+87*((D.n0+D.n1:ℕ):ℤ)-8*(D.n1:ℤ)-76*(D.n3:ℤ) +
    7*((D.gj 2).natDegree:ℤ)/\
 4*(1048576+spatialDegree (rationalOdd (udN D))) +
  2*spatialDegree A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ)<=
  4*spatialDegree (planeMap q*ud5 s q r) +
  4*spatialDegree (udG p q r)+spatialDegree A.P +
   6*spatialDegree A.discriminant+18*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)-17*(D.n3:ℤ) +
    ((D.gj 2).natDegree:ℤ):=by
 let a:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let u:=ud5 s q r
 let k:=udG p q r
 let set0:=((uwG (ext u) ∪ uwG (ext k)) ∪
  (uwG (ext A.P) ∪ uwG (ext A.discriminant))) ∪ ((uil D ∪ lead) ∪ (uwG (ext a) ∪ uwG (ext A.layer.next)))
 let set:=set0 ∪ ui8 D
 have one:ui8 D ⊆ set:=Finset.subset_union_right
 have uw:uwG (ext u) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have kw:uwG (ext k) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have pw:uwG (ext A.P) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have cw:uwG (ext A.discriminant) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have tw:uil D ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have lc:lead ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have ca:uwG (ext a) ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have cf:uwG (ext A.layer.next) ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have xs:=jTu A.layer.next A.layer.next_ne set cf
 have asum:=jTu a (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   lc
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];clear * - x;omega
 have row (x:L):=uCDn A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap primitive x
 have h:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2)
 change (∑ x∈set,(-19*ord x (ext u)+11*ord x (ext A.layer.next)+7*odd x))<=
  ∑ x∈set,(19*ord x (ext k)+5*ord x (ext A.P)+28*ord x (ext A.discriminant) +
   87*ucY D x-8*uem D x-76*udQ D x+7*ord x (ext a)) at h₂
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h₂
 change (∑ x∈set,(-4*ord x (ext u)+2*ord x (ext A.layer.next)+odd x))<=
  ∑ x∈set,(4*ord x (ext k)+ord x (ext A.P)+6*ord x (ext A.discriminant) +
   18*ucY D x-uem D x-17*udQ D x+ord x (ext a)) at h₃
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h₃
 change (∑ x∈set,(-4*ord x (ext u)+ord x (ext A.layer.next)+odd x))<=
  ∑ x∈set,(4*ord x (ext k)+2*ord x (ext A.P)+4*ord x (ext A.discriminant) +
   17*ucY D x-16*udQ D x+ord x (ext a)) at h
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h
 rw[jTu u (ukT s p0 q r q2 r2) set uw,
  jTu k (ukF s p q r p2 q2 r2) set kw,
  jTu A.P (A.P_ne_of_discriminant_ne Cn) set pw,
  jTu A.discriminant Cn set cw,
  uo9 D cap set tw] at h h₂ h₃
 rw[urE D set one] at h₂ h₃
 have hlow:=umP D set
 have un:=ukT s p0 q r q2 r2
 rw[uc8 (nz _ qn) un,spatialDegree_algebraMap,
  utm bn q qn q2 width On]
 refine ⟨?_,?_,?_⟩
 ·unfold z at h
  linarith only[h,hlow]
 ·unfold z at h₂
  linarith only[h₂,hlow]
 ·unfold z at h₃
  linarith only[h₃,hlow]
private theorem uCDq {t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc:ℤ}
 (hn0:0<=n0) (hn1:0<=n1) (hn3:0<=n3) (hz:0<=z)
 (hzCap:z<=a) (hl:l=n0+n1)
 (gateI:1000*t+1360*l<334037001+1053*n3)
 (h2:19*(1048576+phi)+11*d1+7*z<=19*e+19*k+5*dp+28*dc+87*l-8*n1-76*n3+7*a)
 (h3:4*(1048576+phi)+2*d1+z<=4*e+4*k+dp+6*dc+18*l-n1-17*n3+a)
 (u1B:1000*t+1300*(2*n0+n1)<=318339000+1197*n3)
 (ha:a<=t) (hh:h+2<=t) (heps:0<=eps)
 (hk:k+eps+5<=2*t) (hphi:2*phi+eps+3<=2*t)
 (hfdeg:phi=d1+2*dy) (hdy:0<=dy)
 (hP:2*dp<=a+h-d1-1) (hF:2*fo+1<=d1) (hC:4*dc<=d1+2*fo)
 (hR:524288+4*n3<=rho+k+3*l)
 (h10:4*(1048576+phi)+d1+z<=4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
 (hcomp:e<=phi+t-4\/e<=2*phi+2*eps-2)
 (hpol:e<=k\/e<=2*a+4*rho)
 (hsp:2*(a+rho+fo-d1-dy)<=t-2\/4*(a+rho+fo-d1-dy)<=2*(a+t-phi)-eps-7)
 (hfp:2*(dp+rho)<=2*dy+t-4\/4*(dp+rho)<=4*dy+2*(h+t-phi)-eps-7):
 278959*1000000<=1000000*t+2137647*n0+1068663*n1-1070781*n3-129025*z\/
 288783*1000000<=1000000*t+2336795*n0+1168273*n1-1114047*n3-90374*z\/
 290400902475<=1000000*t+2350477*n0+1175133*n1-1103560*n3-85519*z:=by
 by_cases row11:278959*1000000<=1000000*t+2137647*n0+1068663*n1-1070781*n3-129025*z
 ·exact Or.inl row11
 right
 by_cases row19:288783*1000000<=1000000*t+2336795*n0+1168273*n1-1114047*n3-90374*z
 ·exact Or.inl row19
 right
 have bound:79692483+32*n1+304*n3+28*z<=278*t+348*l:=by
  have debt:19*(1048576+phi)+11*d1+7*z<=19*e+19*k+5*dp+7*(d1+2*fo)+87*l-8*n1-76*n3+7*a:=by
   clear * - h2 hC;omega
  subst phi
  rcases hcomp with c|c
  ·linarith only[debt,ha,hh,heps,hk,hphi,hdy,hP,hF,c]
  rcases hpol with p|p
  ·linarith only[debt,ha,hh,heps,hk,hdy,hP,hF,c,p]
  rcases hsp with s|s<;>rcases hfp with f|f<;>
   linarith only[debt,ha,hh,hk,hphi,hdy,hP,c,p,s,f]
 clear * - bound hl hn0 hn1 hn3 row11 row19;omega
def ziJ (D:ubN):Prop:=
 27210548828190<100000000*((D.W_F:ℤ)-5242874)+192752603*(D.n0:ℤ)+96311776*(D.n1:ℤ)-96330547*(D.n3:ℤ)-57034*(ucu.nativeExceptional D:ℤ)-17130455*((uby.denominator (D.gj 2)).natDegree:ℤ)
def zda (D:ubN):Prop:=
 273700000000<=1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.nativeExceptional D:ℤ)-163876*((uby.denominator (D.gj 2)).natDegree:ℤ)
def wuM (D:ubN):Prop:=
 28593096706359<100000000*((D.W_F:ℤ)-5242874)+228473269*(D.n0:ℤ)+114222381*(D.n1:ℤ)-110065081*(D.n3:ℤ)-9932674*((uby.denominator (D.gj 2)).natDegree:ℤ)+9621*(ucu.nativeExceptional D:ℤ)
def wta (D:ubN):Prop:=
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)<=1591488064/\
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)+2795*((uby.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)<=1591488065/\
 28404358456737<100000000*((D.W_F:ℤ)-5242874)+227735768*(D.n0:ℤ)+113851811*(D.n1:ℤ)-115990465*(D.n3:ℤ)-11296765*((uby.denominator (D.gj 2)).natDegree:ℤ)+6732*(ucu.nativeExceptional D:ℤ)
def zjj (D:ubN):Prop:=
 27611093253197<100000000*((D.W_F:ℤ)-5242874)+206224016*(D.n0:ℤ)+103087036*(D.n1:ℤ)-102644240*(D.n3:ℤ)+4259*(ucu.nativeExceptional D:ℤ)-14554074*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAYi (D:ubN):Prop:=
 274300000000<=1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAZA (D:ubN):Prop:=
 282503000000<=1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)
def Fhg (D:ubN):Prop:=
 286690184010<=1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-
  1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)
def FQN (D:ubN):Prop:=
 285987039201<=1000000*((D.W_F:ℤ)-5242874)+2277384*(D.n0:ℤ)+1138549*(D.n1:ℤ)-
  1095446*(D.n3:ℤ)-99008*((uby.denominator (D.gj 2)).natDegree:ℤ)
def Fs8 (D:ubN):Prop:=
 279861165893<=1000000*((D.W_F:ℤ)-5242874)+2143824*(D.n0:ℤ)+1071734*(D.n1:ℤ)-
  1075335*(D.n3:ℤ)-123822*((uby.denominator (D.gj 2)).natDegree:ℤ)
def XnC (D:ubN):Prop:=
 0<=1327400429-1*((D.W_F:ℤ)-5242874)-2330*(D.n0:ℤ)-2330*(D.n1:ℤ)-504*(D.n3:ℤ)-1674*(ucu.nativeExceptional D:ℤ)-2622*((uby.denominator (D.gj 2)).natDegree:ℤ)/\
 1<=-28853892605047+100000000*((D.W_F:ℤ)-5242874)+232465859*(D.n0:ℤ)+116219189*(D.n1:ℤ)-110420642*(D.n3:ℤ)+1942065*(ucu.nativeExceptional D:ℤ)-9098323*((uby.denominator (D.gj 2)).natDegree:ℤ)
def XiP (D:ubN):Prop:=
 0<=1263456215-1*((D.W_F:ℤ)-5242874)-2238*(D.n0:ℤ)-2238*(D.n1:ℤ)-530*(D.n3:ℤ)-1576*(ucu.nativeExceptional D:ℤ)-2510*((uby.denominator (D.gj 2)).natDegree:ℤ)/\
 1<=-28830782222384+100000000*((D.W_F:ℤ)-5242874)+231626653*(D.n0:ℤ)+115798851*(D.n1:ℤ)-110058909*(D.n3:ℤ)+1937463*(ucu.nativeExceptional D:ℤ)-9166354*((uby.denominator (D.gj 2)).natDegree:ℤ)
def u9r (D:ubN):Prop:=
 289020414745<=1000000*((D.W_F:ℤ)-5242874)+2308008*(D.n0:ℤ)+1153875*(D.n1:ℤ)-
  1087569*(D.n3:ℤ)-89769*((uby.denominator (D.gj 2)).natDegree:ℤ)
def FOZ (D:ubN):Prop:=
 2388*((D.n0:ℤ)+(D.n1:ℤ))+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)<=620832000/\
 282986201377<=1000000*((D.W_F:ℤ)-5242874)+2221727*(D.n0:ℤ)+1110712*(D.n1:ℤ)-
  1106960*(D.n3:ℤ)-110208*((uby.denominator (D.gj 2)).natDegree:ℤ)
def zbZ (D:ubN):Prop:=
 2372*((D.n0:ℤ)+(D.n1:ℤ))+2770*((uby.denominator (D.gj 2)).natDegree:ℤ)<=567090294/\
 278738505305<=1000000*((D.W_F:ℤ)-5242874)+2110680*(D.n0:ℤ)+1055170*(D.n1:ℤ)-
  1040835*(D.n3:ℤ)-129311*((uby.denominator (D.gj 2)).natDegree:ℤ)
def nqFourPrice (D:ubN):Prop:=
 285941782302<=1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-
  1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)
def cross22Price (D:ubN):Prop:=
 291782578249<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
  1093916*(D.n3:ℤ)-82106*((uby.denominator (D.gj 2)).natDegree:ℤ)
def savedTail (D:ubN):Prop:=
 925483*((D.W_F:ℤ)-5242874)+1209020*((D.n0:ℤ)+(D.n1:ℤ))+33050*((ucu.nativeExceptional D:ℤ)+(D.n3:ℤ))<295234000000+1142317*(D.n3:ℤ)
def Line60 (D:ubN):Prop:=
 29357061580561<100000000*((D.W_F:ℤ)-5242874)+238909227*(D.n0:ℤ)+119442645*(D.n1:ℤ)-
  110074443*(D.n3:ℤ)-7755673*((uby.denominator (D.gj 2)).natDegree:ℤ)
theorem uCDm {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (p0:s.P0≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334037001+1053*(D.n3:ℤ))
 (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ))
 (cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (On:rationalOdd (udN D)≠0):
 278959*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-1070781*(D.n3:ℤ)-129025*((uby.denominator (D.gj 2)).natDegree:ℤ)\/
 288783*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-1114047*(D.n3:ℤ)-90374*((uby.denominator (D.gj 2)).natDegree:ℤ)\/
 290400902475<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
  1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let dc:=spatialDegree A.discriminant
 have bn:D.gj 1≠0:=fun z=>p0 (uAVd s z)
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  have w:(wY:ℤ)=1048575:=by decide
  unfold t;clear * - u qdeg w;omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t;clear * - h;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;clear * - h;omega
  unfold a t;clear * - e w0;omega
 have hCap:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;clear * - h;omega
  unfold h t;clear * - e w0;omega
 have ⟨Rn,Rlo⟩:=uAii s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 obtain ⟨fin10,fin2,fin3⟩:=uCDh A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap primitive width On
 have Pcap:2*dp<=a+h-d₁-1:=by
  have hh:=A.uAeb bn (A.P_ne_of_discriminant_ne cn)
  change 2*dp<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
  unfold a h;linarith only[hh]
 have Fcap:2*fo+1<=d₁:=u5M _ A.nextOdd_ne
 have Ccap:4*dc<=d₁+2*fo:=A.uBlw cn
 have companion:e<=φ+t-4\/e<=2*φ+2*ε-2:=by
  have rcap:=uAGm s r r2
  exact uAGp s q r qn uN qdeg rcap
 let bPol:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
 have cnPol:=nz _ (C_ne_zero.mpr ue4.2.1)
 have anPol:=nz _ D.ucc
 have relPol:E₀=Kd+bPol:=utn s p q r p2 q2 r2 R T norm
 have bdegPol:spatialDegree bPol=2*a+4*ρ:=by
  unfold bPol
  rw[uc8 (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
   uc8 cnPol (pow_ne_zero _ anPol),udA anPol,udA Rn,
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  push_cast;simp only[a,ρ,zero_add]
 have polar:e<=k\/e<=2*a+4*ρ:=by
  have hd:=ukm (relPol ▸ EN)
  rw[<- relPol,bdegPol] at hd
  exact le_max_iff.mp hd
 have plane:2*(dp+ρ)<=2*dy+t-4\/4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=
  A.uAec bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
 have zCap:((uby.denominator (D.gj 2)).natDegree:ℤ)<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.denominator (D.gj 2)≠0:=
   fun h=>D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold a
  clear * - hd;omega
 have row:=uCDq (t:=t) (z:=((uby.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
  zCap (by simp[l]) gateI fin2 fin3 u1B aCap hCap (le_max_left 0 _) kcap phiCap fdeg (by unfold dy;positivity)
  Pcap Fcap Ccap Rlo fin10 companion polar (A.uBFg bn qn Rn p2 q2 width) plane
 exact row
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucP
open ucB ubl
open ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 1950000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
private theorem uCrT {D:ubN} (S:ubh D) (n d:K[X])
 (dn:d≠0) (rep:planeValue S=planeMap n/planeMap d):
 (D.Az.card:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575)+
  ((D.a0+D.a1:ℕ):ℤ)+(u4v D n d).card:=by
 let diff:=d*D.P+n
 let low:=(Finset.univ:Finset I)\ugY D
 let highFits:=D.Az\low
 let good:=highFits\u4v D n d
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have df:diff≠0:=by
  intro z
  have nForm:n=d*D.P:=by
   unfold diff at z
   exact (eq_neg_of_add_eq_zero_right z).trans (CharTwo.neg_eq _)
  have vForm:planeValue S=planeMap D.P:=by
   rw[rep,nForm,map_mul]
   field_simp[nz _ dn]<;>ring
  let δ:=S.p.comp (X^2)
  have δn:δ≠0:=fun e=>S.hp ((uhb _).mp e)
  change planeMap S.R/planeMap δ=planeMap D.P at vForm
  have Ve:=(div_eq_iff (nz _ δn)).mp vForm
  apply S.UP_ne_zero
  change δ*D.P+S.R=0
  apply IsFractionRing.injective K[X] E
  rw[map_add,map_mul,map_zero,Ve]
  linear_combination CharTwo.two_eq_zero (R:=E)*planeMap δ*planeMap D.P
 have roots (i:I) (hi:i∈good):(X-C (BinaryIRSProfile.domain i))^1∣diff:=by
  obtain ⟨h,nMiss⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨fit,notLow⟩:=Finset.mem_sdiff.mp h
  have high:i∈ugY D:=by
   by_contra h
   exact notLow (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  have matched:n.eval (BinaryIRSProfile.domain i)=D.y i*d.eval (BinaryIRSProfile.domain i):=by
   by_contra neu
   exact nMiss (Finset.mem_filter.mpr ⟨high,neu⟩)
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  change diff.eval (BinaryIRSProfile.domain i)=0
  unfold diff
  rw[eval_add,eval_mul,D.hagree i fit,matched,mul_comm (d.eval (BinaryIRSProfile.domain i)),CharTwo.add_self_eq_zero]
 have rootCount:=utE good BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  diff df (fun _=>1) roots
 simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
 have lowFits:(D.Az ∩ low).card<=D.a0+D.a1:=by
  have sub:D.Az ∩ low ⊆ (D.Az.filter fun i=>D.k i=0) ∪
   (D.Az.filter fun i=>D.k i=1):=by
   intro i hi
   obtain ⟨hit,lo⟩:=Finset.mem_inter.mp hi
   have small:D.k i<2:=by
    by_contra! h
    exact (Finset.mem_sdiff.mp lo).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   simp only[Finset.mem_union,Finset.mem_filter,hit,true_and]
   clear * - small;omega
  have card₀:(D.Az.filter fun i=>D.k i=0).card=D.a0:=by
   unfold ubN.a0
   congr 1
  have card₁:(D.Az.filter fun i=>D.k i=1).card=D.a1:=by
   unfold ubN.a1
   congr 1
  rw[<- card₀,<- card₁]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le
   (D.Az.filter fun i=>D.k i=0) (D.Az.filter fun i=>D.k i=1))
 have count₁:highFits.card+(D.Az ∩ low).card=D.Az.card:=
  Finset.card_sdiff_add_card_inter D.Az low
 have count₂:highFits.card<=good.card+(u4v D n d).card:=Finset.card_le_card_sdiff_add_card
 have vD:(n.natDegree:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575):=by
  by_cases nn:n=0
  ·rw[nn,natDegree_zero];clear * - d;omega
  have g:=congrArg spatialDegree rep
  rw[ufz (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  clear * - g;omega
 have p:=(natDegree_add_le (d*D.P) n)
 have e:=natDegree_mul_le (p:=d) (q:=D.P)
 have cap:=D.hPdeg
 change D.P.natDegree<=1048575 at cap
 change diff.natDegree<=max (d*D.P).natDegree n.natDegree at p
 clear * - p e cap vD count₁ count₂ lowFits rootCount
 omega
section
open udk
set_option maxHeartbeats 2000000
/-- The nonflat ratio estimate at the same width used by the square branch.
    Only the strict degree comparison in the proof of qDegree uses the width. -/
private theorem uCaK77 {D:ubN} (S:ubh D) (p0:S.P0=0)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (q r:K[X]) (qn:q≠0)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (O_ne:rationalOdd (udN D)≠0)
 (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (udN D))
 (nonflat:rationalDerivative ratioRoot≠0):Nonempty (wv7 S q):=by
 let f:=udN D
 let O:=rationalOdd f
 let φ:=spatialDegree O
 let t:ℤ:=D.W_F-5242874
 let ell:ℤ:=D.n0+D.n1
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have nz (p:K[X]) (pn:p≠0):planeMap p≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:Ndom≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have Mne:=nz _ Mn
 have abn:a*b≠0:=mul_ne_zero D.ucc bn
 have fne:f≠0:=div_ne_zero (nz _ abn) Mne
 have qne:=nz _ qn
 have lamCoeffNe:=ue4.2.1
 let lam:=planeMap (C (Ndom.coeff 1))
 have lamNe:=nz _ (C_ne_zero.mpr lamCoeffNe)
 have lamDegree:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qSq:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=by
  have eq:planeMap (a*b)=planeMap Ndom*f:=by
   unfold f udN a b
   field_simp
  rw[<-map_pow,q2,<-ufU]
  change rationalDerivative (planeMap (a*b))=_
  rw[eq,ugO,ufU,ue4.1]
  rfl
 have fw:spatialDegree f<=2*t-2:=by
  have la:=D.uh3 2
  have lb:=D.uh3 1
  have lo:=D.hWF_lo
  change a.natDegree<=D.W_F+1-5242875 at la
  change b.natDegree<=D.W_F+1-3145725 at lb
  change 5242875<=D.W_F+1 at lo
  have productDegree:(a*b).natDegree=a.natDegree+b.natDegree:=natDegree_mul D.ucc bn
  change spatialDegree (planeMap (a*b)/planeMap Ndom)<=_
  rw[ufz (nz _ abn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,
   udu,productDegree]
  dsimp only[t];omega
 have lower: -ell<=φ:=by
  let high:=(ugY D).map BinaryIRSProfile.domain
  have hw (x:K) (hx:x∈high):(a*b).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   unfold b
   rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have hM (x:K) (hx:x∈high):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact ujw i
  have n:=uAcv (a*b) Ndom Mn O O_ne rfl high hw hM
  simp only[high,Finset.card_map,uk0,udu] at n
  change (((D.n2+D.n3):ℕ):ℤ)<=(2097152:ℤ)+φ at n
  have partition:=D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at partition
  dsimp only[ell]
  omega
 have qDegree:(q.natDegree:ℤ)=1048576+φ:=by
  have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
   rw[uc8 lamNe fne,lamDegree,zero_add,uc8 Mne (pow_ne_zero 2 O_ne),
    spatialDegree_algebraMap,udu,udA O_ne,Nat.cast_ofNat]
   change D.W_F+1-5242875+2*(D.n0+D.n1)<529399 at width
   have lo:=D.hWF_lo
   change 5242875<=D.W_F+1 at lo
   dsimp only[ell,t] at lower fw
   change spatialDegree f<2097152+2*φ
   omega
  have e:=(usV (mul_ne_zero lamNe fne) (mul_ne_zero Mne (pow_ne_zero 2 O_ne)) dom).2
  rw[<-qSq,udA qne,spatialDegree_algebraMap,
   uc8 Mne (pow_ne_zero 2 O_ne),udA O_ne,spatialDegree_algebraMap,udu] at e
  change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*φ at e
  omega
 obtain ⟨d,e,en,cop,re⟩:=uASm ratioRoot
 have dne:d≠0:=by
  intro z
  have r:=ratio
  rw[re,z,map_zero,zero_div,zero_pow (by decide)] at r
  exact div_ne_zero qne O_ne r.symm
 have diff:(d*e).derivative≠0:=fun h=>nonflat (re.symm ▸ (uBVG en).mpr h)
 let O₀:=O/(planeMap e)^2
 have O₀n:O₀≠0:=div_ne_zero O_ne (pow_ne_zero 2 (nz _ en))
 have qform:planeMap q=O₀*(planeMap d)^2:=by
  rw[re,div_pow] at ratio
  have h:=(div_eq_iff O_ne).mp ratio.symm
  unfold O₀
  rw[h]
  ring
 obtain ⟨A,An,Af,highRoots,_⟩:=uCZi q d e 2 dne en cop O_ne qform
 let Y₀:=Ndom*e^4+d^4
 have Yd:Y₀.derivative=C (Ndom.coeff 1)*e^4:=by
  unfold Y₀
  rw[derivative_add,derivative_mul,ufG,ufG,ue4.1,mul_zero,add_zero,add_zero]
 have Yn:Y₀≠0:=fun z=>by
  rw[z,derivative_zero] at Yd
  exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero 4 en) Yd.symm
 have yf:lam*f=O₀^2*planeMap Y₀:=by
  have e₀:O₀^2*(planeMap e)^4=O^2:=by
   unfold O₀
   field_simp[nz _ en]
  rw[qform,mul_pow] at qSq
  simp only[Y₀,map_add,map_mul,map_pow]
  linear_combination -qSq+planeMap Ndom*e₀-
   CharTwo.two_eq_zero (R:=E)*planeMap Ndom*O₀^2*(planeMap e)^4
 have O₀deg:spatialDegree O₀=φ-2*(e.natDegree:ℤ):=by
  unfold O₀
  rw[ufz O_ne (pow_ne_zero 2 (nz _ en)),udA (nz _ en),spatialDegree_algebraMap]
  simp only[φ,O,f,Nat.cast_ofNat]
 have ye:=congrArg spatialDegree yf
 rw[uc8 lamNe fne,lamDegree,zero_add,uc8 (pow_ne_zero 2 O₀n) (nz _ Yn),
  udA O₀n,O₀deg,spatialDegree_algebraMap,Nat.cast_ofNat] at ye
 have Ylow:4*e.natDegree+1<=Y₀.natDegree:=by
  have d:Y₀.derivative≠0:=by rw[Yd];exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en)
  have ld:Y₀.natDegree≠0:=fun z=>d (derivative_of_natDegree_zero z)
  have h:=natDegree_derivative_lt ld
  rw[Yd,natDegree_mul (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en),natDegree_C,natDegree_pow,zero_add] at h
  omega
 have phiUpper:φ<=t:=by omega
 obtain ⟨low,high,low0,low4,hd,split⟩:=usP 2 (by decide)
 have dCap:=uASE 2 Ndom low high d e Y₀ ⟨low0,low4⟩ en hd split rfl
 change (d*e).derivative.natDegree<=e.natDegree+Y₀.natDegree/4 at dCap
 have degBound:2*((d*e).derivative.natDegree:ℤ)+φ<=4*(e.natDegree:ℤ)+t:=by omega
 have planeBound:5*max 0 (spatialDegree (planeValue S)-1048575)<=2*(t-φ):=by
  by_cases z:planeValue S=0
  ·simp[z,spatialDegree]
   omega
  have Rn:planeMap r≠0:=by
   have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
    (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
   rw[centre]
   exact mul_ne_zero qne (pow_ne_zero 2 z)
  have e:=uy7 S 1 0
  rw[<-r2,map_pow] at e
  let product:=b*((D.Pj 0).comp (X^2))+c*((D.Pj 1).comp (X^2))
  change (planeMap r)^2*planeValue S=planeMap product at e
  have Edeg:=congrArg spatialDegree e
  have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
   (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
  rw[uc8 (pow_ne_zero 2 Rn) z,udA Rn,centre,
   uc8 qne (pow_ne_zero 2 z),udA z,spatialDegree_algebraMap,
   spatialDegree_algebraMap,qDegree] at Edeg
  have pb:=D.ulA 1
  have pc:=D.ulA 0
  have lb:=D.uh3 1
  have lc:=D.uh3 0
  change 2*(D.Pj 1).natDegree<=D.W_F-2097150 at pb
  change 2*(D.Pj 0).natDegree<=D.W_F at pc
  change b.natDegree<=D.W_F+1-3145725 at lb
  change c.natDegree<=D.W_F+1-1048575 at lc
  have dProduct:(product.natDegree:ℤ)<=7340024+2*t:=by
   unfold product
   have le:=natDegree_add_le (b*(D.Pj 0).comp (X^2)) (c*(D.Pj 1).comp (X^2))
   have left:=natDegree_mul_le (p:=b) (q:=(D.Pj 0).comp (X^2))
   have right:=natDegree_mul_le (p:=c) (q:=(D.Pj 1).comp (X^2))
   rw[ujX] at left right
   have low:=D.hWF_lo
   change 5242875<=D.W_F+1 at low
   dsimp only[t]
   omega
  norm_num only [Nat.cast_ofNat] at Edeg
  omega
 have triple (i:I) (hi:3<=D.k i):2<=A.rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  have mid:3<=b.rootMultiplicity x:=by
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=b.rootMultiplicity x at h
   omega
  have mx:Ndom.eval x=0:=ujw i
  have lo:0<Ndom.rootMultiplicity x:=(rootMultiplicity_pos Mn).mpr mx
  have yl:Y₀.rootMultiplicity x<=1:=by
   by_cases hy:Y₀.eval x=0
   ·have dx:d.eval x=0:=by
     simp only[Y₀,eval_add,eval_mul,eval_pow,mx,zero_mul,zero_add] at hy
     exact eq_zero_of_pow_eq_zero hy
    have ex:e.eval x≠0:=by
     intro ex
     obtain ⟨B,G,bez⟩:=cop
     have h:=congrArg (eval x) bez
     rw[eval_add,eval_mul,eval_mul,eval_one,dx,ex,mul_zero,mul_zero,add_zero] at h
     exact zero_ne_one h
    have nd:Y₀.derivative.eval x≠0:=by
     rw[Yd,eval_mul,eval_C,eval_pow]
     exact mul_ne_zero lamCoeffNe (pow_ne_zero _ ex)
    have nn:Y₀.derivative≠0:=fun h=>nd (by rw[h,eval_zero])
    have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Y₀ x nn
    rw[rootMultiplicity_eq_zero nd] at h
    omega
   ·rw[rootMultiplicity_eq_zero hy];omega
  have relation:C (Ndom.coeff 1)*(a*b)*Ndom=A^2*Y₀:=by
   apply IsFractionRing.injective K[X] E
   change lam*(planeMap (a*b)/planeMap Ndom)=O₀^2*planeMap Y₀ at yf
   change planeMap (C (Ndom.coeff 1)*(a*b)*Ndom)=planeMap (A^2*Y₀)
   change O₀=planeMap A/planeMap Ndom at Af
   rw[Af] at yf
   unfold lam at yf
   simp only [map_mul,map_pow] at yf ⊢
   field_simp [Mne] at yf
   linear_combination yf
  have eq:=congrArg (rootMultiplicity x) relation
  rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn) Mn),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn),rootMultiplicity_mul abn,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 An) Yn),pow_two,
   rootMultiplicity_mul (mul_ne_zero An An)] at eq
  change 2<=A.rootMultiplicity x
  omega
 exact ⟨⟨d,e,A,dne,en,An,cop,diff,by rw[qform,<-Af],highRoots,triple,by rw[<-Af];exact O₀deg,
  degBound,phiUpper,planeBound⟩⟩
end
theorem uCa3 {D:ubN} (S:ubh D)
 (p0:S.P0=0) (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (gap:udD.G_val D.W_F D.k D.Az<82301) (few:D.Az.card<=1483004)
 (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (udN D))
 (nonflat:rationalDerivative ratioRoot≠0) (small: ∀ i,D.k i<=3):False:=by
 have On:rationalOdd (udN D)≠0:=by
  intro z
  rw[z,div_zero] at ratio
  have h:=sq_eq_zero_iff.mp ratio
  apply nonflat
  rw[h]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399:=width
 obtain ⟨data⟩:=uCaK77 S p0 bn width74 q r qn q2 r2 On ratioRoot ratio nonflat
 obtain ⟨n,d,dn,cop,rep⟩:=uASm (planeValue S)
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:Ndom≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;clear * - h;omega
 have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mn)
  (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
 have cost:=uCaJ S q data bn qn p r n d dn cop rep p2 q2 r2 centre small
 have count:=uCrT S n d dn rep
 have fit:=D.hAz_card
 change 1476740<=D.Az.card at fit
 have lo:=D.hWF_lo
 change 5242875<=D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<529399 at width
 rw[gap_native] at gap
 have sum:=D.u9z
 obtain ⟨a0,a1,_,a3⟩:=D.a_le_n
 clear * - cost count fit lo width gap sum a0 a1 a3 few
 omega
theorem uCa5 {D:ubN} (S:ubh D)
 (p0:S.P0=0) (bn:D.gj 1≠0)
 (high:utS D)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (gap:udD.G_val D.W_F D.k D.Az<82301) (few:D.Az.card<=1483004)
 (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (small: ∀ i,D.k i<=3):(∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r):=by
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399:=width
 rcases uCa2 S p0 bn high width74 p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
 ·exact Or.inl sq
 ·exact (uCa3 S p0 bn width gap few p q r qn p2 q2 r2 L eq nf small).elim
 ·exact Or.inr data
theorem uCWN {u₀ u₁:I->K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
 {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
 (low:LowRepresentative native) (geometry:ujF.Geometry f)
 (plane6410:f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<529399)
 (gap:udD.G_val f.WF f.k Az<82301) (window:ResidualWindow f)
 (gap49:428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1->
  udD.G_val f.WF f.k Az+((Az.card-1476740:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44000-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3))
 (S:ubh native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
 (cross:ubQ.upf native.D):
 let D:=native.D
 ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative/\
  q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative/\
  ((∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r)):=by
 obtain ⟨high,width74⟩:=uAGn native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geometry
 specialize high cross
 have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<529399:=by
  have tight:=geometry.plane6408
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1]
  norm_num[wY]
  clear * - tight;omega
 have gapD:udD.G_val native.D.W_F native.D.k native.D.Az<82301:=by
  rw[native.weight,native.orders,native.fitSet]
  exact gap
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN bn width74
 exact ⟨p,q,r,qn,p2,q2,r2,uCa5 S p0 bn high width gapD low.shell p q r qn p2 q2 r2 low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 1950000
theorem uDeC (input:NativeInputs A r) (tickets:Bill77.Unpaid77 A B r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
 (e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (gate:StableGuard63 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (base:Core48 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)):
 wdA (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
 (Fits60 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r):=by
 have no:¬terminalPrices (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
  rintro (t|t|t)
  ·exact (not_le.mpr base.op3) t
  ·exact (not_le.mpr base.op2) t
  exact (not_le.mpr base.op1) t
 have hs:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ):=by
  have h:=base.short39
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have ht:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ):=by
  have h:=base.tight42
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 obtain ⟨_,proof⟩:=(uBPA77 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  free input zero nb hs ht gate tickets e8gate).resolve_left no
 rcases proof with proof|route
 ·simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at proof
  have fit:=uDeF (back:=(ujD D 1 1:ℚ)) base (uAig input zero) gate
   (by first | exact proof | exact proof.forget)
  exact ⟨fit.uBPO base.uii.n3,.inl fit⟩
 have ws:=route.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 dsimp only at ws
 simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
 exact ⟨uBXe (P:=128) (by decide) (by unfold ube.ubf.uwV;decide) (uAig input zero) gate base.uii route.1 route.2.1 rfl ws,.inr route⟩
theorem uDeE [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (hp:T60.uoJ A B r)
 (gate:StableGuard63 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (base:weY (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)):
 wdA (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have pay:=hp 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 simp only[natDegree_one,Nat.cast_zero] at pay
 exact T60.MoveProof69.fit base gate pay
end ProximityPrize.SubmissionBinaryLower.ucl
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK ubY
open udD (G_val)
open ucg (count)
open ucP udR uby
open ujF ubQ ucB
open scoped Classical BigOperators
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 1950000
set_option maxRecDepth 12400
def zgt:Prop:=
 ∀ {u₀ u₁:I->K} {q:ℕ},q=1\/q=2->∀ f:Model u₀ u₁ q,
  ResidualWindow f->Geometry f->DerivativeGate f->
  (f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)->
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))->
   (∀ z∈S,G_val f.WF f.k (Az z)<82301)->
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d->
    ∀ s:ubh d.D,s.P0=0->d.D.gj 1≠0->
     rationalDerivative (udN d.D)=0->upf d.D->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den->
     (denominator (d.D.gj 2)).natDegree=den.natDegree->
     FamilyPayment u₀ u₁ q S P Az (uhT q)
open ubQ.ub2 udk uee uea
open ubY.ubh
private theorem uCGX (wf n m z v:ℕ)
 (part:n+m+z+v=2097152)
 (old: ¬7*wf+2097152+8<8*(z+2*v)+3*v+23*1048575):
 2097163+11*v<=7*(wf+1-5*1048575)+8*(n+m):=by clear * - part old;omega
private theorem uCGZ {D:ubN} {s:ubh D} (ng: ¬ u1W s):
 ¬7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY:=by
 intro num
 exact ng (uCcx s (uCaD s num))
private theorem uCGY {D:ubN} {s:ubh D} (ng: ¬ u1W s):
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1):=
 uCGX _ _ _ _ _ D.n_sum_eq_N (uCGZ ng)
private theorem uCGa {D:ubN} (cross:upf D) {s:ubh D}
 (p0:s.P0≠0) (mid:D.gj 1≠0) (ng: ¬ u1W s)
 (wronskians:D.gj 1≠0->∃ p qWr r:K[X],qWr≠0/\
  p^2=(D.gj 2*D.gj 0).derivative/\qWr^2=(D.gj 2*D.gj 1).derivative/\
  r^2=(D.gj 1*D.gj 0).derivative)
 (obj: ¬ ujH D)
 (sh:1000*cost D+1300*(2*D.n0+D.n1)<=318339000+1197*D.n3)
 (sh41b:1000*cost D+1278*(2*D.n0+D.n1)<=317345000+1210*D.n3)
 (wr72:1000*cost D+1275*(2*D.n0+D.n1)<=317447000+1200*D.n3)
 (sh63:1000*cost D+1266*(2*D.n0+D.n1)<=317735000+1186*D.n3):uAYD s:=by
 obtain ⟨κ,kd,mh⟩:=u7l
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians mid
 obtain ⟨twin⟩:=twin47 cross s p Q r κ p0 p2 q2 r2 mid qn (by clear * - sh41b;omega)
  (by clear * - wr72;omega) (by clear * - sh63;omega) mh kd
  (fun h=>ng ⟨κ,kd,mh,h⟩)
 exact ⟨twin,obj,uCGY ng,sh,mid,sh41b⟩
private theorem uCGM {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I}
 (window:ResidualWindow f) (gates:Geometry f)
 (d:NativeAt f z P Az) (low:LowRepresentative d) (s:ubh d.D)
 (wronskians:d.D.gj 1≠0->∃ p qWr r:K[X],qWr≠0/\
  p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative/\
  r^2=(d.D.gj 1*d.D.gj 0).derivative)
 (obj: ¬ ujH d.D) (cross:upf d.D):
 u1W s\/uAYD s:=by
 rcases gates.fourth d low.orderCap cross s with gate|⟨p0,_,mid,ng⟩
 ·exact Or.inl gate
 ·right
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have sh:1000*cost d.D+1300*(2*d.D.n0+d.D.n1)<=318339000+1197*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short39
   clear*-sh
   omega
  have sh41b:1000*cost d.D+1278*(2*d.D.n0+d.D.n1)<=317345000+1210*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short41b
   clear*-sh
   omega
  have wr72:1000*cost d.D+1275*(2*d.D.n0+d.D.n1)<=317447000+1200*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.wr72
   clear*-sh
   omega
  have sh63:1000*cost d.D+1266*(2*d.D.n0+d.D.n1)<=317735000+1186*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short63
   clear*-sh
   omega
  exact uCGa cross p0 mid ng wronskians obj sh sh41b wr72 sh63
open ucg udj ujF ucu ucF in
private theorem uCiD {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (untame: ¬(qEH d.D/\ujB.savedTail d.D)):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold qEH ujB.savedTail at untame
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at untame
 rcases FuG hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have hn:=Int.natCast_nonneg (count f.k 0)
 have hm:=Int.natCast_nonneg (count f.k 1)
 have hv:=Int.natCast_nonneg (count f.k 3)
 have he:=Int.natCast_nonneg (exceptionalCount f)
 have hz:=Int.natCast_nonneg den.natDegree
 have ht:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have pass:u51.udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree:=by
  by_cases bound:1000000*((f.WF:ℤ)-5242874)+2418280*(count f.k 0:ℤ)+1209020*(count f.k 1:ℤ)-
   1109267*(count f.k 3:ℤ)-74517*(den.natDegree:ℤ)+33050*(exceptionalCount f:ℤ)<295234*1000000
  ·have projected:=u51.save2 _ _ _ _ _ _ hn ht bound
   exact u51.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz
    (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
    (by clear * - tight42 wl;omega) (by clear * - upper;omega) ht saved
    (le_of_not_gt (fun h=>untame ⟨h,projected⟩))
  ·exact u51.uBjV q hq _ _ _ _ _ _ hn hm hv he hz
    (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
    (by clear * - tight42 wl;omega) (by clear * - upper;omega) ht saved (le_of_not_gt bound)
 exact finishTicket (u51.ugZ hq f window cap upper (by clear * - ev;omega) den red S P Az native gap pass) (by decide)
open ucg udj ujF ucu ucF in
private theorem uCh2 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (row:ujB.Line60 d.D):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.Line60 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 rcases FuG hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=uAYl.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
  (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega) saved row
 exact finishTicket (uAYl.ugZ hq f window cap upper (by clear * - ev;omega) den red S P Az native gap pass) (by decide)
open ujB.Invoice6477 ucg udj ujF ucu ucF in
theorem invoice6477 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (unpaid:¬FamilyPayment u₀ u₁ q S P Az (uhT q)):
 Misses ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3
  (nativeExceptional d.D) (denominator (d.D.gj 2)).natDegree:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d]
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let e:ℤ:=exceptionalCount f
 let tau:ℤ:=den.natDegree
 have b:Bounds t n m v e tau:=
  ⟨by unfold t;clear * - wl;omega,Int.natCast_nonneg _,Int.natCast_nonneg _,
   Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,
   by unfold t tau;clear * - w;omega,by unfold t;clear * - upper;omega,
   by unfold t n m v;clear * - tight42 wl;omega,by unfold e v;clear * - ev threeCount;omega,
   by unfold t n m;clear * - plane wl;omega⟩
 have vc:(three f).card<=95320:=by clear * - ev;omega
 have saved:=(FuG hq window plane tight42 native gap cap den red).resolve_left unpaid
 have noex75:1000000*t+2460846*n+1230349*m-1146553*v-75293*tau+144*e<295894000000:=by
  by_contra! row
  have pass:=ex75.pass hq b row
  exact unpaid (finishTicket (ex75.plan.pay ex75.valid ex75.witness hq (ex75.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have nox16:1000000*t+2446384*n+1223102*m-1143624*v-74742*tau+147*e<295432000000:=by
  by_contra! row
  have pass:=x16.pass hq b saved row
  exact unpaid (finishTicket (x16.plan.pay x16.valid x16.witness hq (x16.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have nox18:1000000*t+2418879*n+1209322*m-1118652*v-76475*tau+30003*e<294713000000:=by
  by_contra! row
  have pass:=x18.pass hq b saved row
  exact unpaid (finishTicket (x18.plan.pay x18.valid x18.witness hq (x18.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have noy:1000000*t+2316888*n+1158323*m-1124016*v-98910*tau+129*e<286555000000:=by
  by_contra! row
  have pass:=y.pass hq b row
  exact unpaid (finishTicket (y.plan.pay y.valid y.witness hq (y.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have nox5:1000000*t+2284487*n+1142110*m-1125920*v-108072*tau+117*e<284533000000:=by
  by_contra! row
  have pass:=x5.pass hq b row
  exact unpaid (finishTicket (x5.plan.pay x5.valid x5.witness hq (x5.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have nox8:1000000*t+2276421*n+1138094*m-1113172*v-105408*tau+125*e<284598000000:=by
  by_contra! row
  have pass:=x8.pass hq b row
  exact unpaid (finishTicket (x8.plan.pay x8.valid x8.witness hq (x8.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have nox11:1000000*t+2137647*n+1068663*m-1070781*v-129025*tau+104*e<278959000000:=by
  by_contra! row
  have pass:=x11.pass hq b row
  exact unpaid (finishTicket (x11.plan.pay x11.valid x11.witness hq (x11.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have noheavy:1000000*t+2478426*n+1239127*m-1147673*v-72576*tau+22780*e<297399000000:=by
  by_contra! row
  have pass:=heavy.pass hq b row
  exact unpaid (finishTicket (heavy.plan.pay heavy.valid heavy.witness hq (heavy.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 have noneg:1000000*t+2438450*n+1219161*m-1153087*v-81240*tau<293775000000:=by
  by_contra! row
  have room:0<=1787065694-t-3288*tau-2770*(n+m+e)-66*v:=by
   have hn:=b.hn
   have hv:=b.hv
   change 1000000*t+2434298*n+1217079*m-1122903*v-74742*tau+31034*e<295248000000 at saved
   clear * - hn hv row noex75 saved nox16
   omega
  have pass:=neg.pass hq b room row
  exact unpaid (finishTicket (neg.plan.pay neg.valid neg.witness hq (neg.priced q hq)
   f window cap upper vc den red S P Az native gap pass) (by decide))
 refine ⟨saved,noex75,nox16,nox18,noy,nox5,nox8,nox11,noheavy,noneg,?_,?_⟩
 ·by_contra! row
  have pass:=uAC2.cross_pass q hq t n m v e tau b.hn b.hm b.hv b.he b.hz b.pl b.ch b.mid b.top b.hd row
  exact unpaid (finishTicket (uAC2.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide))
 ·by_contra! row
  have pass:=uAYW.cross_pass q hq t n m v e tau b.hn b.hm b.hv b.he b.hz b.pl b.ch b.mid b.top b.hd row
  exact unpaid (finishTicket (uAYW.ugZ hq f window cap upper vc den red S P Az native gap pass) (by decide))
open ucg udj ujF ucu ucF in
private theorem crossRows {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (unpaid:¬FamilyPayment u₀ u₁ q S P Az (uhT q)):
 ¬ujB.FOZ d.D/\¬ujB.uAYi d.D/\¬ujB.Fhg d.D/\¬ujB.FQN d.D/\
 ¬ujB.Fs8 d.D/\¬ujB.zbZ d.D/\¬ujB.u9r d.D/\
 ¬ujB.nqFourPrice d.D/\¬ujB.cross22Price d.D:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have hn:=Int.natCast_nonneg (count f.k 0)
 have hm:=Int.natCast_nonneg (count f.k 1)
 have hv:=Int.natCast_nonneg (count f.k 3)
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have hz:=Int.natCast_nonneg den.natDegree
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=529398:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=322017000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=426756:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card<=95320:=by clear * - ev;omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro row
  unfold ujB.FOZ at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (uAC3.pay77_proj hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row.1 row.2) (by decide))
 ·intro row
  unfold ujB.uAYi at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  have pass:=B71EF.cross_pass q hq _ _ _ _ _ _ hn hm hv en hz ca cb cc cd ce row
  exact unpaid (finishTicket (B71EF.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 ·intro row
  unfold ujB.Fhg at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (uAQf.pay77 hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
 ·intro row
  unfold ujB.FQN at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (uAQh.pay77 hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
 ·intro row
  unfold ujB.Fs8 at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (uAQg.pay77 hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
 ·intro row
  unfold ujB.zbZ at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (Cross43.pay77 hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row.1 row.2) (by decide))
 ·intro row
  unfold ujB.u9r at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (uAQi.pay77 hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
 ·intro row
  unfold ujB.nqFourPrice at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (nqFour76.pay77_proj hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
 ·intro row
  unfold ujB.cross22Price at row
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  exact unpaid (finishTicket (u52.pay77_proj hq f window cap upper cf den red S P Az native gap
   ca cb cc cd ce row) (by decide))
private theorem rationalGates77 {a n m v z:ℤ} (h:P6Gates77.Gates a n m v z) :
 ucl.Gates77 a n m v z:=by
 constructor
 ·exact_mod_cast h.gG2evolvev1p1f1k50
 ·exact_mod_cast h.gG2evolvev4p0f1k16
 ·exact_mod_cast h.gG2evolvev8p1f1k60
 ·exact_mod_cast h.gG2evolvev9p1f1km15
 ·exact_mod_cast h.gG2sweep14d30
 ·exact_mod_cast h.gG2sweep24d60
 ·exact_mod_cast h.gG2sweep25d100
 ·exact_mod_cast h.gG2sweep34d85
 ·exact_mod_cast h.gG2sweep41d140
 ·exact_mod_cast h.gG2sweep41d60
 ·exact_mod_cast h.gG2sweep41d70
 ·exact_mod_cast h.gG2sweep45d20
 ·exact_mod_cast h.gG2sweep50d45
 ·exact_mod_cast h.gG2sweep53d70
 ·exact_mod_cast h.gG2sweep54d60
 ·exact_mod_cast h.gG2tightgater34d110
 ·exact_mod_cast h.gG2tightgater35d45
 ·exact_mod_cast h.gG2tightgaterv10p0f1k24
 ·exact_mod_cast h.gflatsh41
 ·exact_mod_cast h.ggaph20
 ·exact_mod_cast h.ggaph8
 ·exact_mod_cast h.ggapp185
 ·exact_mod_cast h.ggapp213
 ·exact_mod_cast h.gplaneh0
 ·exact_mod_cast h.gplaneh2
 ·exact_mod_cast h.gplaneh25
 ·exact_mod_cast h.gplaneh4
 ·exact_mod_cast h.gplanep111
 ·exact_mod_cast h.uCeS38
theorem uCZs [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (price:ujy.uAQv (AlgebraicClosure K))
 (pureCase:zgt):uAn8:=by
 intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
  wronskians den red stable clean middle outerReady
 have same:=stable z hz d
 by_cases paid:FamilyPayment u₀ u₁ q S P Az (uhT q)
 ·exact Or.inl paid
 have bills:=invoice6477 hq window plane gates.tight42 native gap d low den red same paid
 obtain ⟨hit67,hitEF,hitF68,hitF73,hitE73,hitE75,hitPlus73,missNq,miss22⟩:=
  crossRows hq window plane gates.tight42 native gap d low den red same paid
 have pay:=uChy hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same clean outerReady hz
 by_cases obj:ujH d.D
 ·exact Or.inl (pay obj)
 obtain ⟨hE,outerGate,gateCap,ok⟩:=outerReady
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 let b:P6NewSharp77.Inputs:=
  ⟨u₀,u₁,q,hq,f,window,cap,den,red,S,P,Az,native,gap,hE,outerGate,fun y hy => (ok y hy).1⟩
 have unpaid : ¬ b.Paid:=fun ticket =>
  paid (finishTicket (c:=5936200000000000000) ticket (by decide))
 obtain ⟨prices,crossCount⟩:=nativePrices77 b plane gates.tight42 unpaid
 have cross:upf d.D:=by
  have counts:=ucg.ueQ d cap
  unfold upf
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,same]
  exact crossCount
 rcases uCGM window gates d low s wronskians obj cross with ⟨κ,kd,mh,kill⟩|ab
 case inr=>
  rcases uCiC hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
   native gap d low den red same s ab with yes|thin
  ·exact Or.inl yes
  exact Or.inr (Or.inr thin)
 obtain ⟨R,T,normal⟩:=uA9i s κ kd mh kill
 by_cases middle0:d.D.gj 1=0
 ·left;exact uCiE price hq window gates derivativeGate plane native gap hz d low s middle0 middle
   R T normal den red same
 by_cases pn:s.P0=0
 ·left
  obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩:=
   uCWN d low gates gates.plane6408 (gap z hz) window (fun h=>gap49 h z hz) s pn middle0 cross
  rcases branches with ⟨u,hu⟩|flatCase
  ·exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
    (by rw[hu,uhJ]) cross den red same
  ·obtain ⟨data⟩:=flatCase
   have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
   have sh:=gates.short41b
   have mid:=gates.tight42
   have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<529399:=by
    have cs:=ucg.ueQ d cap
    rw[d.weight,cs.1,cs.2.1]
    norm_num[wY]
    clear * - plane;omega
   exact ufn.uBVA hq f window.lower (window.weightCap.trans (by decide)) window.height cap
    (by clear * - sh;omega) (by clear * - mid;omega) (uqZ window)
    den red S P Az native (fun a ha=>(gap a ha).trans (by decide:(82301:ℤ)<85001))
    d s pn (uA9X s middle0 width) data ⟨middle0,qn,p2,q2,r2⟩ same (by
     intro alt
     have fail:=bills.x5
     unfold ufn.J60.other ufn.wfE at alt
     change (284670000000:ℤ)<=_ at alt
     have en:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
     clear * - alt fail en
     omega)
 obtain ⟨high,width⟩:=uAGn d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ gates
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians middle0
 by_cases square:rationalDerivative (udN d.D)=0
 ·left
  obtain ⟨data⟩:=uCaM s pn (high cross) p Q r p2 q2 r2 square
  rcases uxZ.uCbi data pn middle0 qn p2 q2 r2
   low.orderCap (by
    have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
    rw[f.fw] at w
    change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
    rw[same,d.weight]
    clear * - w;omega) d.primitiveFibre (by
    have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
    have hs:=ucg.ueQ d cap
    rw[d.weight,hs.1,hs.2.1]
    norm_num[wY]
    clear * - plane;omega) (by rw[d.weight];exact window.weightCap.trans (by decide)) (lt_of_not_ge hitEF) with x|beta
  ·exact pay x
  ·exact uCiB hq window (Nat.le_of_lt_succ gates.plane6408) gates.short39 native gap d low den red same beta
 by_cases hit:ujB.Line60 d.D
 ·exact Or.inl (uCh2 hq window (Nat.le_of_lt_succ gates.plane6408)
   gates.tight42 native gap d low den red same hit)
 by_cases tame:qEH d.D/\ujB.savedTail d.D
 case neg=>exact Or.inl (uCiD hq window (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same tame)
 right;left
 refine ⟨?_,tame.1⟩
 let D:=d.D
 have On:rationalOdd (udN D)≠0:=by
  intro zero
  apply square
  change (rationalOdd (udN D))^2=0
  rw[zero,zero_pow (by decide:(2:ℕ)≠0)]
 have loD:5242874<=D.W_F:=by rw[show D.W_F=f.WF from d.weight];exact window.lower
 have gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334037001+1053*(D.n3:ℤ):=by
  have bound:=uCaZ d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ derivativeGate
  have asI:((1000*(D.W_F-5242874)+1360*(D.n0+D.n1):ℕ):ℤ)<334037001+1053*(D.n3:ℤ):=by exact_mod_cast bound
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
 have short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.short39
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  clear * - b;omega
 have tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.tight42
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  clear * - b;omega
 have Tn:T≠0:=by
  intro zero
  have eq:=normal
  rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
  exact uCaL s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
 have flat:umN D Q=0:=by
  by_contra ne
  exact uCZ1 s pn middle0 p Q r qn p2 q2 r2 R T normal
   low.orderCap width gateI Tn ne
 by_cases qd:Q.derivative=0
 ·exfalso;apply obj
  exact uCEK s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI short39
   low.orderCap d.primitiveFibre
 obtain ⟨A,_,first⟩:=uCZe s p Q p2 q2 On flat qd R T normal
 rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
 ·exfalso
  have en:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
  rcases ujB.uCDm A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
   low.orderCap d.primitiveFibre width On with h|h|h
  ·have fail:=bills.x11
   clear * - fail h en;omega
  ·have fail:=bills.x19
   clear * - fail h en;omega
  ·apply obj
   unfold ujH
   iterate 9 right
   left
   iterate 6 right
   left
   clear * - h en
   omega
 ·have input:ucl.NativeInputs A r:=⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩
  have extra65:ucl.StableGuard63 (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
   constructor
   ·have key:1000*((D.W_F:ℤ)-5242874)+1278*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317345000+1210*(D.n3:ℤ):=by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     have b:=gates.short41b
     unfold D
     rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
     clear * - b;omega
    have cast:=(Int.cast_le (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000*((D.W_F:ℤ)-5242874)+1275*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317447000+1200*(D.n3:ℤ):=by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     have b:=gates.wr72
     unfold D
     rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
     clear * - b;omega
    have cast:=(Int.cast_le (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000*((D.W_F:ℤ)-5242874)+1240*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318374000+1170*(D.n3:ℤ):=by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     have b:=gates.highPeak72
     unfold D
     rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
     clear * - b;omega
    have cast:=(Int.cast_le (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317735000+1186*(D.n3:ℤ):=by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     have b:=gates.short63
     unfold D
     rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
     clear * - b;omega
    have cast:=(Int.cast_le (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ)<283326868238:=by
     have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
     apply lt_of_not_ge
     intro paid
     apply obj
     unfold ujH
     iterate 3 right
     left
     unfold D at paid en
     clear*-paid en
     omega
    have cast:=(Int.cast_lt (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-1123419*(D.n3:ℤ)-78860*((uby.denominator (D.gj 2)).natDegree:ℤ)<293222141077:=by
     apply lt_of_not_ge
     intro paid
     apply obj
     unfold ujH
     iterate 9 right
     left
     iterate 4 right
     left
     exact Or.inl paid
    have cast:=(Int.cast_lt (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ)<290400902475:=by
     have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
     apply lt_of_not_ge
     intro paid
     apply obj
     unfold ujH
     iterate 9 right
     left
     iterate 6 right
     left
     unfold D at paid en
     clear*-paid en
     omega
    have cast:=(Int.cast_lt (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·have key:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-1098466*(D.n3:ℤ)-78933*((uby.denominator (D.gj 2)).natDegree:ℤ)<293005855408:=by
     have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
     apply lt_of_not_ge
     intro paid
     apply obj
     unfold ujH
     iterate 11 right
     left
     unfold D at paid en
     clear*-paid en
     omega
    have cast:=(Int.cast_lt (R:=ℚ)).mpr key
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.FOZ D at hit67
    unfold ujB.FOZ at hit67
    rcases not_and_or.mp hit67 with h|h
    ·left
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
    ·right
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   ·change ¬ujB.Fhg D at hitF68
    unfold ujB.Fhg at hitF68
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF68)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.nqFourPrice D at missNq
    unfold ujB.nqFourPrice at missNq
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge missNq)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.cross22Price D at miss22
    unfold ujB.cross22Price at miss22
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge miss22)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.FQN D at hitF73
    unfold ujB.FQN at hitF73
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF73)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.Fs8 D at hitE73
    unfold ujB.Fs8 at hitE73
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitE73)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.u9r D at hitPlus73
    unfold ujB.u9r at hitPlus73
    have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitPlus73)
    simp only[ucl.terminalCoordinates]
    push_cast at cast ⊢
    exact cast
   ·change ¬ujB.zbZ D at hitE75
    unfold ujB.zbZ at hitE75
    rcases not_and_or.mp hitE75 with h|h
    ·left
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
    ·right
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   ·have counts:=ucg.ueQ d cap
    simp only [ucl.terminalCoordinates]
    unfold D
    rw [d.weight,counts.1,counts.2.1,counts.2.2.2,same]
    simpa only [P6NewSharp77.Inputs.counts,Int.cast_natCast] using
     rationalGates77 (P6Gates77.p6Gates77 b unpaid)
  have tickets:ucl.Bill77.Unpaid77 A B r:=by
   refine ⟨b.hE.natDegree,uiU.qaC d (b.safe z hz) (ok z hz).2,?_⟩
   intro j8 pu ou cr mk j
   exact (nativeUnpaid77 A B r b (z₀:=z) hz d rfl same (ok z hz).2 prices unpaid
    plane gates.tight42 gateCap j8 pu ou cr mk j).1
  obtain ⟨zero,base⟩:=(uDKf A B r input On gateI short39 extra65 tight42 b
   (z₀:=z) hz d rfl same (ok z hz).2 prices unpaid tickets).resolve_left obj
  refine ⟨p,Q,r,R,T,A,B,input,On,gateI,short39,tight42,obj,zero,extra65,tickets,?_⟩
  rcases base with ⟨core,nb⟩|⟨bare,hp⟩
  ·have fit:=ucl.uDeC input tickets zero nb (by by_contra h;exact obj (VMs A B r h)) extra65 core
   exact ⟨fit.1,.inl ⟨fit.2,nb⟩⟩
  ·exact ⟨ucl.uDeE hp extra65 bare,.inr hp⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubY ucP uby
open ubQ ucB
open scoped Classical BigOperators
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
theorem uDAr:zgt:=by
 intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat cross den red stable
 apply uCh9 hq window (Nat.le_of_lt_succ geom.plane6408) geom.short39 native gap d low den red stable
 exact uxZ.uDAn d low geom s p0 bn flat cross
theorem uCaX [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]
 (close:uAQj):JetStabilizedPricing:=⟨uCZs (ujy.uCRU _) uDAr,close⟩

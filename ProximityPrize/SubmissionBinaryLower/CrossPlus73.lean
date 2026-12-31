import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uwF:affineMoments 1048575 2770 15407 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 15407 15407 = ![38848644,325262875602,0,341062467760825410,3536041838143176692085,0,0,0]:=by
 apply udB 1048575 2770 15407 2771 6318 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 15407 15408 = ![38851414,325305552992,0,341107218201209595,3536731308178175830380,0,0,0]:=by
 rw[show (15408:ℕ)=15407+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 15407 18178 = ![42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130]:=by
 apply udB 1048575 2770 15407 15408 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 15403 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 15403 15404 = ![38827698,325020036718,0,340807833024535708,3532703584620274649728,0,0,0]:=by
 apply udB 1048575 2769 15403 2770 6317 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 15403 18172 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=by
 apply udB 1048575 2769 15403 15404 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 15403 18173 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=by
 rw[show (18173:ℕ)=18172+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,713,11010559501,164,174,427831,7324374700,(if q=1 then 18332837049 else 33004589138),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5145 26487 28214638049 228700965 q (669390599*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 5145 2770=57148889615∧localMoment 5145 2770=254020276213495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 5145 2769=57132830030∧localMoment 5145 2769=253925927862885:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 5146 2770=57173565766∧localMoment 5146 2770=254166984509300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 5144 2769=57108166940∧localMoment 5144 2769=253779329518500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 6455 2770=94225473120∧localMoment 6455 2770=499246361777025:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 6453 2769=94134012104∧localMoment 6453 2769=498602046349577:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 6334 2770=90402253060∧localMoment 6334 2770=471830177217140:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 6331 2769=90282107019∧localMoment 6331 2769=470990847222415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQi
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨5136,2770,1327,1183,0,15407,26487,28209526453,235449999,787075233,787191573,5936200000000000000,true,202110387115,3,⟨true,734,10810755772,167,170,427835,7539980005,18348638625,0,0⟩,⟨true,734,10810755772,167,170,427835,7539980005,32928389628,0,0⟩,42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130,42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720,56927053601,252702465981460,56911061624,252608593301220,56886448385,252462507425115,56927053601,252702465981460,56861840685,252316478434540,94481107156,501095698392713,94389476324,500449570776545,89933951980,468503473302905,89814203454,467668497164100⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19059947775 2770 19054704900 2769 20733271167 (-2654) (-288) (-2654) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9735014060487918875460) 33577326248192324 77480627798999942 38735978526038690 (-36524197356496680) 48358693240 (-3019512129054220) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9735734309065913625538) 33577324669721338 77481001211340778 38736353759759212 (-36522524114298388) 425413383562 (-3019643123982980) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9736246625684186420393) 33577193674792578 77481377943057878 38736730491476312 (-36522483233087188) 802145100662 (-3019380992176810) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-19470028108607751998438) 67154652453723270 154961255499558006 77471957002861980 (-73048394666588016) 96717386480 (-6039024254271990) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-19471468605763741498594) 67154649296781298 154962002324239678 77472707470303024 (-73045048182191432) 850826767124 (-6039286244129510) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-19472493239000287088304) 67154387306923778 154962755787673878 77473460933737224 (-73044966419769032) 1604290201324 (-6038761980517170) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:290057471477≤1000000*t+2308008*n₀+1153875*n₁-1087569*n₃-89769*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
